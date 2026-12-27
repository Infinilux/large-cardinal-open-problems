import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.SetTheory.Cardinal.Order

namespace UniformSupportChoice

universe u v w

section BlockGroup
variable {C : Type u} (X : C → Type v)

/-- Permutations preserve block labels. An arbitrary subgroup may impose
Easton coordinate support. -/
abbrev BlockGroup := ∀ c : C, ℕ → Equiv.Perm (X c)

variable (G : Subgroup (BlockGroup X))
def restriction (n : ℕ) : G →* (∀ c : C, Fin n → Equiv.Perm (X c)) where
  toFun g c i := (g : BlockGroup X) c i.val
  map_one' := rfl
  map_mul' _ _ := rfl

def blockFix (n : ℕ) : Subgroup G := (restriction X G n).ker

instance (n : ℕ) : (blockFix X G n).Normal := inferInstanceAs
  ((restriction X G n).ker.Normal)

theorem blockFix_mem {n : ℕ} {g : G} :
    g ∈ blockFix X G n ↔ ∀ c : C, ∀ b : ℕ, b < n → (g : BlockGroup X) c b = 1 := by
  rw [blockFix, MonoidHom.mem_ker]
  constructor
  · intro h c b hbn
    exact congrFun (congrFun h c) (⟨b,hbn⟩ : Fin n)
  · intro h
    funext c i
    exact h c i i.isLt

theorem blockFix_antitone : Antitone (blockFix X G) := by
  intro m n hmn g hg
  refine (blockFix_mem X G).mpr (fun c b hb => ?_)
  exact (blockFix_mem X G).mp hg c b (hb.trans_le hmn)
end BlockGroup

section Names
variable {G : Type u} [Group G] {A : Type v} [MulAction G A]

def FixedAt (H : ℕ → Subgroup G) (n : ℕ) (a : A) : Prop :=
  ∀ g ∈ H n, g • a = a

def Supported (H : ℕ → Subgroup G) (a : A) : Prop := ∃ n, FixedAt H n a

/-- The name itself and every descendant must have finite support. -/
def HS (H : ℕ → Subgroup G) (child : A → A → Prop) (a : A) : Prop :=
  ∀ b, Relation.ReflTransGen child a b → Supported H b

theorem fixed_smul {H : ℕ → Subgroup G} (hnormal : ∀ n, (H n).Normal)
    {n : ℕ} {a : A} (ha : FixedAt H n a) (g : G) : FixedAt H n (g • a) := by
  intro k hk
  have hmem := (hnormal n).conj_mem' k hk g
  have heq : g * (g⁻¹ * k * g) = k * g := by simp [← mul_assoc]
  calc
    k • (g • a) = g • ((g⁻¹ * k * g) • a) := by rw [← mul_smul, ← mul_smul, heq]
    _ = g • a := by rw [ha _ hmem]

theorem supported_smul {H : ℕ → Subgroup G} (hnormal : ∀ n, (H n).Normal)
    {a : A} (ha : Supported H a) (g : G) : Supported H (g • a) := by
  obtain ⟨n,hn⟩ := ha
  exact ⟨n,fixed_smul hnormal hn g⟩

theorem descendant_smul {child : A → A → Prop}
    (hs : ∀ g : G, ∀ {a b}, child a b → child (g • a) (g • b))
    (g : G) {a b : A} (h : Relation.ReflTransGen child a b) :
    Relation.ReflTransGen child (g • a) (g • b) := by
  induction h with
  | refl => exact .refl
  | tail _ hbc ih => exact ih.tail (hs g hbc)

theorem hs_smul {H : ℕ → Subgroup G} (hnormal : ∀ n, (H n).Normal)
    {child : A → A → Prop}
    (hs : ∀ g : G, ∀ {a b}, child a b → child (g • a) (g • b))
    {a : A} (ha : HS H child a) (g : G) : HS H child (g • a) := by
  intro b hb
  have hr := descendant_smul hs g⁻¹ hb
  simp only [inv_smul_smul] at hr
  simpa only [smul_inv_smul] using supported_smul hnormal (ha _ hr) g

/-- The predicate bounded records the chosen rank cutoff. -/
def bucket (H : ℕ → Subgroup G) (child : A → A → Prop) (bounded : A → Prop)
    (n : ℕ) : Set A :=
  {a | bounded a ∧ HS H child a ∧ FixedAt H n a}

theorem bucket_smul {H : ℕ → Subgroup G} (hnormal : ∀ n, (H n).Normal)
    {child : A → A → Prop}
    (hs : ∀ g : G, ∀ {a b}, child a b → child (g • a) (g • b))
    {bounded : A → Prop} (hr : ∀ g : G, ∀ a, bounded a → bounded (g • a))
    {a : A} {n : ℕ} (ha : a ∈ bucket H child bounded n) (g : G) :
    g • a ∈ bucket H child bounded n :=
  ⟨hr g a ha.1, hs_smul hnormal hs ha.2.1 g, fixed_smul hnormal ha.2.2 g⟩

theorem bucket_smul_iff {H : ℕ → Subgroup G} (hnormal : ∀ n, (H n).Normal)
    {child : A → A → Prop}
    (hs : ∀ g : G, ∀ {a b}, child a b → child (g • a) (g • b))
    {bounded : A → Prop} (hr : ∀ g : G, ∀ a, bounded a → bounded (g • a))
    (a : A) (n : ℕ) (g : G) :
    g • a ∈ bucket H child bounded n ↔ a ∈ bucket H child bounded n :=
  ⟨fun h => by simpa only [inv_smul_smul] using bucket_smul hnormal hs hr h g⁻¹,
    fun h => bucket_smul hnormal hs hr h g⟩

theorem mem_some_bucket {H : ℕ → Subgroup G} {child : A → A → Prop} {bounded : A → Prop}
    {a : A} (hr : bounded a) (ha : HS H child a) :
    ∃ n, a ∈ bucket H child bounded n := by
  obtain ⟨n,hn⟩ := ha a .refl
  exact ⟨n,hr,ha,hn⟩
end Names

section Realization
variable {G : Type u} [Group G] {P : Type v} [MulAction G P]
variable {A : Type w} [MulAction G A]
variable {I : Type*}

/-- A typed name is an actual set of condition/entry pairs. -/
def realize (Γ : Set P) (S : Set (P × I)) : Set I :=
  {i | ∃ p ∈ Γ, (p,i) ∈ S}

/-- Only conditions move when every entry is a ground index. -/
def GroundFixedAt {B : Type*} (H : ℕ → Subgroup G) (n : ℕ)
    (S : Set (P × B)) : Prop :=
  ∀ g ∈ H n, ∀ p b, (g • p,b) ∈ S ↔ (p,b) ∈ S

def groundSlice (S : Set (P × (ℕ × I))) (n : ℕ) : Set (P × I) :=
  {q | (q.1,(n,q.2)) ∈ S}

theorem groundSlice_fixed {H : ℕ → Subgroup G} {m : ℕ} {S : Set (P × (ℕ × I))}
    (h : GroundFixedAt H m S) (n : ℕ) : GroundFixedAt H m (groundSlice S n) :=
  fun g hg p i => h g hg p (n,i)

def bucketName (top : P) (H : ℕ → Subgroup G) (child : A → A → Prop)
    (bounded : A → Prop) (n : ℕ) : Set (P × A) :=
  {q | q.1 = top ∧ q.2 ∈ bucket H child bounded n}

theorem bucketName_invariant (top : P) (htop : ∀ g : G, g • top = top)
    {H : ℕ → Subgroup G} (hnormal : ∀ n, (H n).Normal)
    {child : A → A → Prop}
    (hs : ∀ g : G, ∀ {a b}, child a b → child (g • a) (g • b))
    {bounded : A → Prop} (hr : ∀ g : G, ∀ a, bounded a → bounded (g • a))
    (n : ℕ) :
    ∀ (g : G) (p : P) (a : A), (g • p,g • a) ∈ bucketName top H child bounded n ↔
      (p,a) ∈ bucketName top H child bounded n := by
  intro g p a
  change (g • p = top ∧ g • a ∈ bucket H child bounded n) ↔ _
  rw [bucket_smul_iff hnormal hs hr]
  have eq : g • p = top ↔ p = top := by
    constructor
    · intro h
      have hh := congrArg (fun t : P => g⁻¹ • t) (h.trans (htop g).symm)
      simpa only [inv_smul_smul] using hh
    · rintro rfl
      exact htop g
  exact and_congr_left' eq

/-- An individual evaluation enumeration has a fixed ordinal/ground-index
coordinate and a name for the value. -/
def enumName (top : P) {J : Type*} (e : J → A) : Set (P × (J × A)) :=
  {q | q.1 = top ∧ q.2.2 = e q.2.1}

theorem enumName_fixed (top : P) (htop : ∀ g : G, g • top = top)
    {H : ℕ → Subgroup G} {n : ℕ} {J : Type*} (e : J → A)
    (he : ∀ j, FixedAt H n (e j)) :
    ∀ g ∈ H n, ∀ (p : P) (j : J) (a : A),
      (g • p,(j,g • a)) ∈ enumName top e ↔ (p,(j,a)) ∈ enumName top e := by
  intro g hg p j a
  constructor
  · rintro ⟨hp,ha⟩
    constructor
    · have hh := congrArg (fun t : P => g⁻¹ • t) (hp.trans (htop g).symm)
      simpa only [inv_smul_smul] using hh
    · have hh := congrArg (fun t : A => g⁻¹ • t) (ha.trans (he j g hg).symm)
      simpa only [inv_smul_smul] using hh
  · rintro ⟨hp,ha⟩
    change g • p = top ∧ g • a = e j
    change p = top at hp
    change a = e j at ha
    exact ⟨hp.symm ▸ htop g, ha.symm ▸ he j g hg⟩

/-- An internal U need only decide named subsets and handle named
countable sequences. -/
structure InternalU (H : ℕ → Subgroup G) (Γ : Set P) (U : Set (Set I)) : Prop where
  proper : ∅ ∉ U
  ultrafilter_named :
    ∀ (S : Set (P × I)), (∃ m, GroundFixedAt H m S) →
      realize Γ S ∈ U ∨ (realize Γ S)ᶜ ∈ U
  complete_named :
    ∀ (S : Set (P × (ℕ × I))), (∃ m, GroundFixedAt H m S) →
      (∀ n, realize Γ (groundSlice S n) ∈ U) →
      (⋂ n, realize Γ (groundSlice S n)) ∈ U

theorem some_large_hit {H : ℕ → Subgroup G} {Γ : Set P} {U : Set (Set I)}
    (hU : InternalU H Γ U) {B : ℕ → Set I}
    (cover : ∀ i, ∃ n, i ∈ B n)
    (s t : Set (P × (ℕ × I)))
    (hs : ∃ m, GroundFixedAt H m s) (ht : ∃ m, GroundFixedAt H m t)
    (es : ∀ n, realize Γ (groundSlice s n) = B n)
    (et : ∀ n, realize Γ (groundSlice t n) = (B n)ᶜ) :
    ∃ n, B n ∈ U := by
  by_contra h
  have hcomp (n : ℕ) : realize Γ (groundSlice t n) ∈ U := by
    obtain ⟨m,hm⟩ := hs
    rcases hU.ultrafilter_named (groundSlice s n) ⟨m,groundSlice_fixed hm n⟩ with hn | hn
    · rw [es n] at hn
      exact (h ⟨n,hn⟩).elim
    · rw [es n] at hn
      rw [et n]
      exact hn
  have hcap := hU.complete_named t ht hcomp
  have he : (⋂ n, realize Γ (groundSlice t n)) = ∅ := by
    ext i
    simp only [Set.mem_iInter,et,Set.mem_compl_iff,Set.mem_empty_iff_false,iff_false]
    intro h
    obtain ⟨n,hn⟩ := cover i
    exact h n hn
  rw [he] at hcap
  exact hU.proper hcap
end Realization

end UniformSupportChoice

namespace UniformSupportChoice

section Selection
variable {G : Type u} [Group G] {P : Type v} [MulAction G P]
variable {A : Type w} [MulAction G A]
variable {I V J : Type*}

/-- Use the ground well-order of the enumeration indices, never a
well-order of the arbitrary target family. -/
def IsFirst (D : I → Set V) (e : J → V) (i : I) (j : J) : Prop :=
  e j ∈ D i ∧ ∀ k, WellOrderingRel k j → e k ∉ D i

theorem isFirst_exists {D : I → Set V} {e : J → V} {i : I}
    (h : ∃ j, e j ∈ D i) : ∃ j, IsFirst D e i j := by
  let s : Set J := {j | e j ∈ D i}
  have hmin := (WellOrderingRel.isWellOrder (α := J)).wf.has_min s h
  obtain ⟨j,hj,hall⟩ := hmin
  exact ⟨j,hj,fun k hkj hk => hall k hk hkj⟩

theorem isFirst_unique {D : I → Set V} {e : J → V} {i : I} {j k : J}
    (hj : IsFirst D e i j) (hk : IsFirst D e i k) : j = k := by
  let _ : LinearOrder J := (WellOrderingRel.isWellOrder (α := J)).linearOrder
  rcases lt_trichotomy j k with h|h|h
  · exact (hk.2 j h hj.1).elim
  · exact h
  · exact (hj.2 k h hk.1).elim

/-- This graph *name* is constructed, not assumed to exist in the model.
The relation T is the forcing predicate for "j is the first matching
enumeration index" on a given condition and ground index i. -/
def choiceName (e : J → A) (T : P → I → J → Prop) : Set (P × (I × A)) :=
  {q | ∃ j, T q.1 q.2.1 j ∧ q.2.2 = e j}

def evalChoiceGraph (Γ : Set P) (eval : A → V) (S : Set (P × (I × A))) : Set (I × V) :=
  {q | ∃ a, (q.1,a) ∈ realize Γ S ∧ eval a = q.2}

/-- Typed hereditary symmetry for the graph of ordinal/value-name pairs.
The ordinal index is ground; all value constituents must be HS. -/
def ChoiceCodeHS (H : ℕ → Subgroup G) (child : A → A → Prop)
    (S : Set (P × (I × A))) : Prop :=
  (∃ m, ∀ g ∈ H m, ∀ (p : P) (i : I) (a : A),
    (g • p,(i,g • a)) ∈ S ↔ (p,(i,a)) ∈ S) ∧
  (∀ p i a, (p,(i,a)) ∈ S → HS H child a)

theorem choiceName_hs {H : ℕ → Subgroup G} {child : A → A → Prop}
    (hmono : Antitone H) {n m : ℕ} (e : J → A)
    (hes : ∀ j, FixedAt H n (e j)) (heh : ∀ j, HS H child (e j))
    (T : P → I → J → Prop)
    (hsym : ∀ g ∈ H (max m n), ∀ p i j, T (g • p) i j ↔ T p i j) :
    ChoiceCodeHS H child (choiceName e T) := by
  constructor
  · refine ⟨max m n,?_⟩
    intro g hg p i a
    have hgn : g ∈ H n := hmono (Nat.le_max_right _ _) hg
    constructor
    · rintro ⟨j,ht,ha⟩
      refine ⟨j,(hsym g hg p i j).mp ht,?_⟩
      change g • a = e j at ha
      have hh := congrArg (fun b : A => g⁻¹ • b) (ha.trans (hes j g hgn).symm)
      simpa only [inv_smul_smul] using hh
    · rintro ⟨j,ht,ha⟩
      change a = e j at ha
      exact ⟨j,(hsym g hg p i j).mpr ht,ha.symm ▸ hes j g hgn⟩
  · rintro p i a ⟨j,_,ha⟩
    change a = e j at ha
    exact ha.symm ▸ heh j

theorem evalChoiceGraph_iff {Γ : Set P} {eval : A → V} {D : I → Set V} {e : J → A}
    {T : P → I → J → Prop}
    (truth : ∀ i j, (∃ p ∈ Γ, T p i j) ↔ IsFirst D (eval ∘ e) i j) (i : I) (v : V) :
    (i,v) ∈ evalChoiceGraph Γ eval (choiceName e T) ↔
      ∃ j, IsFirst D (eval ∘ e) i j ∧ eval (e j) = v := by
  constructor
  · rintro ⟨a,⟨p,hp,j,hT,ha⟩,hv⟩
    change a = e j at ha
    exact ⟨j,(truth i j).mp ⟨p,hp,hT⟩,ha ▸ hv⟩
  · rintro ⟨j,hj,hv⟩
    obtain ⟨p,hp,ht⟩ := (truth i j).mpr hj
    exact ⟨e j,⟨p,hp,j,ht,rfl⟩,hv⟩

theorem evalChoiceGraph_dom {Γ : Set P} {eval : A → V} {D : I → Set V} {e : J → A}
    {T : P → I → J → Prop}
    (truth : ∀ i j, (∃ p ∈ Γ, T p i j) ↔ IsFirst D (eval ∘ e) i j) (i : I) :
    (∃ v, (i,v) ∈ evalChoiceGraph Γ eval (choiceName e T)) ↔
      ∃ j, eval (e j) ∈ D i := by
  constructor
  · rintro ⟨v,hv⟩
    obtain ⟨j,hj,_⟩ := (evalChoiceGraph_iff truth i v).mp hv
    exact ⟨j,hj.1⟩
  · intro h
    obtain ⟨j,hj⟩ := isFirst_exists (D := D) (e := eval ∘ e) h
    exact ⟨_,(evalChoiceGraph_iff truth _ _).mpr ⟨j,hj,rfl⟩⟩

theorem evalChoiceGraph_value {Γ : Set P} {eval : A → V} {D : I → Set V} {e : J → A}
    {T : P → I → J → Prop}
    (truth : ∀ i j, (∃ p ∈ Γ, T p i j) ↔ IsFirst D (eval ∘ e) i j)
    {i : I} {v : V} (hv : (i,v) ∈ evalChoiceGraph Γ eval (choiceName e T)) : v ∈ D i := by
  obtain ⟨j,hj,hvv⟩ := (evalChoiceGraph_iff truth i v).mp hv
  exact hvv ▸ hj.1

theorem evalChoiceGraph_functional {Γ : Set P} {eval : A → V} {D : I → Set V} {e : J → A}
    {T : P → I → J → Prop}
    (truth : ∀ i j, (∃ p ∈ Γ, T p i j) ↔ IsFirst D (eval ∘ e) i j)
    {i : I} {v w : V} (hv : (i,v) ∈ evalChoiceGraph Γ eval (choiceName e T))
    (hw : (i,w) ∈ evalChoiceGraph Γ eval (choiceName e T)) : v = w := by
  obtain ⟨j,hj,he⟩ := (evalChoiceGraph_iff truth i v).mp hv
  obtain ⟨k,hk,hf⟩ := (evalChoiceGraph_iff truth i w).mp hw
  rw [isFirst_unique hj hk] at he
  exact he.symm.trans hf
end Selection

end UniformSupportChoice

namespace UniformSupportChoice

section Assemble
variable {G : Type u} [Group G] {P : Type v} [MulAction G P]
variable {A : Type w} [MulAction G A] {I V : Type*}
variable {H : ℕ → Subgroup G} {child : A → A → Prop} {bounded : A → Prop}

/-- The set of evaluated names at the indicated common finite support. -/
def X (H : ℕ → Subgroup G) (child : A → A → Prop) (bounded : A → Prop)
    (eval : A → V) (n : ℕ) : Set V := eval '' bucket H child bounded n

omit [MulAction G P] in
theorem realize_bucketName {Γ : Set P} {top : P} (ht : top ∈ Γ) (eval : A → V) (n : ℕ) :
    eval '' realize Γ (bucketName top H child bounded n) = X H child bounded eval n := by
  ext v
  constructor
  · rintro ⟨a,⟨p,hp,he,ha⟩,hv⟩
    exact ⟨a,ha,hv⟩
  · rintro ⟨a,ha,hv⟩
    exact ⟨a,⟨top,ht,rfl,ha⟩,hv⟩

theorem realize_enumName {J : Type*} {Γ : Set P} {top : P} (ht : top ∈ Γ)
    (e : J → A) (j : J) (a : A) :
    (j,a) ∈ realize Γ (enumName top e) ↔ a = e j := by
  constructor
  · rintro ⟨p,hp,he,ha⟩
    exact ha
  · intro h
    exact ⟨top,ht,rfl,h⟩

/-- The enumeration of a single bucket is the subtype's inclusion.
It has support H_n, not a claim that all these enumerations jointly
have finite support. The ground well-order is used in IsFirst. -/
theorem bucket_enum_fixed (top : P) (htop : ∀ g : G, g • top = top) (n : ℕ) :
    ∀ g ∈ H n, ∀ (p : P) (j : bucket H child bounded n) (a : A),
      (g • p,(j,g • a)) ∈ enumName top Subtype.val ↔ (p,(j,a)) ∈ enumName top Subtype.val :=
  enumName_fixed top htop Subtype.val (fun j => j.property.2.2)

def B (H : ℕ → Subgroup G) (child : A → A → Prop) (bounded : A → Prop)
    (eval : A → V) (D : I → Set V) (n : ℕ) : Set I :=
  {i | ∃ j : bucket H child bounded n, eval j.val ∈ D i}

theorem mem_B_iff_inter {eval : A → V} {D : I → Set V} {n : ℕ} {i : I} :
    i ∈ B H child bounded eval D n ↔ (D i ∩ X H child bounded eval n).Nonempty := by
  constructor
  · rintro ⟨j,hj⟩
    exact ⟨eval j.val,hj,j.val,j.property,rfl⟩
  · rintro ⟨v,hv,a,ha,he⟩
    exact ⟨⟨a,ha⟩,he.symm ▸ hv⟩

theorem cover_B {eval : A → V} {D : I → Set V}
    (h : ∀ i, ∃ a, bounded a ∧ HS H child a ∧ eval a ∈ D i) :
    ∀ i, ∃ n, i ∈ B H child bounded eval D n := by
  intro i
  obtain ⟨a,ha,hs,hd⟩ := h i
  obtain ⟨n,hn⟩ := mem_some_bucket ha hs
  exact ⟨n,⟨a,hn⟩,hd⟩

/-- The rank cutoff can be established on descendants of a single
HS name for the whole family. This uses pointwise representability
of evaluated members by constituents, not a sequence of witnesses. -/
theorem cover_from_family {eval : A → V} {D : I → Set V} {t : A}
    (ht : HS H child t)
    (hbound : ∀ a, Relation.ReflTransGen child t a → bounded a)
    (hD : ∀ i, (D i).Nonempty)
    (hrepr : ∀ i v, v ∈ D i → ∃ a, Relation.ReflTransGen child t a ∧ eval a = v) :
    ∀ i, ∃ a, bounded a ∧ HS H child a ∧ eval a ∈ D i := by
  intro i
  obtain ⟨v,hv⟩ := hD i
  obtain ⟨a,ha,he⟩ := hrepr i v hv
  exact ⟨a,hbound a ha,fun b hb => ht b (ha.trans hb),he.symm ▸ hv⟩

/-- Form an index-sequence name by collecting exactly the pairs satisfying
the forcing predicate. -/
def formulaSequence (F : P → ℕ → I → Prop) : Set (P × (ℕ × I)) :=
  {q | F q.1 q.2.1 q.2.2}

theorem formulaSequence_fixed (F : P → ℕ → I → Prop) (m : ℕ)
    (symm : ∀ g ∈ H m, ∀ p n i, F (g • p) n i ↔ F p n i) :
    GroundFixedAt H m (formulaSequence F) :=
  fun g hg p b => symm g hg p b.1 b.2

/-- The exact symmetry/truth interfaces needed for the hit formulas
and the *least-index formula*. The interface supplies no graph name
and makes no U-choice assumption. -/
structure FormulaInterface (H : ℕ → Subgroup G) (child : A → A → Prop)
    (bounded : A → Prop) (Γ : Set P) (eval : A → V) (D : I → Set V) (m : ℕ) where
  hit : P → ℕ → I → Prop
  miss : P → ℕ → I → Prop
  first : (n : ℕ) → P → I → bucket H child bounded n → Prop
  hit_symm : ∀ g ∈ H m, ∀ p n i, hit (g • p) n i ↔ hit p n i
  miss_symm : ∀ g ∈ H m, ∀ p n i, miss (g • p) n i ↔ miss p n i
  first_symm : ∀ n g, g ∈ H (max m n) → ∀ p i j, first n (g • p) i j ↔ first n p i j
  hit_truth : ∀ n i, (∃ p ∈ Γ, hit p n i) ↔ i ∈ B H child bounded eval D n
  miss_truth : ∀ n i, (∃ p ∈ Γ, miss p n i) ↔ i ∉ B H child bounded eval D n
  first_truth : ∀ n i j, (∃ p ∈ Γ, first n p i j) ↔
    IsFirst D (fun j : bucket H child bounded n => eval j.val) i j

/-- Section 3 in the typed forcing-name arena: a named U-large domain and
a hereditarily supported graph name, with exactly one permissible value
on its entire domain and no extraneous graph entries. -/
theorem internal_u_choice {Γ : Set P} {eval : A → V} {D : I → Set V} {U : Set (Set I)}
    (hmono : Antitone H) (hU : InternalU H Γ U)
    (hcover : ∀ i, ∃ a, bounded a ∧ HS H child a ∧ eval a ∈ D i)
    {m : ℕ} (F : FormulaInterface H child bounded Γ eval D m) :
    ∃ (S : Set (P × I)) (graph : Set (P × (I × A))),
      (∃ k, GroundFixedAt H k S) ∧ ChoiceCodeHS H child graph ∧
      realize Γ S ∈ U ∧
      (∀ i, i ∈ realize Γ S ↔ ∃ v, (i,v) ∈ evalChoiceGraph Γ eval graph) ∧
      (∀ i v w, (i,v) ∈ evalChoiceGraph Γ eval graph →
        (i,w) ∈ evalChoiceGraph Γ eval graph → v = w) ∧
      (∀ i v, (i,v) ∈ evalChoiceGraph Γ eval graph → v ∈ D i) := by
  let s := formulaSequence F.hit
  let t := formulaSequence F.miss
  have hs := formulaSequence_fixed F.hit m F.hit_symm
  have ht := formulaSequence_fixed F.miss m F.miss_symm
  have es (n : ℕ) : realize Γ (groundSlice s n) = B H child bounded eval D n := by
    ext i
    exact F.hit_truth n i
  have et (n : ℕ) : realize Γ (groundSlice t n) = (B H child bounded eval D n)ᶜ := by
    ext i
    exact F.miss_truth n i
  obtain ⟨n,hn⟩ := some_large_hit hU (cover_B hcover) s t ⟨m,hs⟩ ⟨m,ht⟩ es et
  let e : bucket H child bounded n → A := Subtype.val
  let g := choiceName e (F.first n)
  have hg : ChoiceCodeHS H child g :=
    choiceName_hs hmono e (fun j => j.property.2.2) (fun j => j.property.2.1)
      (F.first n) (F.first_symm n)
  refine ⟨groundSlice s n,g,⟨m,groundSlice_fixed hs n⟩,hg,?_,?_,?_,?_⟩
  · rw [es n]
    exact hn
  · intro i
    rw [es n]
    exact (evalChoiceGraph_dom (F.first_truth n) i).symm
  · intro i v w hv hw
    exact evalChoiceGraph_functional (F.first_truth n) hv hw
  · intro i v hv
    exact evalChoiceGraph_value (F.first_truth n) hv

end Assemble

#print axioms UniformSupportChoice.blockFix_antitone
#print axioms UniformSupportChoice.bucketName_invariant
#print axioms UniformSupportChoice.bucket_enum_fixed
#print axioms UniformSupportChoice.internal_u_choice

end UniformSupportChoice

