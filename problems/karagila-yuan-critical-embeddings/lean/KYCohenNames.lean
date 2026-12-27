import KYEastonTailClosure
import KYGroundModel
import KYAtomicForcing
import Mathlib.SetTheory.ZFC.Ordinal

/-! Canonical subset names for the Cohen rows of the concrete Easton
condition forcing. Block permutations act by inverse reindexing; labels
of the ground ordinal names do not move. -/

namespace KYCohenNames

open Cardinal KYLocalCohen KYEastonCohen KYForcingNames
open scoped Classical

universe u

variable {A : Type u}
variable {I D : A → Type u} {ν : A → Cardinal.{u}}
variable {stage : A → Ordinal.{u}} {cutoffs : Set Ordinal.{u}}

local notation "ℙ" => EastonCondition I D ν stage cutoffs

abbrev Rows (I : A → Type u) := UniformSupportChoice.BlockGroup I

def keyPerm (g : Rows I) (a : A) : Equiv.Perm (Key (I a) (D a)) where
  toFun z := (z.1, g a z.1 z.2.1, z.2.2)
  invFun z := (z.1, (g a z.1)⁻¹ z.2.1, z.2.2)
  left_inv := by rintro ⟨n,i,d⟩; simp
  right_inv := by rintro ⟨n,i,d⟩; simp

def permBits (g : Rows I) (a : A) (p : Bits (I a) (D a)) : Bits (I a) (D a) :=
  fun z => p ((keyPerm g a).symm z)

theorem permBits_small (g : Rows I) (a : A) {p : Bits (I a) (D a)} (h : KYLocalCohen.Small (ν a) p) :
    KYLocalCohen.Small (ν a) (permBits g a p) := by
  let e : support (permBits g a p) ≃ support p :=
    { toFun := fun x => ⟨(keyPerm g a).symm x.val,x.property⟩
      invFun := fun x => ⟨keyPerm g a x.val, by
        change p ((keyPerm g a).symm (keyPerm g a x.val)) ≠ none
        rw [Equiv.symm_apply_apply]
        exact x.property⟩
      left_inv := fun x => Subtype.ext ((keyPerm g a).apply_symm_apply x.val)
      right_inv := fun x => Subtype.ext ((keyPerm g a).symm_apply_apply x.val) }
  unfold KYLocalCohen.Small
  rw [Cardinal.mk_congr e]
  exact h

def permCondition (g : Rows I) (p : ℙ) : ℙ where
  localCondition a := ⟨permBits g a (p.localCondition a).val,permBits_small g a (p.localCondition a).property⟩
  bounded := p.bounded.mono (by
    rintro a ⟨x,b,h⟩
    exact ⟨(keyPerm g a).symm x,b,h⟩)

instance rowsAction : MulAction (Rows I) ℙ where
  smul := permCondition
  one_smul p := by
    apply EastonCondition.ext
    funext a
    apply Subtype.ext
    funext z
    rcases z with ⟨n,i,d⟩
    change (p.localCondition a).val (n,((1 : Rows I) a n)⁻¹ i,d) = _
    simp
  mul_smul g h p := by
    apply EastonCondition.ext
    funext a
    apply Subtype.ext
    funext z
    rcases z with ⟨n,i,d⟩
    change (p.localCondition a).val (n,((g*h) a n)⁻¹ i,d) =
      (p.localCondition a).val (n,(h a n)⁻¹ ((g a n)⁻¹ i),d)
    simp [mul_inv_rev,Equiv.Perm.mul_apply]

theorem smul_bit (g : Rows I) (p : ℙ) (a : A) (n : ℕ) (i : I a) (d : D a) :
    ((g • p).localCondition a).val (n,g a n i,d) = (p.localCondition a).val (n,i,d) := by
  change (p.localCondition a).val (n,(g a n)⁻¹ (g a n i),d) = _
  exact congrArg (fun j => (p.localCondition a).val (n,j,d)) ((g a n).symm_apply_apply i)

theorem smul_extends_iff (g : Rows I) (p q : ℙ) :
    Extends (g • p) (g • q) ↔ Extends p q := by
  constructor
  · intro h a z b hz
    rcases z with ⟨n,i,d⟩
    have hq : ((g • q).localCondition a).val (n,g a n i,d) = some b := by
      rwa [smul_bit]
    have hp := h a hq
    rwa [smul_bit] at hp
  · intro h a z b hz
    exact h a hz

def topCondition (hν : ∀ a, ℵ₀ ≤ ν a) (hcut : ∀ δ ∈ cutoffs, ∃ β, β < δ) : ℙ where
  localCondition a := ⟨fun _ => none, by
    have hv : 0 < ν a := Cardinal.aleph0_pos.trans_le (hν a)
    simpa [KYLocalCohen.Small,support] using hv⟩
  bounded := by
    intro δ hδ
    obtain ⟨β,hβ⟩ := hcut δ hδ
    refine ⟨β,hβ,?_⟩
    rintro a ⟨x,b,h⟩
    cases h

theorem top_greatest (hν : ∀ a, ℵ₀ ≤ ν a) (hcut : ∀ δ ∈ cutoffs, ∃ β, β < δ)
    (p : ℙ) : Extends p (topCondition hν hcut) := by
  intro a x b h
  cases h

theorem smul_top (hν : ∀ a, ℵ₀ ≤ ν a) (hcut : ∀ δ ∈ cutoffs, ∃ β, β < δ) (g : Rows I) :
    g • (topCondition hν hcut : ℙ) = topCondition hν hcut := by
  apply EastonCondition.ext
  funext a
  apply Subtype.ext
  rfl

theorem swapAt_eq_smul [DecidableEq A] (p : ℙ) (a : A) [DecidableEq (I a)] (n : ℕ) (i j : I a) :
    swapAt p a n i j = (rowSwapAt a n i j : Rows I) • p := by
  apply EastonCondition.ext
  funext b
  apply Subtype.ext
  funext z
  rcases z with ⟨k,v,d⟩
  rw [swapAt_eval]
  change (p.localCondition b).val (k,rowSwapAt a n i j b k v,d) =
    (p.localCondition b).val (k,(rowSwapAt a n i j b k)⁻¹ v,d)
  by_cases hb : b = a
  · subst b
    by_cases hk : k = n
    · subst k
      simp
    · simp [rowSwapAt,hk]
  · simp [hb]

/-- A row is the set of coded columns assigned the bit one. The check name
at each child uses the weakest condition. -/
noncomputable def rowName (p₀ : ℙ) (a : A) (n : ℕ) (i : I a) (code : D a → ZFSet.{u}) :
    Name ℙ :=
  Name.mk ⟨{s : ℙ × D a // (s.1.localCondition a).val (n,i,s.2) = some true},
    fun s => s.val.1, fun s => RawName.check p₀ (code s.val.2).out⟩

theorem mem_entries_rowName {p₀ p : ℙ} {a : A} {n : ℕ} {i : I a}
    {code : D a → ZFSet.{u}} {x : Name ℙ} :
    (p,x) ∈ Name.entries (rowName p₀ a n i code) ↔
      ∃ d, (p.localCondition a).val (n,i,d) = some true ∧ x = Name.check p₀ (code d) := by
  constructor
  · rintro ⟨⟨⟨q,d⟩,hqd⟩,h⟩
    have hp : q = p := congrArg Prod.fst h
    have hx : Name.mk (RawName.check p₀ (code d).out) = x := congrArg Prod.snd h
    refine ⟨d,hp ▸ hqd,?_⟩
    exact hx.symm.trans ((Name.check_mk p₀ (code d).out).symm.trans
      (congrArg (Name.check p₀) (ZFSet.mk_out (code d))))
  · rintro ⟨d,hp,rfl⟩
    refine ⟨⟨(p,d),hp⟩,Prod.ext rfl ?_⟩
    exact (Name.check_mk p₀ (code d).out).symm.trans (congrArg (Name.check p₀) (ZFSet.mk_out (code d)))

theorem row_value_iff {p₀ : ℙ} {F : Set ℙ} (hF : p₀ ∈ F) {a : A} {n : ℕ} {i : I a}
    {code : D a → ZFSet.{u}} {x : ZFSet.{u}} :
    x ∈ Name.val F (rowName p₀ a n i code) ↔
      ∃ d, x = code d ∧ ∃ p ∈ F, (p.localCondition a).val (n,i,d) = some true := by
  rw [Name.mem_val_iff]
  constructor
  · rintro ⟨p,hp,y,hy,hv⟩
    obtain ⟨d,hd,rfl⟩ := mem_entries_rowName.mp hy
    exact ⟨d,hv.symm.trans (Name.val_check hF _),p,hp,hd⟩
  · rintro ⟨d,rfl,p,hp,hd⟩
    exact ⟨p,hp,Name.check p₀ (code d),mem_entries_rowName.mpr ⟨d,hd,rfl⟩,Name.val_check hF _⟩

theorem smul_rowName (g : Rows I) (p₀ : ℙ) (hTop : g • p₀ = p₀)
    (a : A) (n : ℕ) (i : I a) (code : D a → ZFSet.{u}) :
    g • rowName p₀ a n i code = rowName p₀ a n (g a n i) code := by
  apply Name.eq_iff_entries.mpr
  rw [Name.entries_smul]
  ext z
  rcases z with ⟨p,x⟩
  constructor
  · rintro ⟨⟨q,y⟩,h,he⟩
    obtain ⟨d,hd,rfl⟩ := mem_entries_rowName.mp h
    have hp : g • q = p := congrArg Prod.fst he
    have hx : g • Name.check p₀ (code d) = x := congrArg Prod.snd he
    have hb : ((g • q).localCondition a).val (n,g a n i,d) = some true := by rwa [smul_bit]
    exact mem_entries_rowName.mpr ⟨d,hp ▸ hb,hx.symm.trans (Name.smul_check g p₀ hTop _)⟩
  · intro h
    obtain ⟨d,hd,rfl⟩ := mem_entries_rowName.mp h
    let q := g⁻¹ • p
    have hp : g • q = p := smul_inv_smul g p
    have hq : (q.localCondition a).val (n,i,d) = some true := by rw [← smul_bit g q, hp]; exact hd
    exact ⟨(q,Name.check p₀ (code d)),mem_entries_rowName.mpr ⟨d,hq,rfl⟩,
      Prod.ext hp (Name.smul_check g p₀ hTop _)⟩

#print axioms swapAt_eq_smul
#print axioms row_value_iff
#print axioms smul_rowName

/-- Conditions distinguishing two prescribed rows at a single column. -/
def distinguishes (a : A) (n : ℕ) (i j : I a) : Set ℙ :=
  {p | ∃ d : D a, (p.localCondition a).val (n,i,d) = some false ∧
                    (p.localCondition a).val (n,j,d) = some true}

theorem distinguishes_dense [DecidableEq A] (a : A) (n : ℕ) {i j : I a} (hne : i ≠ j)
    (hν : ℵ₀ ≤ ν a) (hD : ν a ≤ #(D a)) (p : ℙ) :
    ∃ r : ℙ, r ≤ p ∧ r ∈ distinguishes a n i j := by
  classical
  let q := (p.localCondition a).val
  obtain ⟨d,hd⟩ := KYLocalCohen.exists_fresh_image (fun (z : Key (I a) (D a)) => z.2.2)
    (p.localCondition a).property hD
  have hd' : d ∉ usedColumns q := hd
  have hx : q (n,i,d) = none := column_none hd' n i
  have hy : q (n,j,d) = none := column_none hd' n j
  have hk : (n,j,d) ≠ (n,i,d) :=
    fun he => hne (congrArg (fun (x : Key (I a) (D a)) => x.2.1) he).symm
  let q₁ := write q (n,i,d) false
  have hj : q₁ (n,j,d) = none := by simp [q₁,write,Function.update_of_ne hk,hy]
  let q₂ := write q₁ (n,j,d) true
  have hsmall : KYLocalCohen.Small (ν a) q₂ :=
    write_small hν (write_small hν (p.localCondition a).property _ _) _ _
  let r := setLocal p a ⟨q₂,hsmall⟩
  have hr : KYLocalCohen.Extends q₂ q := (write_extends hj true).trans (write_extends hx false)
  refine ⟨r,?_,d,?_,?_⟩
  · intro b
    by_cases hb : b = a
    · subst b
      simpa only [r,setLocal_same] using hr
    · rw [show r.localCondition b = p.localCondition b from setLocal_other p hb _]
      exact KYLocalCohen.Extends.refl _
  · rw [show r.localCondition a = ⟨q₂,hsmall⟩ from setLocal_same p a _]
    simp [q₂,q₁,write,Function.update_of_ne (Ne.symm hk)]
  · rw [show r.localCondition a = ⟨q₂,hsmall⟩ from setLocal_same p a _]
    simp [q₂,write]

theorem row_values_ne_of_condition {p₀ : ℙ} {F : Set ℙ} (hF : p₀ ∈ F)
    (dir : ∀ {p q : ℙ}, p ∈ F → q ∈ F → ∃ r ∈ F, r ≤ p ∧ r ≤ q)
    {a : A} {n : ℕ} {i j : I a} {code : D a → ZFSet.{u}} (inj : Function.Injective code)
    {p : ℙ} (hp : p ∈ F) (h : p ∈ distinguishes a n i j) :
    Name.val F (rowName p₀ a n i code) ≠ Name.val F (rowName p₀ a n j code) := by
  rintro he
  obtain ⟨d,hi,hj⟩ := h
  have hm : code d ∈ Name.val F (rowName p₀ a n j code) :=
    (row_value_iff hF).mpr ⟨d,rfl,p,hp,hj⟩
  rw [← he] at hm
  obtain ⟨e,hed,q,hq,hq'⟩ := (row_value_iff hF).mp hm
  have he' := inj hed
  subst e
  obtain ⟨r,_,hrp,hrq⟩ := dir hp hq
  have hr₁ := hrp a hi
  have hr₂ := hrq a hq'
  exact Bool.noConfusion (Option.some.inj (hr₁.symm.trans hr₂))

theorem generic_row_values_ne [DecidableEq A] {p₀ : ℙ} {F : Set ℙ} (hF : p₀ ∈ F) {E : Set (Set ℙ)}
    (generic : Atomic.GenericOver E F)
    {a : A} {n : ℕ} {i j : I a} {code : D a → ZFSet.{u}} (inj : Function.Injective code)
    (hne : i ≠ j) (hν : ℵ₀ ≤ ν a) (hD : ν a ≤ #(D a)) (hE : distinguishes a n i j ∈ E) :
    Name.val F (rowName p₀ a n i code) ≠ Name.val F (rowName p₀ a n j code) := by
  obtain ⟨p,hp⟩ := generic.nonempty
  obtain ⟨r,hr,_,hd⟩ := generic.meet p hp _ hE (fun q _ => distinguishes_dense a n hne hν hD q)
  exact row_values_ne_of_condition hF generic.directed inj hr hd

#print axioms distinguishes_dense
#print axioms generic_row_values_ne

/-- Rows moved in one local block. -/
def moved {X : Type u} (g : Equiv.Perm X) : Set X := {x | g x ≠ x}

theorem moved_mul_subset {X : Type u} (g h : Equiv.Perm X) :
    moved (g*h) ⊆ moved g ∪ moved h := by
  classical
  intro x hx
  by_cases hh : h x = x
  · left
    intro he
    apply hx
    change g (h x) = x
    rw [hh,he]
  · exact Or.inr hh

theorem moved_inv {X : Type u} (g : Equiv.Perm X) : moved g⁻¹ = moved g := by
  ext x
  change ((g⁻¹) x ≠ x) ↔ (g x ≠ x)
  apply not_congr
  constructor
  · intro h
    exact (congrArg g h.symm).trans (g.apply_symm_apply x)
  · intro h
    exact (congrArg g.symm h.symm).trans (g.symm_apply_apply x)

def activeRows (g : Rows I) : Set A := {a | ∃ n, g a n ≠ 1}

theorem activeRows_mul_subset (g h : Rows I) :
    activeRows (g*h) ⊆ activeRows g ∪ activeRows h := by
  classical
  rintro a ⟨n,hn⟩
  by_cases hg : g a n = 1
  · right
    refine ⟨n,?_⟩
    intro hh
    apply hn
    simp [hg,hh]
  · exact Or.inl ⟨n,hg⟩

theorem activeRows_inv (g : Rows I) : activeRows g⁻¹ = activeRows g := by
  ext a
  simp [activeRows]

theorem eastonBounded_union {s t : Set A} (hs : EastonBounded stage cutoffs s)
    (ht : EastonBounded stage cutoffs t) : EastonBounded stage cutoffs (s ∪ t) := by
  intro δ hδ
  obtain ⟨b,hb,hs'⟩ := hs δ hδ
  obtain ⟨c,hc,ht'⟩ := ht δ hδ
  refine ⟨max b c,max_lt hb hc,?_⟩
  intro a ha hδa
  rcases ha with hsa | hta
  · exact (hs' hsa hδa).trans (le_max_left _ _)
  · exact (ht' hta hδa).trans (le_max_right _ _)

/-- The actual Easton-supported row group, moving fewer than the local
cardinal many rows in each block. -/
def allowedRows (I : A → Type u) (ν : A → Cardinal.{u})
    (stage : A → Ordinal.{u}) (cutoffs : Set Ordinal.{u})
    (hν : ∀ a, ℵ₀ ≤ ν a) (hcut : ∀ δ ∈ cutoffs, ∃ β, β < δ) : Subgroup (Rows I) where
  carrier := {g | (∀ a n, #(moved (g a n)) < ν a) ∧ EastonBounded stage cutoffs (activeRows g)}
  one_mem' := by
    constructor
    · intro a n
      simpa [moved] using (Cardinal.aleph0_pos.trans_le (hν a))
    · intro δ hδ
      obtain ⟨b,hb⟩ := hcut δ hδ
      refine ⟨b,hb,?_⟩
      rintro a ⟨n,h⟩
      exact (h rfl).elim
  mul_mem' := by
    rintro g h ⟨hGloc,hG⟩ ⟨hHloc,hH⟩
    constructor
    · intro a n
      change #(moved (g a n * h a n)) < ν a
      exact (Cardinal.mk_le_mk_of_subset (moved_mul_subset _ _)).trans_lt
        ((Cardinal.mk_union_le _ _).trans_lt
          (Cardinal.add_lt_of_lt (hν a) (hGloc a n) (hHloc a n)))
    · exact (eastonBounded_union hG hH).mono (activeRows_mul_subset _ _)
  inv_mem' := by
    rintro g ⟨hg,h⟩
    constructor
    · intro a n
      change #(moved ((g a n)⁻¹)) < ν a
      rw [moved_inv]
      exact hg a n
    · rwa [activeRows_inv]

theorem rowSwapAt_allowed [DecidableEq A] (a : A) [DecidableEq (I a)] (n : ℕ) (i j : I a)
    (hν : ∀ b, ℵ₀ ≤ ν b) (hcut : ∀ δ ∈ cutoffs, ∃ β, β < δ) :
    rowSwapAt a n i j ∈ allowedRows I ν stage cutoffs hν hcut := by
  exact ⟨fun b k => rowSwapAt_small a b n k i j hν,
    rowSwapAt_easton a n i j hcut⟩

#print axioms rowSwapAt_allowed

section Blocks

open UniformSupportChoice (blockFix blockFix_mem)
open UniformSupportChoice.ActualNameBridge (kpairName smul_kpairName val_kpairName kpairName_hs)
open KYGroundModel (Generated)

variable (L : Subgroup (Rows I))

theorem rowName_hs (p₀ : ℙ) (hTop : ∀ g : Rows I, g • p₀ = p₀)
    (a : A) (n : ℕ) (i : I a) (code : D a → ZFSet.{u}) :
    Name.HS (Generated (blockFix I L)) (rowName p₀ a n i code) := by
  refine (Name.hs_iff _ _).mpr ⟨KYGroundModel.symmetric_iff.mpr ⟨n+1,?_⟩,?_⟩
  · intro g hg
    change (g.val : Rows I) • rowName p₀ a n i code = _
    have hr := (blockFix_mem I L).mp hg a n (Nat.lt_succ_self n)
    rw [smul_rowName _ _ (hTop g.val), hr]
    rfl
  · rintro x ⟨p,hp⟩
    obtain ⟨d,_,rfl⟩ := mem_entries_rowName.mp hp
    exact KYGroundModel.check_hs (blockFix I L) p₀ (fun g => hTop g.val) (code d)

/-- The set of all rows in a single block. -/
noncomputable def blockName (p₀ : ℙ) (a : A) (n : ℕ) (code : D a → ZFSet.{u}) : Name ℙ :=
  Name.mk ⟨I a,fun _ => p₀,fun i => Quotient.out (rowName p₀ a n i code)⟩

theorem entries_block_iff {p₀ p : ℙ} {a : A} {n : ℕ} {code : D a → ZFSet.{u}} {x : Name ℙ} :
    (p,x) ∈ Name.entries (blockName p₀ a n code) ↔ p = p₀ ∧ ∃ i, x = rowName p₀ a n i code := by
  constructor
  · rintro ⟨i,hi⟩
    have hp : p₀ = p := congrArg Prod.fst hi
    have hx : Name.mk (Quotient.out (rowName p₀ a n i code)) = x := congrArg Prod.snd hi
    exact ⟨hp.symm,i,hx.symm.trans (Quotient.out_eq _)⟩
  · rintro ⟨hp,i,rfl⟩
    subst p
    exact ⟨i,Prod.ext rfl (Quotient.out_eq _)⟩

theorem val_block_iff {p₀ : ℙ} {F : Set ℙ} (hF : p₀ ∈ F) {a : A} {n : ℕ}
    {code : D a → ZFSet.{u}} {x : ZFSet.{u}} :
    x ∈ Name.val F (blockName p₀ a n code) ↔ ∃ i, x = Name.val F (rowName p₀ a n i code) := by
  rw [Name.mem_val_iff]
  constructor
  · rintro ⟨p,_,y,hy,hv⟩
    obtain ⟨_,i,rfl⟩ := entries_block_iff.mp hy
    exact ⟨i,hv.symm⟩
  · rintro ⟨i,rfl⟩
    exact ⟨p₀,hF,rowName p₀ a n i code,entries_block_iff.mpr ⟨rfl,i,rfl⟩,rfl⟩

theorem smul_blockName (g : Rows I) (p₀ : ℙ) (hTop : g • p₀ = p₀)
    (a : A) (n : ℕ) (code : D a → ZFSet.{u}) :
    g • blockName p₀ a n code = blockName p₀ a n code := by
  apply Name.eq_iff_entries.mpr
  rw [Name.entries_smul]
  ext z
  rcases z with ⟨p,x⟩
  constructor
  · rintro ⟨⟨q,y⟩,h,he⟩
    obtain ⟨hq,i,hy⟩ := entries_block_iff.mp h
    subst q
    subst y
    have hp : g • p₀ = p := congrArg Prod.fst he
    have hx : g • rowName p₀ a n i code = x := congrArg Prod.snd he
    exact entries_block_iff.mpr ⟨hp.symm.trans hTop,g a n i,
      hx.symm.trans (smul_rowName g p₀ hTop a n i code)⟩
  · intro h
    obtain ⟨hp,i,rfl⟩ := entries_block_iff.mp h
    subst p
    let j := (g a n)⁻¹ i
    have hj : g a n j = i := (g a n).apply_symm_apply i
    have hr := smul_rowName g p₀ hTop a n j code
    rw [hj] at hr
    exact ⟨(p₀,rowName p₀ a n j code),entries_block_iff.mpr ⟨rfl,j,rfl⟩,Prod.ext hTop hr⟩

theorem blockName_hs (p₀ : ℙ) (hTop : ∀ g : Rows I, g • p₀ = p₀)
    (a : A) (n : ℕ) (code : D a → ZFSet.{u}) :
    Name.HS (Generated (blockFix I L)) (blockName p₀ a n code) := by
  refine (Name.hs_iff _ _).mpr ⟨KYGroundModel.symmetric_iff.mpr ⟨0,?_⟩,?_⟩
  · intro g _
    exact smul_blockName g.val p₀ (hTop g.val) a n code
  · rintro x ⟨p,hp⟩
    obtain ⟨_,i,rfl⟩ := entries_block_iff.mp hp
    exact rowName_hs L p₀ hTop a n i code

def natCode (n : ℕ) : ZFSet.{u} := ZFSet.mk (PSet.ofNat n)

noncomputable def blockPairName (p₀ : ℙ) (a : A) (n : ℕ) (code : D a → ZFSet.{u}) : Name ℙ :=
  kpairName p₀ (Name.check p₀ (natCode n)) (blockName p₀ a n code)

/-- The countable family of nonempty block sets, as a graph of actual
Kuratowski pairs indexed by ground positive or zero natural numbers. -/
noncomputable def familyName (p₀ : ℙ) (a : A) (code : D a → ZFSet.{u}) : Name ℙ :=
  Name.mk ⟨ULift.{u} ℕ,fun _ => p₀,fun n => Quotient.out (blockPairName p₀ a n.down code)⟩

theorem entries_family_iff {p₀ p : ℙ} {a : A} {code : D a → ZFSet.{u}} {x : Name ℙ} :
    (p,x) ∈ Name.entries (familyName p₀ a code) ↔ p = p₀ ∧ ∃ n, x = blockPairName p₀ a n code := by
  constructor
  · rintro ⟨n,hn⟩
    have hp : p₀ = p := congrArg Prod.fst hn
    have hx : Name.mk (Quotient.out (blockPairName p₀ a n.down code)) = x := congrArg Prod.snd hn
    exact ⟨hp.symm,n.down,hx.symm.trans (Quotient.out_eq _)⟩
  · rintro ⟨hp,n,rfl⟩
    subst p
    exact ⟨⟨n⟩,Prod.ext rfl (Quotient.out_eq _)⟩

theorem val_family_iff {p₀ : ℙ} {F : Set ℙ} (hF : p₀ ∈ F) {a : A}
    {code : D a → ZFSet.{u}} {x : ZFSet.{u}} :
    x ∈ Name.val F (familyName p₀ a code) ↔
      ∃ n, x = ZFSet.pair (natCode n) (Name.val F (blockName p₀ a n code)) := by
  have hp : ∀ n, Name.val F (blockPairName p₀ a n code) =
      ZFSet.pair (natCode n) (Name.val F (blockName p₀ a n code)) := by
    intro n
    rw [blockPairName,val_kpairName hF,Name.val_check hF]
  rw [Name.mem_val_iff]
  constructor
  · rintro ⟨p,_,y,hy,hv⟩
    obtain ⟨_,n,rfl⟩ := entries_family_iff.mp hy
    exact ⟨n,hv.symm.trans (hp n)⟩
  · rintro ⟨n,rfl⟩
    exact ⟨p₀,hF,blockPairName p₀ a n code,entries_family_iff.mpr ⟨rfl,n,rfl⟩,hp n⟩

theorem smul_blockPairName (g : Rows I) (p₀ : ℙ) (hTop : g • p₀ = p₀)
    (a : A) (n : ℕ) (code : D a → ZFSet.{u}) :
    g • blockPairName p₀ a n code = blockPairName p₀ a n code := by
  rw [blockPairName,smul_kpairName g _ hTop,Name.smul_check g p₀ hTop,smul_blockName g p₀ hTop]

theorem smul_familyName (g : Rows I) (p₀ : ℙ) (hTop : g • p₀ = p₀)
    (a : A) (code : D a → ZFSet.{u}) :
    g • familyName p₀ a code = familyName p₀ a code := by
  apply Name.eq_iff_entries.mpr
  rw [Name.entries_smul]
  ext z
  rcases z with ⟨p,x⟩
  constructor
  · rintro ⟨⟨q,y⟩,h,he⟩
    obtain ⟨hq,n,hy⟩ := entries_family_iff.mp h
    subst q
    subst y
    have hp : g • p₀ = p := congrArg Prod.fst he
    have hx : g • blockPairName p₀ a n code = x := congrArg Prod.snd he
    exact entries_family_iff.mpr ⟨hp.symm.trans hTop,n,
      hx.symm.trans (smul_blockPairName g p₀ hTop a n code)⟩
  · rintro h
    obtain ⟨hp,n,rfl⟩ := entries_family_iff.mp h
    subst p
    exact ⟨(p₀,blockPairName p₀ a n code),entries_family_iff.mpr ⟨rfl,n,rfl⟩,
      Prod.ext hTop (smul_blockPairName g p₀ hTop a n code)⟩

theorem familyName_hs (p₀ : ℙ) (hTop : ∀ g : Rows I, g • p₀ = p₀)
    (a : A) (code : D a → ZFSet.{u}) :
    Name.HS (Generated (blockFix I L)) (familyName p₀ a code) := by
  refine (Name.hs_iff _ _).mpr ⟨KYGroundModel.symmetric_iff.mpr ⟨0,?_⟩,?_⟩
  · intro g _
    exact smul_familyName g.val p₀ (hTop g.val) a code
  · rintro x ⟨p,hp⟩
    obtain ⟨_,n,rfl⟩ := entries_family_iff.mp hp
    exact kpairName_hs (UniformSupportChoice.blockFix_antitone I L) p₀ (fun g => hTop g.val)
      (KYGroundModel.check_hs (blockFix I L) p₀ (fun g => hTop g.val) (natCode n))
      (blockName_hs L p₀ hTop a n code)

/-- Ground-code admission of the single actual family name is the only
remaining admission input to obtain its evaluated family in W. -/
theorem family_in_W (V : KYGroundModel.GroundArena ℙ) (p₀ : ℙ)
    (hTop : ∀ g : Rows I, g • p₀ = p₀) (a : A) (code : D a → ZFSet.{u})
    (F : Set ℙ) (groundFamily : V.admits (familyName p₀ a code)) :
    KYGroundModel.InW V (Generated (blockFix I L)) F (Name.val F (familyName p₀ a code)) :=
  ⟨familyName p₀ a code,groundFamily,familyName_hs L p₀ hTop a code,rfl⟩

theorem block_value_nonempty (p₀ : ℙ) (F : Set ℙ) (hF : p₀ ∈ F)
    (a : A) [Nonempty (I a)] (n : ℕ) (code : D a → ZFSet.{u}) : Name.val F (blockName p₀ a n code) ≠ ∅ := by
  obtain ⟨i⟩ := ‹Nonempty (I a)›
  have h := (val_block_iff (a := a) (n := n) (code := code) hF).mpr ⟨i,rfl⟩
  exact fun he => ZFSet.notMem_empty _ (he ▸ h)

end Blocks

#print axioms blockName_hs
#print axioms val_family_iff
#print axioms familyName_hs

section Choice

open Atomic
open UniformSupportChoice (blockFix blockFix_mem)
open UniformSupportChoice.ActualNameBridge (kpairName smul_kpairName)

/-- The standard von Neumann encoding specializes the arbitrary
injective column code to actual ordinal columns. -/
noncomputable def ordinalColumnCode (α : Ordinal.{u}) (d : Set.Iio α) : ZFSet.{u} := d.val.toZFSet

theorem ordinalColumnCode_injective (α : Ordinal.{u}) :
    Function.Injective (ordinalColumnCode α) :=
  fun {_ _} h => Subtype.ext (Ordinal.toZFSet_injective h)

theorem check_entry_iff {p₀ p : ℙ} (x : ZFSet.{u}) (c : Name ℙ) :
    (p,c) ∈ Name.entries (Name.check p₀ x) ↔ p = p₀ ∧ ∃ y ∈ x, c = Name.check p₀ y := by
  induction x using Quotient.inductionOn with
  | _ z =>
    rcases z with ⟨J,f⟩
    change (p,c) ∈ Name.entries (Name.check p₀ (ZFSet.mk ⟨J,f⟩)) ↔ _
    rw [Name.check_mk]
    constructor
    · rintro ⟨i,hi⟩
      have hp : p₀ = p := congrArg Prod.fst hi
      have hc : Name.mk (RawName.check p₀ (f i)) = c := congrArg Prod.snd hi
      refine ⟨hp.symm,ZFSet.mk (f i),?_ ,hc.symm.trans (Name.check_mk _ _).symm⟩
      exact ZFSet.mk_mem_iff.mpr ⟨i,PSet.Equiv.rfl⟩
    · rintro ⟨hp,y,hy,rfl⟩
      subst p
      have hy' : ZFSet.mk y.out ∈ ZFSet.mk (⟨J,f⟩ : PSet.{u}) := (ZFSet.mk_out y).symm ▸ hy
      obtain ⟨i,hi⟩ := ZFSet.mk_mem_iff.mp hy'
      have he : ZFSet.mk (f i) = y := (ZFSet.sound hi).symm.trans (ZFSet.mk_out y)
      refine ⟨i,Prod.ext rfl ?_⟩
      exact (Name.check_mk _ _).symm.trans (congrArg (Name.check p₀) he)

/-- Syntactic check equality soundness, directly from the existing atomic
clauses and Foundation; it does not postulate a generic through p. -/
theorem eqForce_check_sound (p₀ : ℙ) (hTop : ∀ p : ℙ, p ≤ p₀) (x : ZFSet.{u}) :
    ∀ (y : ZFSet.{u}) (p : ℙ), EqForce p (Name.check p₀ x) (Name.check p₀ y) → x = y := by
  induction x using ZFSet.mem_wf.induction with
  | h x ih =>
    intro y p hp
    obtain ⟨hl,hr⟩ := (eqForce_iff _ _ _).mp hp
    apply ZFSet.ext
    intro z
    constructor
    · intro hz
      have he := (check_entry_iff (p₀ := p₀) (p := p₀) x (Name.check p₀ z)).mpr
        ⟨rfl,z,hz,rfl⟩
      have hm := hl p₀ _ he p le_rfl (hTop p)
      obtain ⟨q,_,r,w,hw,_,hf⟩ := (memForce_iff _ _ _).mp hm p le_rfl
      obtain ⟨_,b,hb,rfl⟩ := (check_entry_iff _ _).mp hw
      exact (ih z hz b q hf).symm ▸ hb
    · intro hz
      have he := (check_entry_iff (p₀ := p₀) (p := p₀) y (Name.check p₀ z)).mpr
        ⟨rfl,z,hz,rfl⟩
      have hm := hr p₀ _ he p le_rfl (hTop p)
      obtain ⟨q,_,r,w,hw,_,hf⟩ := (revMemForce_iff _ _ _).mp hm p le_rfl
      obtain ⟨_,b,hb,rfl⟩ := (check_entry_iff _ _).mp hw
      exact (ih b hb z q hf) ▸ hb

/-- An assigned unequal bit already refutes forced equality of the
canonical row names at that condition. -/
theorem not_eqForce_rows_of_bits (p₀ : ℙ) (hTop : ∀ p : ℙ, p ≤ p₀)
    {a : A} {n : ℕ} {i j : I a} (code : D a → ZFSet.{u}) (inj : Function.Injective code)
    {p : ℙ} {d : D a}
    (hi : (p.localCondition a).val (n,i,d) = some false)
    (hj : (p.localCondition a).val (n,j,d) = some true) :
    ¬ EqForce p (rowName p₀ a n i code) (rowName p₀ a n j code) := by
  intro h
  have he := (mem_entries_rowName (p₀ := p₀) (p := p) (a := a) (n := n) (i := j)
    (code := code) (x := Name.check p₀ (code d))).mpr ⟨d,hj,rfl⟩
  have hm := ((eqForce_iff _ _ _).mp h).2 p _ he p le_rfl le_rfl
  obtain ⟨q,hqp,r,w,hw,hqr,hEq⟩ := (revMemForce_iff _ _ _).mp hm p le_rfl
  obtain ⟨e,hr,rfl⟩ := mem_entries_rowName.mp hw
  have hd := inj (eqForce_check_sound p₀ hTop _ _ _ hEq)
  subst e
  have hfalse := hqp a hi
  have htrue := hqr a hr
  exact Bool.noConfusion (Option.some.inj (hfalse.symm.trans htrue))

/-- The forced decision that the chosen function's graph contains the
Kuratowski pair (n, row i in block n). -/
def forcesChoiceValue (p₀ : ℙ) (a : A) (code : D a → ZFSet.{u})
    (f : Name ℙ) (p : ℙ) (n : ℕ) (i : I a) : Prop :=
  MemForce p (kpairName p₀ (Name.check p₀ (natCode n)) (rowName p₀ a n i code)) f

theorem smul_forcesChoiceValue (g : Rows I) (p₀ : ℙ) (hTop : g • p₀ = p₀)
    {a : A} {code : D a → ZFSet.{u}} {f : Name ℙ} {p : ℙ} {n : ℕ} {i : I a}
    (h : forcesChoiceValue p₀ a code f p n i) :
    forcesChoiceValue p₀ a code (g • f) (g • p) n (g a n i) := by
  have hs := (atomic_equivariant (fun (g : Rows I) p q => smul_extends_iff g p q) g p
    (kpairName p₀ (Name.check p₀ (natCode n)) (rowName p₀ a n i code)) f).2.1.mpr h
  simpa only [forcesChoiceValue,smul_kpairName g p₀ hTop,Name.smul_check g p₀ hTop,
    smul_rowName g p₀ hTop] using hs

/-- Exact interface remaining to instantiate from the supported choice
hypothesis. Functionality is only the usual forcing-level single-valued law
for decisions about this graph; no swapped law or incompatible-bits law is
provided here. -/
theorem no_supported_row_choice [DecidableEq A] (hν : ∀ b, ℵ₀ ≤ ν b)
    (hcut : ∀ δ ∈ cutoffs, ∃ β, β < δ) (a : A) [DecidableEq (I a)]
    (hI : ν a ≤ #(I a)) (hD : ν a ≤ #(D a)) (code : D a → ZFSet.{u})
    (inj : Function.Injective code) (f : Name ℙ) (p : ℙ)
    (hf : Name.HS (KYGroundModel.Generated
      (blockFix I (allowedRows I ν stage cutoffs hν hcut))) f)
    (functional : ∀ q ≤ p, ∀ n i j,
      forcesChoiceValue (topCondition hν hcut) a code f q n i →
      forcesChoiceValue (topCondition hν hcut) a code f q n j →
      EqForce q (rowName (topCondition hν hcut) a n i code) (rowName (topCondition hν hcut) a n j code))
    (decides : ∀ n, ∃ q : ℙ, q ≤ p ∧ ∃ i, forcesChoiceValue (topCondition hν hcut) a code f q n i) :
    False := by
  let L := allowedRows I ν stage cutoffs hν hcut
  let p₀ : ℙ := topCondition hν hcut
  obtain ⟨m,hm⟩ := KYGroundModel.symmetric_iff.mp ((Name.hs_iff _ _).mp hf).1
  obtain ⟨q,hqp,i,hq⟩ := decides m
  obtain ⟨j,d,r,_,_,hrq,hrs,hfalse,htrue,_⟩ :=
    KYEastonCohen.fresh_transposition q a (hν a) hI hD m i
  let g : L := ⟨rowSwapAt a m i j,rowSwapAt_allowed a m i j hν hcut⟩
  have hg : g ∈ blockFix I L m := by
    apply (blockFix_mem I L).mpr
    intro b k hk
    exact rowSwapAt_fixes_prefix a b (Nat.le_refl m) hk i j
  have hfix : (g.val : Rows I) • f = f := hm g hg
  have hq' : (g.val : Rows I) • q = swapAt q a m i j := (swapAt_eq_smul q a m i j).symm
  have hi : (g.val : Rows I) a m i = j := by
    change rowSwapAt a m i j a m i = j
    rw [rowSwapAt_same,Equiv.swap_apply_left]
  have hs := smul_forcesChoiceValue g.val p₀ (smul_top hν hcut g.val) hq
  rw [hfix,hq',hi] at hs
  have hFi : forcesChoiceValue p₀ a code f r m i := memForce_mono hrq hq
  have hFj : forcesChoiceValue p₀ a code f r m j := memForce_mono hrs hs
  exact not_eqForce_rows_of_bits p₀ (top_greatest hν hcut) code inj hfalse htrue
    (functional r (le_trans hrq hqp) m i j hFi hFj)

end Choice

#print axioms eqForce_check_sound
#print axioms not_eqForce_rows_of_bits
#print axioms no_supported_row_choice

end KYCohenNames
