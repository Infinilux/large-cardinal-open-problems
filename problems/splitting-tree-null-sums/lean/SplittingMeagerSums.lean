import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Fintype.Pi
import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Instances.Discrete
import Mathlib.Topology.Compactness.Compact
import Mathlib.Tactic

/-!
# APAL Problem 1: simultaneous preservation of finite meager sums

The finite-front proof below implements Schilhan's finite difference
witness argument, Lemmas 4.10 and 4.15 of arXiv:2009.06445v2.
We formulate the simultaneous avoidance conclusion for an arbitrary
countable dense-open sequence directly, without set-theoretic genericity.
-/

namespace SplittingMeagerSums
open Set Filter Function
open scoped BigOperators Pointwise Topology
noncomputable section

abbrev Bit := ZMod 2
abbrev Config := ℕ → Bit
local instance : TopologicalSpace Bit := ⊥
local instance : DiscreteTopology Bit := ⟨rfl⟩

structure Node where
  len : ℕ
  val : Fin len → Bit

instance : Countable Node := by
  let f : Node → Σ n : ℕ, Fin n → Bit := fun s => ⟨s.len,s.val⟩
  apply Function.Injective.countable (f := f)
  intro a b hab
  rcases a with ⟨n,x⟩
  rcases b with ⟨m,y⟩
  cases hab
  rfl

def takeNode (x : Config) (n : ℕ) : Node := ⟨n, fun i => x i⟩
def Ext (s t : Node) : Prop :=
  s.len ≤ t.len ∧ ∀ i (hs : i<s.len) (ht : i<t.len), s.val ⟨i,hs⟩=t.val ⟨i,ht⟩
def ExtConfig (s : Node) (x : Config) : Prop :=
  ∀ i : Fin s.len, s.val i = x i
lemma ext_refl (s : Node) : Ext s s := ⟨le_rfl, by intros; rfl⟩
lemma ext_trans {s t u : Node} (h : Ext s t) (h' : Ext t u) : Ext s u := by
  refine ⟨h.1.trans h'.1, fun i hi hu => ?_⟩
  exact (h.2 i hi (hi.trans_le h.1)).trans (h'.2 i (hi.trans_le h.1) hu)
lemma ext_config_trans {s t : Node} {x : Config} (h : Ext s t) (hx : ExtConfig t x) :
    ExtConfig s x := by
  intro i
  exact (h.2 i i.isLt (i.isLt.trans_le h.1)).trans (hx ⟨i,i.isLt.trans_le h.1⟩)
lemma ext_takeNode {x : Config} {n : ℕ} {s : Node} (h : s.len≤n) (hx : ExtConfig s x) :
    Ext s (takeNode x n) := ⟨h,fun i hi _ => hx ⟨i,hi⟩⟩
lemma takeNode_ext {x : Config} {n : ℕ} {s : Node} (h : n≤s.len) (hx : ExtConfig s x) :
    Ext (takeNode x n) s := ⟨h,fun i _ hi => (hx ⟨i,hi⟩).symm⟩

def HasBit (t : Node) (n : ℕ) (a : Bit) : Prop :=
  ∃ h : n<t.len, t.val ⟨n,h⟩=a
lemma hasBit_up {s t : Node} (h : Ext s t) {n : ℕ} {a : Bit} (hs : HasBit s n a) :
    HasBit t n a := by
  obtain ⟨hn,ha⟩ := hs
  exact ⟨hn.trans_le h.1,(h.2 _ hn _).symm.trans ha⟩
lemma hasBit_down {s t : Node} (h : Ext s t) {n : ℕ} {a : Bit} (hn : n<s.len)
    (ht : HasBit t n a) : HasBit s n a := by
  obtain ⟨htn,ha⟩ := ht
  exact ⟨hn,(h.2 _ hn htn).trans ha⟩

def Can (T : Set Node) (s : Node) (n : ℕ) (a : Bit) : Prop :=
  ∃ t∈T, Ext s t ∧ HasBit t n a

def IsSplitting (T : Set Node) : Prop :=
  T.Nonempty ∧ (∀ {s t}, t∈T → Ext s t → s∈T) ∧
  ∀ s∈T, ∃ N : ℕ, ∀ n≥N, ∀ a : Bit, Can T s n a

def body (T : Set Node) : Set Config := {x | ∀ n, takeNode x n ∈ T}

lemma long_extension {T : Set Node} (hT : IsSplitting T) {s : Node} (hs : s∈T)
    (m : ℕ) : ∃ t∈T, Ext s t ∧ m≤t.len := by
  obtain ⟨N,hN⟩ := hT.2.2 s hs
  obtain ⟨t,ht,hst,hn,_⟩ := hN (max N m) (le_max_left _ _) 0
  exact ⟨t,ht,hst,(le_max_right _ _).trans hn.le⟩

/-- Only finitely many coordinates attainable above the old anchor
are not attainable above the new anchor. Each lost value is preserved
by a finite witness extending the old anchor. -/
lemma finite_transfer {T : Set Node} (hT : IsSplitting T)
    {u v : Node} (hu : u∈T) (hv : v∈T) (m : ℕ) :
    ∃ W : Finset Node,
      (∀ w∈W, w∈T ∧ Ext u w ∧ m≤w.len) ∧
      ∀ n a, Can T u n a → (∃ w∈W, HasBit w n a) ∨ Can T v n a := by
  classical
  obtain ⟨N,hN⟩ := hT.2.2 v hv
  have hp (p : Fin N × Bit) : ∃ w∈T, Ext u w ∧ m≤w.len ∧
      (Can T u p.1 p.2 → HasBit w p.1 p.2) := by
    by_cases hc : Can T u p.1 p.2
    · obtain ⟨t,ht,hut,hbit⟩ := hc
      obtain ⟨w,hw,htw,hl⟩ := long_extension hT ht m
      exact ⟨w,hw,ext_trans hut htw,hl,fun _ => hasBit_up htw hbit⟩
    · obtain ⟨w,hw,huw,hl⟩ := long_extension hT hu m
      exact ⟨w,hw,huw,hl,fun h => (hc h).elim⟩
  choose w hw hwu hwl hwb using hp
  refine ⟨Finset.univ.image w, ?_,?_⟩
  · intro t ht
    obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp ht
    exact ⟨hw p,hwu p,hwl p⟩
  · intro n a hc
    by_cases hn : N≤n
    · exact Or.inr (hN n hn a)
    · let p : Fin N × Bit := (⟨n,by omega⟩,a)
      exact Or.inl ⟨w p,Finset.mem_image.mpr ⟨p,Finset.mem_univ _,rfl⟩,hwb p hc⟩

/-- Two-sided refinement: every new leaf extends some former leaf,
and every former leaf retains a descendant.  No antichain assumption
is needed, because the subsequent construction retains parent labels. -/
def Refines (F G : Finset Node) : Prop :=
  (∀ t∈G, ∃ s∈F, Ext s t) ∧ (∀ s∈F, ∃ t∈G, Ext s t)

lemma refines_refl (F : Finset Node) : Refines F F :=
  ⟨fun s hs => ⟨s,hs,ext_refl s⟩,fun s hs => ⟨s,hs,ext_refl s⟩⟩
lemma refines_trans {F G H : Finset Node} (h : Refines F G) (h' : Refines G H) :
    Refines F H := by
  constructor
  · intro t ht
    obtain ⟨s,hs,hst⟩ := h'.1 t ht
    obtain ⟨u,hu,hus⟩ := h.1 s hs
    exact ⟨u,hu,ext_trans hus hst⟩
  · intro u hu
    obtain ⟨s,hs,hus⟩ := h.2 u hu
    obtain ⟨t,ht,hst⟩ := h'.2 s hs
    exact ⟨t,ht,ext_trans hus hst⟩

/-- Coordinatewise dense-open relations on finite tuples of tree nodes. -/
def DenseOpen (T : Set Node) {k : ℕ} (D : (Fin k → Node) → Prop) : Prop :=
  (∀ f : Fin k → Node, (∀ i, f i∈T) →
    ∃ g : Fin k → Node, (∀ i, g i∈T ∧ Ext (f i) (g i)) ∧ D g) ∧
  (∀ f g : Fin k → Node, D f → (∀ i, g i∈T ∧ Ext (f i) (g i)) → D g)

/-- Finitely many indexed nodes can be simultaneously strengthened for
all injectively indexed k-tuples. Distinct indices are essential, not
distinct initial node values. -/
lemma finite_strengthen {T : Set Node} {k : ℕ} {D : (Fin k → Node) → Prop}
    (hD : DenseOpen T D) {ι : Type} [Fintype ι] (f : ι → Node) (hf : ∀ i, f i∈T) :
    ∃ g : ι → Node, (∀ i, g i∈T ∧ Ext (f i) (g i)) ∧
      ∀ e : Fin k → ι, Injective e → D (g ∘ e) := by
  classical
  have ih (E : Finset (Fin k → ι)) : ∃ g : ι → Node,
      (∀ i, g i∈T ∧ Ext (f i) (g i)) ∧
      ∀ e∈E, Injective e → D (g ∘ e) := by
    induction E using Finset.induction_on with
    | empty => exact ⟨f,fun i => ⟨hf i,ext_refl _⟩,by simp⟩
    | @insert e E he hE =>
      obtain ⟨g,hg,hgood⟩ := hE
      by_cases hinj : Injective e
      · obtain ⟨q,hq,hqD⟩ := hD.1 (g ∘ e) (fun i => (hg (e i)).1)
        let g' := Function.extend e q g
        have hge : ∀ i, g' i∈T ∧ Ext (g i) (g' i) := by
          intro i
          by_cases hi : i∈range e
          · obtain ⟨j,rfl⟩ := hi
            rw [show g' (e j)=q j from hinj.extend_apply _ _ _]
            exact hq j
          · rw [show g' i=g i from extend_apply' _ _ _ hi]
            exact ⟨(hg i).1,ext_refl _⟩
        refine ⟨g',fun i => ⟨(hge i).1,ext_trans (hg i).2 (hge i).2⟩,?_⟩
        intro e' he' heinj
        rcases Finset.mem_insert.mp he' with rfl | he'
        · have heq : g' ∘ e' = q := funext fun j => hinj.extend_apply _ _ _
          rwa [heq]
        · exact hD.2 _ _ (hgood _ he' heinj) (fun j => hge (e' j))
      · exact ⟨g,hg,fun e' he' heinj => by
          rcases Finset.mem_insert.mp he' with rfl | hmem
          · exact (hinj heinj).elim
          · exact hgood _ hmem heinj⟩
  obtain ⟨g,hg,hgood⟩ := ih Finset.univ
  exact ⟨g,hg,fun e he => hgood e (Finset.mem_univ _) he⟩

/-- Each old parent carries two labelled finite collections of descendants.
The distinguished anchor accounts for all coordinate values not yet
witnessed by a finite descendant.  Parent and side labels allow us
to retain a reserve while imposing a relation on the opposite side. -/
structure Frame (T : Set Node) {ι : Type} (parent : ι → Node) (m : ℕ) where
  F : ι → Bool → Finset Node
  all : ∀ i b t, t∈F i b → t∈T ∧ Ext (parent i) t ∧ m≤t.len
  nonempty : ∀ i b, (F i b).Nonempty
  color : ι → Bool
  anchor : ι → Node
  anchor_mem : ∀ i, anchor i∈F i (color i)
  coverage : ∀ i n a, Can T (parent i) n a →
    (∃ b t, t∈F i b ∧ HasBit t n a) ∨ Can T (anchor i) n a

variable {T : Set Node} {ι : Type} {parent : ι → Node} {m : ℕ}

def Frame.Ref (A B : Frame T parent m) : Prop :=
  ∀ i b, Refines (A.F i b) (B.F i b)

lemma Frame.ref_refl (A : Frame T parent m) : A.Ref A := fun _ _ => refines_refl _
lemma Frame.ref_trans {A B C : Frame T parent m} (h : A.Ref B) (h' : B.Ref C) :
    A.Ref C := fun i b => refines_trans (h i b) (h' i b)

lemma seed_frame (hT : IsSplitting T) (hp : ∀ i, parent i∈T) :
    Nonempty (Frame T parent m) := by
  classical
  choose v hv hve hvl using (fun i => long_extension hT (hp i) m)
  have hW (i : ι) := finite_transfer hT (hp i) (hv i) m
  choose W hW hC using hW
  let F : ι → Bool → Finset Node := fun i _ => insert (v i) (W i)
  refine ⟨⟨F,?_,?_,fun _ => false,v,?_,?_⟩⟩
  · intro i b t ht
    rcases Finset.mem_insert.mp ht with rfl | ht
    · exact ⟨hv i,hve i,hvl i⟩
    · exact hW i t ht
  · intro i b
    exact ⟨v i,Finset.mem_insert_self _ _⟩
  · intro i
    exact Finset.mem_insert_self _ _
  · intro i n a hc
    rcases hC i n a hc with ⟨t,ht,hb⟩ | hc'
    · exact Or.inl ⟨false,t,Finset.mem_insert_of_mem ht,hb⟩
    · exact Or.inr hc'

/-- Move an anchor to a prescribed side by adding its lost finite
witnesses only beneath the old anchor. All previous relations, on
arbitrary selections of sides, are preserved by refinement. -/
lemma retarget (hT : IsSplitting T) (A : Frame T parent m) (c : ι → Bool) :
    ∃ B : Frame T parent m, A.Ref B ∧ B.color = c := by
  classical
  choose v hv using (fun i => A.nonempty i (c i))
  have hW (i : ι) := finite_transfer hT
    (A.all i (A.color i) _ (A.anchor_mem i)).1 (A.all i (c i) _ (hv i)).1 m
  choose W hW hC using hW
  let F : ι → Bool → Finset Node := fun i b =>
    if b=A.color i then A.F i b ∪ W i else A.F i b
  have hsub (i : ι) (b : Bool) : A.F i b ⊆ F i b := by
    intro t ht
    by_cases h : b=A.color i
    · rw [show F i b=A.F i b ∪ W i by simp [F,h]]
      exact Finset.mem_union.mpr (Or.inl ht)
    · simpa [F,h] using ht
  have hF (i : ι) (b : Bool) (t : Node) (ht : t∈F i b) :
      t∈T ∧ Ext (parent i) t ∧ m≤t.len := by
    by_cases he : b=A.color i
    · rw [show F i b=A.F i b ∪ W i by simp [F,he]] at ht
      rcases Finset.mem_union.mp ht with ht | ht
      · exact A.all i b t ht
      · obtain ⟨htT,het,hl⟩ := hW i t ht
        exact ⟨htT,ext_trans (A.all i _ _ (A.anchor_mem i)).2.1 het,hl⟩
    · exact A.all i b t (by simpa [F,he] using ht)
  let B : Frame T parent m :=
    ⟨F,hF,fun i b => (A.nonempty i b).mono (hsub i b),c,v,
      fun i => hsub i _ (hv i),by
        intro i n a hc
        rcases A.coverage i n a hc with ⟨b,t,ht,hb⟩ | hc'
        · exact Or.inl ⟨b,t,hsub i b ht,hb⟩
        · rcases hC i n a hc' with ⟨w,hw,hb⟩ | hcv
          · exact Or.inl ⟨A.color i,w,by simp [F,hw],hb⟩
          · exact Or.inr hcv⟩
  refine ⟨B,?_,rfl⟩
  intro i b
  constructor
  · intro t ht
    change t∈F i b at ht
    by_cases he : b=A.color i
    · rcases Finset.mem_union.mp (show t∈A.F i b ∪ W i by simpa [F,he] using ht) with ht | ht
      · exact ⟨t,ht,ext_refl t⟩
      · exact ⟨A.anchor i,he.symm ▸ A.anchor_mem i,(hW i t ht).2.1⟩
    · exact ⟨t,by simpa [F,he] using ht,ext_refl t⟩
  · intro t ht
    exact ⟨t,hsub i b ht,ext_refl t⟩

def Meets {k : ℕ} (D : (Fin k → Node) → Prop) (A : Frame T parent m) (c : ι → Bool) : Prop :=
  ∀ e : Fin k → ι, Injective e → ∀ z : Fin k → Node,
    (∀ j, z j∈A.F (e j) (c (e j))) → D z

lemma Meets.refine {k : ℕ} {D : (Fin k → Node) → Prop} (hD : DenseOpen T D)
    {A B : Frame T parent m} (h : A.Ref B) {c : ι → Bool} (ha : Meets D A c) :
    Meets D B c := by
  intro e he z hz
  choose w hw hwe using (fun j => (h (e j) (c (e j))).1 (z j) (hz j))
  exact hD.2 _ _ (ha e he w hw) (fun j => ⟨(B.all _ _ _ (hz j)).1,hwe j⟩)

/-- Process one side-selection pattern, keeping each anchor on the
opposite side. Dense-open refinement acts only on the chosen side. -/
lemma meet_one [Fintype ι] (hT : IsSplitting T) {k : ℕ}
    {D : (Fin k → Node) → Prop} (hD : DenseOpen T D) (A : Frame T parent m)
    (c : ι → Bool) : ∃ B : Frame T parent m, A.Ref B ∧ Meets D B c := by
  classical
  obtain ⟨A',hra,hc⟩ := retarget hT A (fun i => !(c i))
  have hne (i : ι) : A'.color i ≠ c i := by
    rw [hc]
    cases h : c i <;> simp [h]
  let J := Σ i : ι, {s // s∈A'.F i (c i)}
  let _ : Fintype J := inferInstance
  let f : J → Node := fun t => t.2.1
  have hf (j : J) : f j∈T := (A'.all j.1 _ _ j.2.2).1
  obtain ⟨g,hg,hgood⟩ := finite_strengthen hD f hf
  let F : ι → Bool → Finset Node := fun i b =>
    if b=c i then (A'.F i (c i)).attach.image (fun s => g ⟨i,s⟩) else A'.F i b
  have hdesc (i : ι) (b : Bool) (t : Node) (ht : t∈F i b) :
      ∃ s∈A'.F i b, Ext s t ∧ t∈T := by
    by_cases he : b=c i
    · subst b
      have hh : t∈(A'.F i (c i)).attach.image (fun s => g ⟨i,s⟩) := by simpa [F] using ht
      obtain ⟨s,_,rfl⟩ := Finset.mem_image.mp hh
      exact ⟨s.1,s.2,(hg ⟨i,s⟩).2,(hg ⟨i,s⟩).1⟩
    · have hh : t∈A'.F i b := by simpa [F,he] using ht
      exact ⟨t,hh,ext_refl _,(A'.all _ _ _ hh).1⟩
  have href (i : ι) (b : Bool) : Refines (A'.F i b) (F i b) := by
    refine ⟨fun t ht => ?_,fun s hs => ?_⟩
    · obtain ⟨s,hs,he,_⟩ := hdesc i b t ht
      exact ⟨s,hs,he⟩
    · by_cases he : b=c i
      · subst b
        let t : {z // z∈A'.F i (c i)} := ⟨s,hs⟩
        exact ⟨g ⟨i,t⟩,by simp [F,t],(hg ⟨i,t⟩).2⟩
      · exact ⟨s,by simp [F,he,hs],ext_refl s⟩
  let B : Frame T parent m :=
    ⟨F,by
      intro i b t ht
      obtain ⟨s,hs,hst,htT⟩ := hdesc i b t ht
      exact ⟨htT,ext_trans (A'.all _ _ _ hs).2.1 hst,(A'.all _ _ _ hs).2.2.trans hst.1⟩,
      fun i b => by
        obtain ⟨s,hs⟩ := A'.nonempty i b
        obtain ⟨t,ht,_⟩ := (href i b).2 s hs
        exact ⟨t,ht⟩,
      A'.color,A'.anchor,fun i => by simpa [F,hne i] using A'.anchor_mem i,
      fun i n a hc' => by
        rcases A'.coverage i n a hc' with ⟨b,s,hs,hbit⟩ | hca
        · obtain ⟨t,ht,hst⟩ := (href i b).2 s hs
          exact Or.inl ⟨b,t,ht,hasBit_up hst hbit⟩
        · exact Or.inr hca⟩
  refine ⟨B,Frame.ref_trans hra href,?_⟩
  intro e he z hz
  have hrep (j : Fin k) : ∃ s : {z // z∈A'.F (e j) (c (e j))}, g ⟨e j,s⟩=z j := by
    have hh : z j ∈ (A'.F (e j) (c (e j))).attach.image (fun s => g ⟨e j,s⟩) := by
      simpa [B,F] using hz j
    obtain ⟨s,_,hs⟩ := Finset.mem_image.mp hh
    exact ⟨s,hs⟩
  choose s hs using hrep
  let e' : Fin k → J := fun j => ⟨e j,s j⟩
  have hinj : Injective e' := fun i j hij => he (congrArg Sigma.fst hij)
  have heq : g ∘ e' = z := funext hs
  rw [← heq]
  exact hgood e' hinj

/-- Process *all* side-selection patterns without losing earlier ones. -/
lemma meet_all [Fintype ι] (hT : IsSplitting T) {k : ℕ}
    {D : (Fin k → Node) → Prop} (hD : DenseOpen T D) (A : Frame T parent m) :
    ∃ B : Frame T parent m, A.Ref B ∧ ∀ c, Meets D B c := by
  classical
  have hrec (E : Finset (ι → Bool)) : ∃ B : Frame T parent m,
      A.Ref B ∧ ∀ c∈E, Meets D B c := by
    induction E using Finset.induction_on with
    | empty => exact ⟨A,A.ref_refl,by simp⟩
    | @insert c E hc hE =>
      obtain ⟨B,hab,hB⟩ := hE
      obtain ⟨C,hbc,hgood⟩ := meet_one hT hD B c
      refine ⟨C,Frame.ref_trans hab hbc,?_⟩
      intro d hd
      rcases Finset.mem_insert.mp hd with rfl | hd
      · exact hgood
      · exact Meets.refine hD hbc (hB d hd)
  obtain ⟨B,hB,hgood⟩ := hrec Finset.univ
  exact ⟨B,hB,fun c => hgood c (Finset.mem_univ _)⟩

structure Front (T : Set Node) where
  nodes : Finset Node
  nonempty : nodes.Nonempty
  valid : ∀ s∈nodes, s∈T

def Front.Parent (F : Front T) : F.nodes → Node := fun s => s.1

lemma choose_frame_exists (hT : IsSplitting T) (F : Front T) (n : ℕ) {k : ℕ}
    {D : (Fin k → Node) → Prop} (hD : DenseOpen T D) :
    ∃ B : Frame T F.Parent n, ∀ c, Meets D B c := by
  let _ : Fintype F.nodes := inferInstance
  let A : Frame T F.Parent n := Classical.choice (seed_frame hT (fun i => F.valid i i.2))
  obtain ⟨B,_,hB⟩ := meet_all hT hD A
  exact ⟨B,hB⟩

def chooseFrame (hT : IsSplitting T) (F : Front T) (n : ℕ) {k : ℕ}
    {D : (Fin k → Node) → Prop} (hD : DenseOpen T D) : Frame T F.Parent n :=
  Classical.choose (choose_frame_exists hT F n hD)

lemma chooseFrame_good (hT : IsSplitting T) (F : Front T) (n : ℕ) {k : ℕ}
    {D : (Fin k → Node) → Prop} (hD : DenseOpen T D) :
    ∀ c, Meets D (chooseFrame hT F n hD) c :=
  Classical.choose_spec (choose_frame_exists hT F n hD)

def nextNodes (F : Front T) {n : ℕ} (B : Frame T F.Parent n) : Finset Node := by
  classical
  exact F.nodes.attach.biUnion (fun i => B.F i false ∪ B.F i true)

lemma nextNodes_iff (F : Front T) {n : ℕ} (B : Frame T F.Parent n) (s : Node) :
    s∈nextNodes F B ↔ ∃ (i : F.nodes) (b : Bool), s∈B.F i b := by
  classical
  simp [nextNodes,Bool.exists_bool]

def nextFront (F : Front T) {n : ℕ} (B : Frame T F.Parent n) : Front T where
  nodes := nextNodes F B
  nonempty := by
    obtain ⟨s,hs⟩ := F.nonempty
    let i : F.nodes := ⟨s,hs⟩
    exact ⟨B.anchor i,(nextNodes_iff F B _).mpr ⟨i,B.color i,B.anchor_mem i⟩⟩
  valid := by
    intro s hs
    obtain ⟨i,b,hs⟩ := (nextNodes_iff F B s).mp hs
    exact (B.all i b s hs).1

lemma next_refines (F : Front T) {n : ℕ} (B : Frame T F.Parent n) :
    Refines F.nodes (nextFront F B).nodes := by
  constructor
  · intro t ht
    obtain ⟨i,b,ht⟩ := (nextNodes_iff F B t).mp ht
    exact ⟨i.1,i.2,(B.all i b t ht).2.1⟩
  · intro s hs
    let i : F.nodes := ⟨s,hs⟩
    exact ⟨B.anchor i,(nextNodes_iff F B _).mpr ⟨i,B.color i,B.anchor_mem i⟩,
      (B.all i _ _ (B.anchor_mem i)).2.1⟩

lemma next_minLen (F : Front T) {n : ℕ} (B : Frame T F.Parent n)
    {t : Node} (ht : t∈(nextFront F B).nodes) : n≤t.len := by
  obtain ⟨i,b,h⟩ := (nextNodes_iff F B t).mp ht
  exact (B.all i b t h).2.2

lemma next_cover (F : Front T) {n : ℕ} (B : Frame T F.Parent n)
    {s : Node} (hs : s∈F.nodes) :
    ∃ v∈(nextFront F B).nodes, Ext s v ∧
      ∀ l a, Can T s l a →
        (∃ w∈(nextFront F B).nodes, Ext s w ∧ HasBit w l a) ∨ Can T v l a := by
  let i : F.nodes := ⟨s,hs⟩
  refine ⟨B.anchor i,(nextNodes_iff F B _).mpr ⟨i,_,B.anchor_mem i⟩,
    (B.all i _ _ (B.anchor_mem i)).2.1,?_⟩
  intro l a hc
  rcases B.coverage i l a hc with ⟨b,w,hw,hb⟩ | hcv
  · exact Or.inl ⟨w,(nextNodes_iff F B _).mpr ⟨i,b,hw⟩,(B.all i b w hw).2.1,hb⟩
  · exact Or.inr hcv

section Fusion

variable (hT : IsSplitting T) (k : ℕ → ℕ) (D : (j : ℕ) → (Fin (k j) → Node) → Prop)
variable (hD : ∀ j, DenseOpen T (D j))

def firstFront (hT : IsSplitting T) : Front T := by
  classical
  let s := Classical.choose hT.1
  have hs := Classical.choose_spec hT.1
  exact ⟨{s},⟨s,Finset.mem_singleton_self s⟩,fun t ht => by
    have he : t=s := Finset.mem_singleton.mp ht
    rwa [he]⟩

/-- The nth dense-open request uses the first entry of the unpairing
of n: every request consequently occurs at arbitrarily late stages. -/
def fronts : ℕ → Front T
  | 0 => firstFront hT
  | n+1 =>
    let F := fronts n
    nextFront F (chooseFrame hT F (n+1) (hD n.unpair.1))

lemma fronts_refines (n : ℕ) :
    Refines (fronts hT k D hD n).nodes (fronts hT k D hD (n+1)).nodes :=
  next_refines _ _

lemma fronts_refines_le {a b : ℕ} (hab : a≤b) :
    Refines (fronts hT k D hD a).nodes (fronts hT k D hD b).nodes := by
  induction b,hab using Nat.le_induction with
  | base => exact refines_refl _
  | succ b hab ih => exact refines_trans ih (fronts_refines hT k D hD b)

lemma fronts_length {n : ℕ} {s : Node} (hs : s∈(fronts hT k D hD n).nodes) : n≤s.len := by
  cases n with
  | zero => exact Nat.zero_le _
  | succ n => exact next_minLen _ _ hs

lemma fronts_cover (n : ℕ) {s : Node} (hs : s∈(fronts hT k D hD n).nodes) :
    ∃ v∈(fronts hT k D hD (n+1)).nodes, Ext s v ∧
      ∀ l a, Can T s l a →
        (∃ w∈(fronts hT k D hD (n+1)).nodes, Ext s w ∧ HasBit w l a) ∨ Can T v l a :=
  next_cover _ _ hs

def fusionTree : Set Node := {s | ∃ n t, t∈(fronts hT k D hD n).nodes ∧ Ext s t}

lemma front_in_fusion {n : ℕ} {s : Node} (hs : s∈(fronts hT k D hD n).nodes) :
    s∈fusionTree hT k D hD :=
  ⟨n,s,hs,ext_refl s⟩

lemma fusion_subset : fusionTree hT k D hD ⊆ T := by
  rintro s ⟨n,t,ht,hst⟩
  exact hT.2.1 ((fronts hT k D hD n).valid t ht) hst

lemma fusion_preserves_can {n : ℕ} {s : Node} (hs : s∈(fronts hT k D hD n).nodes)
    {l : ℕ} {a : Bit} (hc : Can T s l a) :
    Can (fusionTree hT k D hD) s l a := by
  by_contra hn
  have hprop (r : ℕ) : ∃ v∈(fronts hT k D hD (n+r)).nodes, Ext s v ∧ Can T v l a := by
    induction r with
    | zero =>
      simpa only [Nat.add_zero] using ⟨s,hs,ext_refl s,hc⟩
    | succ r ih =>
      obtain ⟨v,hv,hsv,hcv⟩ := ih
      obtain ⟨w,hw,hvw,hcov⟩ := fronts_cover hT k D hD (n+r) hv
      rcases hcov l a hcv with ⟨z,hz,hvz,hbit⟩ | hcw
      · exact (hn ⟨z,front_in_fusion hT k D hD hz,ext_trans hsv hvz,hbit⟩).elim
      · exact ⟨w,hw,ext_trans hsv hvw,hcw⟩
  obtain ⟨v,hv,hsv,t,ht,hvt,hbit⟩ := hprop (l+1)
  have hl : l<v.len := by
    have hlen := fronts_length hT k D hD hv
    omega
  exact hn ⟨v,front_in_fusion hT k D hD hv,hsv,hasBit_down hvt hl hbit⟩

theorem fusion_splitting : IsSplitting (fusionTree hT k D hD) := by
  constructor
  · obtain ⟨s,hs⟩ := (fronts hT k D hD 0).nonempty
    exact ⟨s,front_in_fusion hT k D hD hs⟩
  · constructor
    · rintro s t ⟨n,u,hu,htu⟩ hst
      exact ⟨n,u,hu,ext_trans hst htu⟩
    · rintro s ⟨n,t,ht,hst⟩
      obtain ⟨N,hN⟩ := hT.2.2 t ((fronts hT k D hD n).valid t ht)
      refine ⟨N,?_⟩
      intro l hl a
      obtain ⟨v,hv,htv,hbit⟩ := fusion_preserves_can hT k D hD ht (hN l hl a)
      exact ⟨v,hv,ext_trans hst htv,hbit⟩

/-- Every branch extends a leaf from every finite stage. -/
lemma branch_meets_front {x : Config} (hx : x∈body (fusionTree hT k D hD)) (n : ℕ) :
    ∃ s∈(fronts hT k D hD n).nodes, ExtConfig s x := by
  classical
  let F := fronts hT k D hD n
  let L := F.nodes.sup Node.len + 1
  obtain ⟨j,t,ht,hxt⟩ := hx L
  have hj : n≤j := by
    by_contra! hh
    obtain ⟨r,hr,htr⟩ := (fronts_refines_le hT k D hD (show j≤n from hh.le)).2 t ht
    have hlen := Finset.le_sup (f := Node.len) hr
    have hlt := hxt.1
    change L≤t.len at hlt
    change r.len≤F.nodes.sup Node.len at hlen
    have htrlen := htr.1
    dsimp [L] at hlt
    omega
  obtain ⟨s,hs,hst⟩ := (fronts_refines_le hT k D hD hj).1 t ht
  have hsL : s.len≤L := by
    have hlen := Finset.le_sup (f := Node.len) hs
    change s.len≤F.nodes.sup Node.len at hlen
    omega
  refine ⟨s,hs,?_⟩
  intro i
  exact (hst.2 i i.isLt (i.isLt.trans_le hst.1)).trans
    (hxt.2 i (i.isLt.trans_le hsL) (i.isLt.trans_le hst.1)).symm

/-- Distinct finitely many branches are distinguished by a common
finite initial-segment length. -/
lemma separating_prefixes {r : ℕ} (x : Fin r → Config) (hx : Injective x) :
    ∃ N : ℕ, ∀ i j, i≠j → ∃ l<N, x i l ≠ x j l := by
  classical
  have he (p : Fin r × Fin r) : ∃ l : ℕ, p.1 ≠ p.2 → x p.1 l ≠ x p.2 l := by
    by_cases h : p.1=p.2
    · exact ⟨0,fun h' => (h' h).elim⟩
    · have hne : x p.1 ≠ x p.2 := fun h' => h (hx h')
      by_contra! hn
      exact hne (funext (fun l => (hn l).2))
  choose l hl using he
  refine ⟨Finset.univ.sup l + 1,fun i j hij => ⟨l (i,j),?_ ,hl (i,j) hij⟩⟩
  exact Nat.lt_succ_of_le (Finset.le_sup (f := l) (Finset.mem_univ _))

include hT hD in
/-- Schilhan's simultaneous mutual-genericity conclusion in the concrete
dense-open form needed here. The entire fusion is proved above. -/
theorem simultaneous_avoidance :
    ∃ S : Set Node, IsSplitting S ∧ S⊆T ∧
      ∀ j (x : Fin (k j) → Config), Injective x → (∀ i, x i∈body S) →
        ∃ z : Fin (k j) → Node, D j z ∧ (∀ i, ExtConfig (z i) (x i)) := by
  classical
  refine ⟨fusionTree hT k D hD,fusion_splitting hT k D hD,fusion_subset hT k D hD,?_⟩
  intro j x hx hxs
  obtain ⟨N,hN⟩ := separating_prefixes x hx
  let n := Nat.pair j N
  have hn : N≤n := Nat.right_le_pair j N
  have heq : n.unpair.1=j := by simp [n,Nat.unpair_pair]
  let F := fronts hT k D hD n
  let B := chooseFrame hT F (n+1) (hD n.unpair.1)
  -- First work with the scheduled arity to avoid dependent casts.
  have aux : ∀ (y : Fin (k n.unpair.1) → Config), Injective y →
      (∀ i, y i∈body (fusionTree hT k D hD)) →
      (∀ i j, i≠j → ∃ l<N, y i l ≠ y j l) →
      ∃ z : Fin (k n.unpair.1) → Node, D n.unpair.1 z ∧
        (∀ i, ExtConfig (z i) (y i)) := by
    intro y hy hys hsep
    choose z hz hzy using (fun i => branch_meets_front hT k D hD (hys i) (n+1))
    have hm (i : Fin (k n.unpair.1)) : ∃ (e : F.nodes) (b : Bool), z i∈B.F e b :=
      (nextNodes_iff F B _).mp (hz i)
    choose e c hc using hm
    have he : Injective e := by
      intro i j hij
      by_contra! hne
      obtain ⟨l,hl,hbit⟩ := hsep i j hne
      have hlen : l<(e i).1.len := hl.trans_le (hn.trans (fronts_length hT k D hD (e i).2))
      have hi := ext_config_trans (B.all _ _ _ (hc i)).2.1 (hzy i)
      have hj := ext_config_trans (B.all _ _ _ (hc j)).2.1 (hzy j)
      have hj' : ExtConfig (e i).1 (y j) := hij.symm ▸ hj
      exact hbit ((hi ⟨l,hlen⟩).symm.trans (hj' ⟨l,hlen⟩))
    let pattern : F.nodes → Bool := Function.extend e c (fun _ => false)
    have hp (i : Fin (k n.unpair.1)) : pattern (e i)=c i := he.extend_apply _ _ _
    have hgood := chooseFrame_good hT F (n+1) (hD n.unpair.1) pattern
    refine ⟨z,hgood e he z (fun i => ?_),hzy⟩
    simpa only [hp] using hc i
  rw [heq] at aux
  exact aux x hx hxs hN

#print axioms simultaneous_avoidance

end Fusion

section CantorCategory

def cone (s : Node) : Set Config := {x | ExtConfig s x}

def completeNode (s : Node) : Config := fun n =>
  if h : n<s.len then s.val ⟨n,h⟩ else 0

lemma cone_nonempty (s : Node) : (cone s).Nonempty :=
  ⟨completeNode s,fun i => by simp [completeNode,i.isLt]⟩

lemma cone_clopen (s : Node) : IsClopen (cone s) := by
  have heq : cone s = ⋂ i : Fin s.len, (fun x : Config => x i) ⁻¹' {s.val i} := by
    ext x
    simp [cone,ExtConfig,eq_comm]
  rw [heq]
  exact ⟨isClosed_iInter (fun i => isClosed_singleton.preimage (continuous_apply i.val)),
    isOpen_iInter_of_finite (fun i => (isOpen_discrete _).preimage (continuous_apply i.val))⟩

lemma eq_takeNode {x : Config} {s : Node} (hs : ExtConfig s x) : s=takeNode x s.len := by
  cases s with
  | mk n f =>
    have h : f=fun i : Fin n => x i := funext hs
    cases h
    rfl

lemma body_closed (T : Set Node) : IsClosed (body T) := by
  classical
  have heq : body T = ⋂ n : ℕ, ⋃ f : Fin n → Bit,
      if (⟨n,f⟩ : Node)∈T then cone ⟨n,f⟩ else ∅ := by
    ext x
    simp only [body,mem_ofPred_eq,mem_iInter,mem_iUnion]
    constructor
    · intro h n
      refine ⟨fun i => x i,?_⟩
      have hn := h n
      change (⟨n,fun i => x i⟩ : Node)∈T at hn
      simp [hn,cone,ExtConfig]
    · intro h n
      obtain ⟨f,hf⟩ := h n
      by_cases ht : (⟨n,f⟩ : Node)∈T
      · have hc : ExtConfig ⟨n,f⟩ x := by simpa [ht,cone] using hf
        exact eq_takeNode hc ▸ ht
      · simp [ht] at hf
  rw [heq]
  apply isClosed_iInter
  intro n
  apply isClosed_iUnion_of_finite
  intro f
  split_ifs
  · exact (cone_clopen _).1
  · exact isClosed_empty

lemma cone_basis {U : Set Config} (hU : IsOpen U) {x : Config} (hx : x∈U) :
    ∃ n, cone (takeNode x n) ⊆ U := by
  obtain ⟨F,V,hV,hsub⟩ := isOpen_pi_iff.mp hU x hx
  refine ⟨F.sup id + 1,fun y hy => ?_⟩
  apply hsub
  intro i hi
  have hlt := Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)
  have heq : x i = y i := hy ⟨i,hlt⟩
  exact heq ▸ (hV i hi).2

lemma branch_exists {T : Set Node} (hT : IsSplitting T) {s : Node} (hs : s∈T) :
    ∃ x∈body T, ExtConfig s x := by
  classical
  let C : ℕ → Set Config := fun n => cone s ∩ (⋂ i : Fin (n+1),
    ⋃ f : Fin i.val → Bit, if (⟨i.val,f⟩ : Node)∈T then cone ⟨i.val,f⟩ else ∅)
  have hC (n : ℕ) : C n = {x | ExtConfig s x ∧ ∀ i≤n, takeNode x i∈T} := by
    ext x
    simp only [C,mem_inter_iff,mem_iInter,mem_iUnion,mem_ofPred_eq]
    constructor
    · rintro ⟨hx,h⟩
      refine ⟨hx,fun i hi => ?_⟩
      obtain ⟨f,hf⟩ := h ⟨i,Nat.lt_succ_of_le hi⟩
      by_cases ht : (⟨i,f⟩ : Node)∈T
      · have hc : ExtConfig ⟨i,f⟩ x := by simpa [ht,cone] using hf
        exact eq_takeNode hc ▸ ht
      · simp [ht] at hf
    · rintro ⟨hx,h⟩
      refine ⟨hx,fun i => ⟨fun j => x j,?_⟩⟩
      have hn := h i.val (Nat.le_of_lt_succ i.isLt)
      change (⟨i.val,fun j => x j⟩ : Node)∈T at hn
      simp [hn,cone,ExtConfig]
  have hcclosed (n : ℕ) : IsClosed (C n) := by
    apply (cone_clopen s).1.inter
    apply isClosed_iInter
    intro i
    apply isClosed_iUnion_of_finite
    intro f
    split_ifs
    · exact (cone_clopen _).1
    · exact isClosed_empty
  have hnon (n : ℕ) : (C n).Nonempty := by
    obtain ⟨t,ht,hst,hl⟩ := long_extension hT hs n
    have hh : ExtConfig t (completeNode t) := fun i => by simp [completeNode,i.isLt]
    rw [hC]
    exact ⟨completeNode t,ext_config_trans hst hh,fun i hi =>
      hT.2.1 ht (takeNode_ext (hi.trans hl) hh)⟩
  have hd (n : ℕ) : C (n+1)⊆C n := by
    rw [hC,hC]
    exact fun _ hx => ⟨hx.1,fun i hi => hx.2 i (hi.trans (Nat.le_succ n))⟩
  obtain ⟨x,hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    C hd hnon (hcclosed 0).isCompact hcclosed
  have hx' (n : ℕ) : ExtConfig s x ∧ ∀ i≤n, takeNode x i∈T := by
    have hh := mem_iInter.mp hx n
    rwa [hC] at hh
  exact ⟨x,fun n => (hx' n).2 n le_rfl,(hx' 0).1⟩

lemma bit_double (a : Bit) : a+a=0 := by
  have h := ZMod.val_lt a
  have h' : a.val=0 ∨ a.val=1 := by omega
  rcases h' with h | h
  · have he := ZMod.val_injective 2 (h.trans ZMod.val_zero.symm)
    rw [he]; decide
  · have he := ZMod.val_injective 2 (h.trans (ZMod.val_one 2).symm)
    rw [he]; decide

lemma config_double (x : Config) : x+x=0 := by
  funext n
  exact bit_double (x n)

/-- Meagerness is precisely containment in a countable union of
closed nowhere dense sets (replace each nowhere dense set by its closure). -/
def Meager (F : Set Config) : Prop :=
  ∃ K : ℕ → Set Config, (∀ i, IsClosed (K i) ∧ IsNowhereDense (K i)) ∧ F⊆⋃ i, K i

def GoodShift (F : Set Config) (T : Set Node) {r : ℕ} (u : Fin r → T) : Set Config :=
  {c | ∃ x : Fin r → Config, (∀ i, x i∈body T ∧ ExtConfig (u i).1 (x i)) ∧
    c + ∑ i, x i ∉ F}

lemma goodShift_open {F : Set Config} (hF : IsClosed F) (T : Set Node) {r : ℕ}
    (u : Fin r → T) : IsOpen (GoodShift F T u) := by
  have heq : GoodShift F T u = ⋃ x : Fin r → Config,
      ⋃ (_ : ∀ i, x i∈body T ∧ ExtConfig (u i).1 (x i)),
        (fun c : Config => c + ∑ i, x i) ⁻¹' Fᶜ := by
    ext c
    simp [GoodShift]
  rw [heq]
  exact isOpen_iUnion fun x => isOpen_iUnion fun _ =>
    hF.isOpen_compl.preimage (continuous_id.add continuous_const)

lemma goodShift_dense {F : Set Config} (hF : IsClosed F) (hnd : IsNowhereDense F)
    {T : Set Node} (hT : IsSplitting T) {r : ℕ} (u : Fin r → T) :
    Dense (GoodShift F T u) := by
  choose x hx hxu using (fun i => branch_exists hT (u i).2)
  have hd := (isClosed_isNowhereDense_iff_compl.mp ⟨hF,hnd⟩).2
  let f : Config → Config := fun c => c + ∑ i, x i
  have hf : Dense (f ⁻¹' Fᶜ) := by
    apply Dense.preimage hd
    exact (Homeomorph.addRight (∑ i, x i)).isOpenMap
  exact hf.mono (fun c hc => ⟨x,fun i => ⟨hx i,hxu i⟩,hc⟩)

/-- The common good shifts form a dense Gδ. This proves the needed
section conclusion directly by the Baire theorem. -/
def AllGood (K : ℕ → Set Config) (T : Set Node) : Set Config :=
  ⋂ i : ℕ, ⋂ r : ℕ, ⋂ u : (Fin r → T), GoodShift (K i) T u

lemma allGood_dense {K : ℕ → Set Config} (hK : ∀ i, IsClosed (K i) ∧ IsNowhereDense (K i))
    {T : Set Node} (hT : IsSplitting T) : Dense (AllGood K T) := by
  let E := Σ (i : ℕ) (r : ℕ), Fin r → T
  have heq : AllGood K T =
      ⋂ e : E, GoodShift (K e.1) T e.2.2 := by
    ext x
    simp only [AllGood,mem_iInter]
    constructor
    · intro h e
      exact h e.1 e.2.1 e.2.2
    · intro h i r u
      exact h ⟨i,r,u⟩
  rw [heq]
  exact dense_iInter_of_isOpen (fun e => goodShift_open (hK e.1).1 T e.2.2)
    (fun e => goodShift_dense (hK e.1).1 (hK e.1).2 hT e.2.2)

def Avoid (F : Set Config) (T : Set Node) (c : Config) {r : ℕ} (u : Fin r → Node) : Prop :=
  ∀ x : Fin r → Config, (∀ i, x i∈body T ∧ ExtConfig (u i) (x i)) →
    c + ∑ i, x i ∉ F

lemma avoid_denseOpen {K : ℕ → Set Config} (hK : ∀ i, IsClosed (K i))
    {T : Set Node} {c : Config} (hc : c∈AllGood K T) (i r : ℕ) :
    DenseOpen T (Avoid (K i) T c (r := r)) := by
  classical
  constructor
  · intro u hu
    let u' : Fin r → T := fun j => ⟨u j,hu j⟩
    have hgood : c∈GoodShift (K i) T u' :=
      mem_iInter.mp (mem_iInter.mp (mem_iInter.mp hc i) r) u'
    obtain ⟨x,hx,hxavoid⟩ := hgood
    let U : Set (Fin r → Config) := (fun y => c + ∑ j, y j) ⁻¹' (K i)ᶜ
    have hU : IsOpen U := (hK i).isOpen_compl.preimage
      (continuous_const.add (continuous_finsetSum _ (fun j _ => continuous_apply j)))
    obtain ⟨A,V,hV,hsub⟩ := isOpen_pi_iff.mp hU x hxavoid
    have hn (j : Fin r) : ∃ n≥(u j).len, cone (takeNode (x j) n) ⊆
        (if j∈A then V j else univ) := by
      by_cases hj : j∈A
      · obtain ⟨n,hn⟩ := cone_basis (hV j hj).1 (hV j hj).2
        refine ⟨max n (u j).len,le_max_right _ _,?_⟩
        rw [ite_eq_left hj]
        intro y hy
        apply hn
        intro l
        exact hy ⟨l,l.isLt.trans_le (le_max_left _ _)⟩
      · exact ⟨(u j).len,le_rfl,by simp [hj]⟩
    choose n hnu hn using hn
    let z : Fin r → Node := fun j => takeNode (x j) (n j)
    refine ⟨z,fun j => ⟨(hx j).1 _,ext_takeNode (hnu j) (hx j).2⟩,?_⟩
    intro y hy
    apply hsub
    intro j hj
    have hh := hn j (hy j).2
    have hj' : j∈A := hj
    rw [ite_eq_left hj'] at hh
    exact hh
  · intro u v hu hv x hx
    exact hu x (fun j => ⟨(hx j).1,ext_config_trans (hv j).2 (hx j).2⟩)

def repeatedSum (F B : Set Config) : ℕ → Set Config
  | 0 => F
  | n+1 => repeatedSum F B n + B

lemma repeatedSum_mono {F G B : Set Config} (h : F⊆G) (n : ℕ) :
    repeatedSum F B n ⊆ repeatedSum G B n := by
  induction n with
  | zero => exact h
  | succ n ih => exact Set.add_subset_add ih Subset.rfl

lemma repeatedSum_compact {F B : Set Config} (hF : IsCompact F) (hB : IsCompact B) (n : ℕ) :
    IsCompact (repeatedSum F B n) := by
  induction n with
  | zero => exact hF
  | succ n ih => exact ih.add hB

/-- Equal terms cancel in the exponent-two Cantor group. -/
lemma repeatedSum_cancel {F B : Set Config} {n : ℕ} {y : Config}
    (hy : y∈repeatedSum F B n) :
    ∃ f∈F, ∃ V : Finset Config, (∀ x∈V, x∈B) ∧ y=f+∑ x∈V, x := by
  classical
  induction n generalizing y with
  | zero =>
    exact ⟨y,hy,∅,by simp,by simp⟩
  | succ n ih =>
    obtain ⟨z,hz,x,hx,rfl⟩ := hy
    obtain ⟨f,hf,V,hV,rfl⟩ := ih hz
    by_cases hmem : x∈V
    · refine ⟨f,hf,V.erase x,fun a ha => hV a (Finset.mem_of_mem_erase ha),?_⟩
      have hs : (∑ a∈V.erase x,a)+x = ∑ a∈V,a := V.sum_erase_add (fun a => a) hmem
      change f + (∑ a∈V,a) + x = f + ∑ a∈V.erase x,a
      rw [← hs]
      calc
        _ = f + (∑ a∈V.erase x,a) + (x+x) := by ac_rfl
        _ = _ := by rw [config_double,add_zero]
    · refine ⟨f,hf,insert x V,?_ ,?_⟩
      · intro a ha
        rcases Finset.mem_insert.mp ha with rfl | ha
        · exact hx
        · exact hV a ha
      · rw [Finset.sum_insert hmem]
        ac_rfl

/-- The source Problem 1, with every finite repeated sum preserved
by a *single* splitting subtree. -/
theorem problem1_meager_sums (F : Set Config) (hF : Meager F)
    (T : Set Node) (hT : IsSplitting T) :
    ∃ S : Set Node, IsSplitting S ∧ S⊆T ∧ ∀ n, Meager (repeatedSum F (body S) n) := by
  classical
  obtain ⟨K,hK,hFK⟩ := hF
  have hg := allGood_dense hK hT
  have hshift (w : Node) : ∃ c∈cone w, c∈AllGood K T :=
    hg.inter_open_nonempty _ (cone_clopen w).2 (cone_nonempty w)
  choose c hc hcg using hshift
  have hd : Dense (range c) := by
    rw [dense_iff_inter_open]
    intro U hU hne
    obtain ⟨x,hx⟩ := hne
    obtain ⟨n,hn⟩ := cone_basis hU hx
    exact ⟨c (takeNode x n),hn (hc _),mem_range_self _⟩
  have : Nonempty Node := ⟨⟨0,fun i => Fin.elim0 i⟩⟩
  obtain ⟨idx,hidx⟩ := exists_surjective_nat (ℕ × Node × ℕ)
  let arity := fun j => (idx j).2.2
  let D : (j : ℕ) → (Fin (arity j) → Node) → Prop :=
    fun j => Avoid (K (idx j).1) T (c (idx j).2.1)
  have hD (j : ℕ) : DenseOpen T (D j) :=
    avoid_denseOpen (fun i => (hK i).1) (hcg (idx j).2.1) (idx j).1 (arity j)
  obtain ⟨S,hS,hST,havoid⟩ := simultaneous_avoidance hT arity D hD
  have hfinite (i : ℕ) (w : Node) (V : Finset Config) (hV : ∀ x∈V, x∈body S) :
      c w + ∑ x∈V, x ∉ K i := by
    let e := (Fintype.equivFin V).symm
    let x : Fin (Fintype.card V) → Config := fun j => (e j).1
    have hinj : Injective x := fun a b hab => e.injective (Subtype.ext hab)
    have hxs (j : Fin (Fintype.card V)) : x j∈body S := hV _ (e j).2
    obtain ⟨j,hj⟩ := hidx (i,w,Fintype.card V)
    have H := havoid j
    dsimp [arity,D] at H
    rw [hj] at H
    obtain ⟨z,hz,hzx⟩ := H x hinj hxs
    have hout := hz x (fun l => ⟨fun n => hST (hxs l n),hzx l⟩)
    have heq : ∑ l, x l = ∑ a∈V, a := by
      calc
        ∑ l, x l = ∑ a : V, a.1 := e.sum_comp Subtype.val
        _ = ∑ a∈V, a := Finset.sum_coe_sort V id
    rwa [heq] at hout
  have hclosed (i n : ℕ) : IsClosed (repeatedSum (K i) (body S) n) :=
    (repeatedSum_compact (hK i).1.isCompact (body_closed S).isCompact n).isClosed
  have hmiss (i n : ℕ) : repeatedSum (K i) (body S) n ⊆ (range c)ᶜ := by
    intro y hy hy'
    obtain ⟨w,rfl⟩ := hy'
    obtain ⟨f,hf,V,hV,heq⟩ := repeatedSum_cancel hy
    have he : c w + (∑ a∈V, a) = f := by
      rw [heq,add_assoc,config_double,add_zero]
    exact hfinite i w V hV (he.symm ▸ hf)
  have hnd (i n : ℕ) : IsNowhereDense (repeatedSum (K i) (body S) n) := by
    exact ((isClosed_isNowhereDense_iff_compl).mpr
      ⟨(hclosed i n).isOpen_compl,hd.mono (fun _ hx hy => hmiss i n hy hx)⟩).2
  refine ⟨S,hS,hST,fun n => ⟨fun i => repeatedSum (K i) (body S) n,
    fun i => ⟨hclosed i n,hnd i n⟩,?_⟩⟩
  have hcover (n : ℕ) : repeatedSum F (body S) n ⊆ ⋃ i, repeatedSum (K i) (body S) n := by
    induction n with
    | zero => exact hFK
    | succ n ih =>
      rintro y ⟨z,hz,x,hx,rfl⟩
      obtain ⟨i,hi⟩ := mem_iUnion.mp (ih hz)
      exact mem_iUnion.mpr ⟨i,⟨z,hi,x,hx,rfl⟩⟩
  exact hcover n

#print axioms problem1_meager_sums

end CantorCategory

end
end SplittingMeagerSums
