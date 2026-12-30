import HigherArity
import Mathlib.Logic.Equiv.Set
import Mathlib.Data.Fintype.EquivFin

/-! Models at the ranks relevant to the source's rainbow question.
Finite atom supports are interchangeable with finite block supports.
Every supported coloring, even with non-pure color objects acted on by
permutations, gives a supported equivalence relation. Conversely the
fiber-valued coloring of each supported equivalence relation is
supported and all its individual colors are supported. These are the
actual bounded-rank support tests in the ordinary FM construction,
not a construction of the entire ambient ZFA universe. -/
namespace RainbowBlocks
open scoped Classical
variable {k m n : ℕ}

def fixesAtoms (F : Finset (Atom k)) (g : BlockPerm k) : Prop :=
  ∀ x∈F,g.val x=x
def atomsOfBlocks (E : Finset ℕ) : Finset (Atom k) := E.biUnion block
lemma fixes_atomsOfBlocks (E : Finset ℕ) (g : BlockPerm k) :
    fixesAtoms (atomsOfBlocks E) g ↔ fixes E g := by
  constructor
  · intro h x hx
    exact h x (Finset.mem_biUnion.mpr ⟨x.1,hx,(mem_block x x.1).mpr rfl⟩)
  · intro h x hx
    obtain ⟨i,hi,hxi⟩ := Finset.mem_biUnion.mp hx
    exact h x (((mem_block x i).mp hxi).symm ▸ hi)
lemma fixes_blocksOfAtoms (F : Finset (Atom k)) (g : BlockPerm k) :
    fixes (F.image Prod.fst) g → fixesAtoms F g := by
  intro h x hx
  exact h x (Finset.mem_image.mpr ⟨x,hx,rfl⟩)

def AtomSupportedSubset (Y : Set (Atom k)) : Prop :=
  ∃ F : Finset (Atom k),∀ g : BlockPerm k,fixesAtoms F g → ∀ x,g.val x∈Y ↔ x∈Y
def AtomSupportedRel (R : Setoid (MSet k m)) : Prop :=
  ∃ F : Finset (Atom k),∀ g : BlockPerm k,fixesAtoms F g → ∀ S T,
    R.r (move g S) (move g T) ↔ R.r S T

theorem atom_subset_support_iff (Y : Set (Atom k)) :
    AtomSupportedSubset Y ↔ SupportedSubset Y := by
  constructor
  · rintro ⟨F,h⟩
    exact ⟨F.image Prod.fst,fun g hg x => h g (fixes_blocksOfAtoms F g hg) x⟩
  · rintro ⟨E,h⟩
    exact ⟨atomsOfBlocks E,fun g hg x => h g ((fixes_atomsOfBlocks E g).mp hg) x⟩

theorem atom_rel_support_iff (R : Setoid (MSet k m)) :
    AtomSupportedRel R ↔ ∃ E,SupportedRel R E := by
  constructor
  · rintro ⟨F,h⟩
    exact ⟨F.image Prod.fst,fun g hg S T => h g (fixes_blocksOfAtoms F g hg) S T⟩
  · rintro ⟨E,h⟩
    exact ⟨atomsOfBlocks E,fun g hg S T => h g ((fixes_atomsOfBlocks E g).mp hg) S T⟩

def inverse (g : BlockPerm k) : BlockPerm k :=
  ⟨g.val.symm,fun x => by simpa only [Equiv.apply_symm_apply] using (g.property (g.val.symm x)).symm⟩

noncomputable def moveEquiv (g : BlockPerm k) : Equiv.Perm (MSet k m) where
  toFun := move g
  invFun := move (inverse g)
  left_inv S := by
    apply Subtype.ext
    ext x
    have h := mem_moveFinset (inverse g) (move g S).val (g.val x)
    change g.val.symm (g.val x)∈(move (inverse g) (move g S)).val ↔ g.val x∈(move g S).val at h
    rw [Equiv.symm_apply_apply] at h
    exact h.trans (mem_moveFinset g S.val x)
  right_inv S := by
    apply Subtype.ext
    ext x
    have h := mem_moveFinset g (move (inverse g) S).val (g.val.symm x)
    change g.val (g.val.symm x)∈(move g (move (inverse g) S)).val ↔ (inverse g).val x∈(move (inverse g) S).val at h
    rw [Equiv.apply_symm_apply] at h
    exact h.trans (mem_moveFinset (inverse g) S.val x)

def classColor (R : Setoid (MSet k m)) (S : MSet k m) : Set (MSet k m) := {T | R.r S T}
lemma classColor_eq_iff (R : Setoid (MSet k m)) (S T : MSet k m) :
    classColor R S=classColor R T ↔ R.r S T := by
  constructor
  · intro h
    have hs : T∈classColor R T := R.refl _
    rw [←h] at hs
    exact hs
  · intro h
    ext X
    exact ⟨fun e => R.trans (R.symm h) e,fun e => R.trans h e⟩

theorem classColor_equivariant (R : Setoid (MSet k m)) {E : Finset ℕ} (hR : SupportedRel R E)
    (g : BlockPerm k) (hg : fixes E g) (S : MSet k m) :
    Equiv.setCongr (moveEquiv g) (classColor R S)=classColor R (move g S) := by
  ext T
  change T∈(move g) '' classColor R S ↔ R.r (move g S) T
  constructor
  · rintro ⟨U,hU,rfl⟩
    exact (hR g hg S U).mpr hU
  · intro h
    obtain ⟨U,rfl⟩ := (moveEquiv g).surjective T
    exact ⟨U,(hR g hg S U).mp h,rfl⟩

lemma finite_mset_supported (S : MSet k m) (g : BlockPerm k)
    (hg : fixesAtoms S.val g) : move g S=S :=
  Subtype.ext (moveFinset_eq_self g S.val (fun x hx => by rw [hg x hx]; exact hx))

/-- A color itself is an actual supported set of finite atom sets. Its
support is the original support plus the finite tuple used to name it. -/
theorem classColor_individual_support (R : Setoid (MSet k m)) {E : Finset ℕ} (hR : SupportedRel R E)
    (S : MSet k m) :
    ∀ g : BlockPerm k,fixesAtoms (atomsOfBlocks E ∪ S.val) g →
      Equiv.setCongr (moveEquiv g) (classColor R S)=classColor R S := by
  intro g hg
  have he : fixes E g := (fixes_atomsOfBlocks E g).mp (fun x hx => hg x (Finset.mem_union_left _ hx))
  have hs : move g S=S := finite_mset_supported S g (fun x hx => hg x (Finset.mem_union_right _ hx))
  rw [classColor_equivariant R hR g he,hs]

/-- A finite subset of atoms has an enumeration fixed pointwise by a
finite atom support. Thus its external finiteness witnesses internal
finiteness, and no Dedekind-finiteness substitution is used. -/
theorem finite_subset_supported_enumeration (Y : Set (Atom k)) (hY : Y.Finite) :
    ∃ (d : ℕ) (e : Fin d ≃ ↥Y) (F : Finset (Atom k)),
      ∀ g : BlockPerm k,fixesAtoms F g → ∀ j,g.val (e j).val=(e j).val := by
  let : Finite ↥Y := hY.to_subtype
  let := Fintype.ofFinite ↥Y
  refine ⟨Fintype.card ↥Y,(Fintype.equivFin ↥Y).symm,hY.toFinset,?_⟩
  intro g hg j
  exact hg _ (hY.mem_toFinset.mpr ((Fintype.equivFin ↥Y).symm j).property)

universe u
def colorKernel {C : Type u} (c : MSet k m→C) : Setoid (MSet k m) :=
  Setoid.ker c
def ColorBounded {C : Type u} (c : MSet k m→C) (n : ℕ) : Prop :=
  ∀ S,Finite {T : MSet k m // c S=c T} ∧ Nat.card {T : MSet k m // c S=c T}≤n
def ColorRainbow {C : Type u} (c : MSet k m→C) (Y : Set (Atom k)) : Prop :=
  ∀ S T,(↑S.val : Set (Atom k))⊆Y → (↑T.val : Set (Atom k))⊆Y → c S=c T → S=T
def ColorSupported {C : Type u} (c : MSet k m→C) (perm : BlockPerm k→Equiv.Perm C) : Prop :=
  ∃ F : Finset (Atom k),∀ g : BlockPerm k,fixesAtoms F g → ∀ S,c (move g S)=perm g (c S)

/-- This direction covers arbitrary color values, rather than only
colorings to pure or ordinal objects. -/
theorem arbitrary_color_kernel_supported {C : Type u} (c : MSet k m→C) (perm : BlockPerm k→Equiv.Perm C)
    (h : ColorSupported c perm) : AtomSupportedRel (colorKernel c) := by
  obtain ⟨F,hF⟩ := h
  refine ⟨F,?_⟩
  intro g hg S T
  change c (move g S)=c (move g T) ↔ c S=c T
  rw [hF g hg S,hF g hg T,(perm g).injective.eq_iff]

theorem arbitrary_supported_coloring_rrt (h : RRT k m n) {C : Type u}
    (c : MSet k m→C) (perm : BlockPerm k→Equiv.Perm C) (hs : ColorSupported c perm) (hb : ColorBounded c n) :
    ∃ Y : Set (Atom k),AtomSupportedSubset Y ∧ Y.Infinite ∧ ColorRainbow c Y := by
  obtain ⟨Y,hYS,hY,hR⟩ := h (colorKernel c) ((atom_rel_support_iff _).mp (arbitrary_color_kernel_supported c perm hs)) hb
  exact ⟨Y,(atom_subset_support_iff Y).mpr hYS,hY,hR⟩

theorem fiber_coloring_supported (R : Setoid (MSet k m)) {E : Finset ℕ} (hR : SupportedRel R E) :
    ColorSupported (classColor R) (fun g => Equiv.setCongr (moveEquiv g)) := by
  refine ⟨atomsOfBlocks E,?_⟩
  intro g hg S
  exact (classColor_equivariant R hR g ((fixes_atomsOfBlocks E g).mp hg) S).symm

theorem fiber_coloring_bounded (R : Setoid (MSet k m)) (hB : Bounded R n) : ColorBounded (classColor R) n := by
  intro S
  let e : {T : MSet k m // R.r S T} ≃ {T : MSet k m // classColor R S=classColor R T} :=
    Equiv.subtypeEquivRight (fun T => (classColor_eq_iff R S T).symm)
  have hf := (hB S).1
  exact ⟨Finite.of_equiv _ e,(Nat.card_congr e).symm ▸ (hB S).2⟩

theorem fiber_coloring_rainbow_iff (R : Setoid (MSet k m)) (Y : Set (Atom k)) :
    ColorRainbow (classColor R) Y ↔ RainbowOn R Y := by
  constructor <;> intro h S T hS hT he
  · exact h S T hS hT ((classColor_eq_iff R S T).mpr he)
  · exact h S T hS hT ((classColor_eq_iff R S T).mp he)

/-- Exact equivalence of the fiber-equivalence formulation and arbitrary
supported coloring formulation. Quantifying over Type suffices for the
converse since fiber colors are sets of finite subsets; the forward
direction above works in every color universe. -/
theorem rrt_iff_supported_coloring :
    RRT k m n ↔
      ∀ (C : Type) (c : MSet k m→C) (perm : BlockPerm k→Equiv.Perm C),
        ColorSupported c perm → ColorBounded c n →
        ∃ Y : Set (Atom k),AtomSupportedSubset Y ∧ Y.Infinite ∧ ColorRainbow c Y := by
  constructor
  · intro h C c perm hs hb
    exact arbitrary_supported_coloring_rrt h c perm hs hb
  · intro h R ⟨E,hE⟩ hb
    obtain ⟨Y,hYS,hY,hr⟩ := h (Set (MSet k m)) (classColor R) _ (fiber_coloring_supported R hE) (fiber_coloring_bounded R hb)
    exact ⟨Y,(atom_subset_support_iff Y).mp hYS,hY,(fiber_coloring_rainbow_iff R Y).mp hr⟩

/-- The paper's uniform complete model family, with the formulation by
actual arbitrary supported colorings and actual finite atom supports. -/
theorem question8_3_coloring (r n : ℕ) (hr : 3≤r) (hn1 : 2≤n) (hn2 : n<2*r) :
    ∀ m≥2,
      (∀ (C : Type) (c : MSet (2*r) m→C) (perm : BlockPerm (2*r)→Equiv.Perm C),
        ColorSupported c perm → ColorBounded c n →
        ∃ Y : Set (Atom (2*r)),AtomSupportedSubset Y ∧ Y.Infinite ∧ ColorRainbow c Y) ↔ m<r := by
  intro m hm
  exact rrt_iff_supported_coloring.symm.trans (question8_3 r n hr hn1 hn2 m hm)

/-- The negative result gives the explicit fiber-valued coloring of
the complement involution, with supported individual color objects. -/
theorem complement_actual_coloring (r m : ℕ) (hr : 2≤r) (hm : r≤m) :
    ColorSupported (classColor (complementRel r m)) (fun g => Equiv.setCongr (moveEquiv g)) ∧
    ColorBounded (classColor (complementRel r m)) 2 ∧
    (∀ S,∀ g : BlockPerm (2*r),fixesAtoms S.val g →
      Equiv.setCongr (moveEquiv g) (classColor (complementRel r m) S)=classColor (complementRel r m) S) ∧
    ¬∃ Y : Set (Atom (2*r)),AtomSupportedSubset Y ∧ Y.Infinite ∧ ColorRainbow (classColor (complementRel r m)) Y := by
  refine ⟨fiber_coloring_supported _ complement_empty_supported,fiber_coloring_bounded _ (complement_two_bounded r m),?_,?_⟩
  · intro S g hg
    have h : fixesAtoms (atomsOfBlocks ∅ ∪ S.val) g := by simpa [atomsOfBlocks] using hg
    exact classColor_individual_support _ complement_empty_supported S g h
  · rintro ⟨Y,hYS,hY,hR⟩
    exact no_infinite_rainbow hr hm Y ((atom_subset_support_iff Y).mp hYS) hY
      ((fiber_coloring_rainbow_iff _ Y).mp hR)

#print axioms atom_rel_support_iff
#print axioms finite_subset_supported_enumeration
#print axioms arbitrary_color_kernel_supported
#print axioms rrt_iff_supported_coloring
#print axioms question8_3_coloring
#print axioms complement_actual_coloring
end RainbowBlocks
