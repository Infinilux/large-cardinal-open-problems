import ReesZeroTransversal
import Mathlib.Algebra.Group.TransferInstance
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.SetTheory.Cardinal.Finsupp
import Mathlib.Algebra.Group.Opposite
import Mathlib.Algebra.Group.ULift

/-! Strictly dominant row/column Rees zero-matrix regimes. -/
namespace ReesZeroTransversal

open Cardinal Set
universe u
variable {I G L : Type u} [Group G]

def Neighbors (P : L → I → Option G) (i : I) : Set L := {l | P l i ≠ none}

private theorem placeDistinct [Infinite L] (N : I → Set L) (size : ∀ j, #(N j) = #L)
    (d : Stage L ≃ I × L) (i : Stage L) (prev : ∀ j, j < i → L) :
    ∃ a : L, a ∈ N (d i).1 ∧ a ∉ Set.range (fun j : Set.Iio i => prev j.1 j.2) := by
  classical
  by_contra! h
  have hs : #(N (d i).1) < #L :=
    ((mk_le_mk_of_subset h).trans mk_range_le).trans_lt (stageSmall i)
  exact (lt_irrefl _) ((size _).symm ▸ hs)

private noncomputable def placements [Infinite L] (N : I → Set L)
    (size : ∀ j, #(N j) = #L) (d : Stage L ≃ I × L) (i : Stage L) : L :=
  (wellFounded_lt (α := Stage L)).fix
    (fun j prev => Classical.choose (placeDistinct N size d j prev)) i

private theorem placementsSpec [Infinite L] (N : I → Set L)
    (size : ∀ j, #(N j) = #L) (d : Stage L ≃ I × L) (i : Stage L) :
    placements N size d i ∈ N (d i).1 ∧
      placements N size d i ∉ Set.range (fun j : Set.Iio i => placements N size d j.1) := by
  have he : placements N size d i =
      Classical.choose (placeDistinct N size d i (fun j _ => placements N size d j)) := by
    unfold placements
    rw [WellFounded.fix_eq]
  rw [he]
  exact Classical.choose_spec (placeDistinct N size d i (fun j _ => placements N size d j))

/-- Allocate a disjoint large block of neighbors to every index, then
assign any leftover points to compatible indices. -/
theorem compatiblePartition [Nonempty I] [Infinite L] (hI : #I ≤ #L)
    (N : I → Set L) (size : ∀ j, #(N j) = #L) (cover : ∀ l, ∃ j, l ∈ N j) :
    ∃ label : L → I, (∀ l, l ∈ N (label l)) ∧
      ∀ j, #({l : L // label l = j}) = #L := by
  classical
  have he : #(I × L) = #L := by
    simpa only [mk_prod,lift_id] using mul_eq_right (aleph0_le_mk L) hI (mk_ne_zero I)
  let d : Stage L ≃ I × L :=
    Classical.choice (Cardinal.eq.mp ((mk_ord_toType (#L)).trans he.symm))
  have pinj : Function.Injective (placements N size d) := by
    intro i j hij
    rcases lt_trichotomy i j with h|h|h
    · exact ((placementsSpec N size d j).2 ⟨⟨i,h⟩,hij⟩).elim
    · exact h
    · exact ((placementsSpec N size d i).2 ⟨⟨j,h⟩,hij.symm⟩).elim
  let f (q : I × L) := placements N size d (d.symm q)
  have hf : Function.Injective f := pinj.comp d.symm.injective
  have compatible (q : I × L) : f q ∈ N q.1 := by
    simpa [f] using (placementsSpec N size d (d.symm q)).1
  let label (l : L) : I := if h : l ∈ Set.range f then (Classical.choose h).1
    else Classical.choose (cover l)
  have label_f (q : I × L) : label (f q) = q.1 := by
    unfold label
    have hm : f q ∈ Set.range f := ⟨q,rfl⟩
    rw [dite_eq_left hm]
    exact congrArg Prod.fst (hf (Classical.choose_spec hm))
  refine ⟨label, ?_, fun j => le_antisymm (mk_le_of_injective Subtype.val_injective) ?_⟩
  · intro l
    by_cases h : l ∈ Set.range f
    · obtain ⟨q, rfl⟩ := h
      rw [label_f]
      exact compatible q
    · unfold label
      rw [dite_eq_right h]
      exact Classical.choose_spec (cover l)
  · exact mk_le_of_injective (f := fun l : L => (⟨f (j,l),label_f (j,l)⟩ :
        {l : L // label l = j})) (fun _ _ he => congrArg Prod.snd (hf (congrArg Subtype.val he)))

/-- Every nonempty well-orderable cardinal carries a group structure. -/
@[instance_reducible] noncomputable def indexGroup (I : Type u) [Nonempty I] : Group I := by
  classical
  by_cases h : Infinite I
  · letI := h
    let E := I →₀ ZMod 2
    let _ : Nontrivial (ZMod 2) := by
      change Nontrivial (Fin 2)
      exact ⟨0,1,by decide⟩
    have hZ : lift.{u} #(ZMod 2) ≤ #I := by
      rw [mk_fintype, ZMod.card, lift_natCast]
      exact (natCast_lt_aleph0 (n:=2)).le.trans (aleph0_le_mk I)
    have he : #E = #I := by
      rw [show E = (I →₀ ZMod 2) by rfl, mk_finsupp_lift_of_infinite, lift_id', max_eq_left hZ]
    let e : I ≃ Multiplicative E := Classical.choice (Cardinal.eq.mp he.symm)
    exact e.group
  · letI : Finite I := not_infinite_iff_finite.mp h
    let n := Nat.card I
    letI : NeZero n := ⟨Nat.card_pos.ne'⟩
    let E := ULift.{u} (ZMod n)
    have he : #E = #I := by
      let _ : Finite E := inferInstance
      apply (Cardinal.toNat_inj_of_lt_aleph0 (mk_lt_aleph0 (α:=E)) (mk_lt_aleph0 (α:=I))).mp
      change Nat.card E = Nat.card I
      simp [E,n]
    let e : I ≃ Multiplicative E := Classical.choice (Cardinal.eq.mp he.symm)
    exact e.group

/-- The partition and coordinate data for an index-dominant construction. -/
structure ColumnData (P : L → I → Option G) where
  label : L → I
  p : L → G
  entry_eq : ∀ l, P l (label l) = some (p l)
  source : ∀ j, {l // label l = j} ≃ G × L
  target : L ≃ I × G × L

section Coordinates
variable [Group I]

abbrev Coords (I G L : Type u) := I × I × G × G × L

private def xCoord {P : L → I → Option G} (d : ColumnData P) :
    Cell I G L ≃ Coords I G L where
  toFun x :=
    let j := d.label x.col
    let s := d.source j ⟨x.col,rfl⟩
    (x.row,j,s.1,x.val * d.p x.col,s.2)
  invFun q :=
    let l := (d.source q.2.1).symm (q.2.2.1,q.2.2.2.2)
    ⟨q.1,q.2.2.2.1 * (d.p l.val)⁻¹,l.val⟩
  left_inv x := by
    rcases x with ⟨i,g,l⟩
    simp
  right_inv q := by
    rcases q with ⟨i,j,k,v,w⟩
    let l := (d.source j).symm (k,w)
    have h := l.property
    change (i,d.label l.val,(d.source (d.label l.val) ⟨l.val,rfl⟩).1,
        v * (d.p l.val)⁻¹ * d.p l.val,(d.source (d.label l.val) ⟨l.val,rfl⟩).2) =
        (i,j,k,v,w)
    have dep (a : L) (j' : I) (h' : d.label a = j') :
        d.source (d.label a) ⟨a,rfl⟩ = d.source j' ⟨a,h'⟩ := by
      subst j'
      rfl
    have hw : (d.source (d.label l.val)) ⟨l.val,rfl⟩ = (k,w) :=
      (dep l.val j h).trans ((d.source j).apply_symm_apply (k,w))
    simp [h,hw]

private def yCoord {P : L → I → Option G} (d : ColumnData P) :
    Cell I G L ≃ Coords I G L where
  toFun y :=
    let t := d.target y.col
    (y.row * t.1⁻¹,y.row,y.val,t.2.1,t.2.2)
  invFun q := ⟨q.2.1,q.2.2.1,d.target.symm (q.1⁻¹ * q.2.1,q.2.2.2.1,q.2.2.2.2)⟩
  left_inv y := by
    rcases y with ⟨j,k,l⟩
    simp [mul_assoc]
  right_inv q := by
    rcases q with ⟨i,j,k,v,w⟩
    simp

private def zCoord {P : L → I → Option G} (d : ColumnData P) :
    Cell I G L ≃ Coords I G L where
  toFun z :=
    let t := d.target z.col
    (z.row,z.row * t.1,t.2.1⁻¹ * z.val,t.2.1,t.2.2)
  invFun q := ⟨q.1,q.2.2.2.1 * q.2.2.1,d.target.symm (q.1⁻¹ * q.2.1,q.2.2.2.1,q.2.2.2.2)⟩
  left_inv z := by
    rcases z with ⟨i,k,l⟩
    simp
  right_inv q := by
    rcases q with ⟨i,j,k,v,w⟩
    simp

/-- In normalized coordinates, the matching swaps the two group coordinates. -/
def columnMatching {P : L → I → Option G} (d : ColumnData P) : Matching (Admissible P) where
  perm := (xCoord d).trans (yCoord d).symm
  symbol := (xCoord d).trans (zCoord d).symm
  admissible x := by
    obtain ⟨q,rfl⟩ := (xCoord d).symm.surjective x
    simp only [Equiv.trans_apply,Equiv.apply_symm_apply]
    rcases q with ⟨i,j,k,v,w⟩
    let l := (d.source j).symm (k,w)
    let t := d.target.symm (i⁻¹ * j,v,w)
    have hp : P l.val j = some (d.p l.val) :=
      (congrArg (fun j' => P l.val j') l.property).symm.trans (d.entry_eq _)
    change prodCell P ⟨i,v * (d.p l.val)⁻¹,l.val⟩ ⟨j,k,t⟩ = some ⟨i,v*k,t⟩
    simp [prodCell,hp]

end Coordinates

theorem columnNecessity (P : L → I → Option G) [Infinite L]
    (hI : #I < #L) (hG : #G < #L) (m : CompleteMapping P) :
    ∀ j : I, #(Neighbors P j) = #L := by
  classical
  intro j
  let a := restrictMatching m
  let y (l : L) : Cell I G L := ⟨j,1,l⟩
  let x (l : L) : Cell I G L := a.perm.symm (y l)
  have hn (l : L) : (x l).col ∈ Neighbors P j := by
    have hm : prodCell P (x l) (a.perm (x l)) = some (a.symbol (x l)) := a.admissible _
    rw [show a.perm (x l) = y l from a.perm.apply_symm_apply _] at hm
    change P (x l).col j ≠ none
    intro h
    simp [prodCell,y,h] at hm
  let f (l : L) : I × G × Neighbors P j := ((x l).row,(x l).val,⟨(x l).col,hn l⟩)
  have inj : Function.Injective f := by
    intro s t h
    have e : x s = x t := Cell.ext (congrArg Prod.fst h)
      (congrArg (fun q => q.2.1) h) (congrArg (fun q => q.2.2.val) h)
    exact congrArg Cell.col (a.perm.symm.injective e)
  have low := mk_le_of_injective inj
  simp only [mk_prod,lift_id] at low
  apply le_antisymm (mk_le_of_injective Subtype.val_injective)
  by_contra! h
  exact (lt_irrefl _) (low.trans_lt (mul_lt_of_lt (aleph0_le_mk L) hI
    (mul_lt_of_lt (aleph0_le_mk L) hG h)))

/-- The column-dominant theorem. Only row support is needed as a separate
assumption, since the full-size-neighborhood condition ensures column support. -/
theorem strictlyDominantColumn (P : L → I → Option G) [Nonempty I] [Infinite L]
    (hI : #I < #L) (hG : #G < #L) (rows : ∀ l, ∃ i p, P l i = some p) :
    Nonempty (CompleteMapping P) ↔ ∀ j : I, #(Neighbors P j) = #L := by
  classical
  refine ⟨fun ⟨m⟩ => columnNecessity P hI hG m, fun hn => ?_⟩
  obtain ⟨lab,hl,hs⟩ := compatiblePartition hI.le (Neighbors P) hn (fun l => by
    obtain ⟨i,p,h⟩ := rows l
    exact ⟨i,by simp [Neighbors,h]⟩)
  have ex (l : L) : ∃ p, P l (lab l) = some p := by
    have h : P l (lab l) ≠ none := hl l
    cases he : P l (lab l) with
    | none => exact (h he).elim
    | some p => exact ⟨p,rfl⟩
  have hGL : #(G × L) = #L := by
    simpa only [mk_prod,lift_id] using mul_eq_right (aleph0_le_mk L) hG.le (mk_ne_zero G)
  have hIGL : #(I × G × L) = #L := by
    rw [mk_prod,lift_id,lift_id,hGL,mul_eq_right (aleph0_le_mk L) hI.le (mk_ne_zero I)]
  let d : ColumnData P := ⟨lab,fun l => Classical.choose (ex l),
    fun l => Classical.choose_spec (ex l),
    fun j => Classical.choice (Cardinal.eq.mp ((hs j).trans hGL.symm)),
    Classical.choice (Cardinal.eq.mp hIGL.symm)⟩
  let _ : Group I := indexGroup I
  exact ⟨liftMatching (columnMatching d)⟩

#print axioms strictlyDominantColumn


/-- Opposite sandwich matrix, with row/column indices exchanged. -/
def oppositeMatrix (P : L → I → Option G) (i : I) (l : L) : Option Gᵐᵒᵖ :=
  (P l i).map MulOpposite.op

def oppositeCell : Cell I G L ≃ Cell L Gᵐᵒᵖ I where
  toFun x := ⟨x.col,MulOpposite.op x.val,x.row⟩
  invFun x := ⟨x.col,MulOpposite.unop x.val,x.row⟩
  left_inv := by rintro ⟨i,g,l⟩; rfl
  right_inv := by rintro ⟨l,g,i⟩; rfl

theorem oppositeCellMul (P : L → I → Option G) (x y : Cell I G L) :
    prodCell (oppositeMatrix P) (oppositeCell x) (oppositeCell y) =
      (prodCell P y x).map oppositeCell := by
  change ((P y.col x.row).map MulOpposite.op).map
      (fun p => ⟨x.col, MulOpposite.op x.val * p * MulOpposite.op y.val, y.row⟩) =
    ((P y.col x.row).map (fun p => ⟨y.row,y.val * p * x.val,x.col⟩)).map oppositeCell
  cases P y.col x.row with
  | none => rfl
  | some p =>
    simp [oppositeCell, ← MulOpposite.op_mul, mul_assoc]

def matchingOpposite {P : L → I → Option G} (m : Matching (Admissible P)) :
    Matching (Admissible (oppositeMatrix P)) where
  perm := oppositeCell.symm.trans (m.perm.symm.trans oppositeCell)
  symbol := oppositeCell.symm.trans (m.perm.symm.trans (m.symbol.trans oppositeCell))
  admissible z := by
    let x := m.perm.symm (oppositeCell.symm z)
    have h : prodCell P x (m.perm x) = some (m.symbol x) := m.admissible x
    rw [show m.perm x = oppositeCell.symm z from m.perm.apply_symm_apply _] at h
    change prodCell (oppositeMatrix P) z (oppositeCell x) = some (oppositeCell (m.symbol x))
    rw [show z = oppositeCell (oppositeCell.symm z) from (oppositeCell.apply_symm_apply z).symm]
    rw [oppositeCellMul,h]
    rfl

def matchingOfOpposite {P : L → I → Option G} (m : Matching (Admissible (oppositeMatrix P))) :
    Matching (Admissible P) where
  perm := oppositeCell.trans (m.perm.symm.trans oppositeCell.symm)
  symbol := oppositeCell.trans (m.perm.symm.trans (m.symbol.trans oppositeCell.symm))
  admissible x := by
    let y := m.perm.symm (oppositeCell x)
    have h : prodCell (oppositeMatrix P) y (m.perm y) = some (m.symbol y) := m.admissible y
    rw [show m.perm y = oppositeCell x from m.perm.apply_symm_apply _] at h
    have he := oppositeCellMul P (oppositeCell.symm y) x
    rw [Equiv.apply_symm_apply,h] at he
    apply oppositeCell.optionCongr.injective
    change (prodCell P x (oppositeCell.symm y)).map oppositeCell =
      some (oppositeCell (oppositeCell.symm (m.symbol y)))
    rw [Equiv.apply_symm_apply]
    exact he.symm

def RowNeighbors (P : L → I → Option G) (l : L) : Set I := {i | P l i ≠ none}

omit [Group G] in
theorem oppositeNeighbors (P : L → I → Option G) (l : L) :
    Neighbors (oppositeMatrix P) l = RowNeighbors P l := by
  ext i
  change (P l i).map MulOpposite.op ≠ none ↔ P l i ≠ none
  cases P l i <;> simp

theorem strictlyDominantRow (P : L → I → Option G) [Nonempty L] [Infinite I]
    (hL : #L < #I) (hG : #G < #I) (cols : ∀ i, ∃ l p, P l i = some p) :
    Nonempty (CompleteMapping P) ↔ ∀ l : L, #(RowNeighbors P l) = #I := by
  have hg : #(Gᵐᵒᵖ) < #I := by
    rw [← (MulOpposite.opEquiv : G ≃ Gᵐᵒᵖ).cardinal_eq]
    exact hG
  have hcols (i : I) : ∃ l p, oppositeMatrix P i l = some p := by
    obtain ⟨l,p,hp⟩ := cols i
    exact ⟨l,MulOpposite.op p,by simp [oppositeMatrix,hp]⟩
  have e := strictlyDominantColumn (oppositeMatrix P) hL hg hcols
  constructor
  · rintro ⟨m⟩
    simpa only [oppositeNeighbors] using e.mp ⟨liftMatching (matchingOpposite (restrictMatching m))⟩
  · intro h
    obtain ⟨m⟩ := e.mpr (by simpa only [oppositeNeighbors] using h)
    exact ⟨liftMatching (matchingOfOpposite (restrictMatching m))⟩

/-- If equally large index sets admit a full-cardinality support matching,
the balanced Rees-zero semigroup has a complete mapping. -/
theorem balancedWithSupportMatching {M : Type u} (P : L → I → Option G) [Infinite I]
    (same : #I = #L) (smallG : #G ≤ #I) (size : #I ≤ #M)
    (l : M ↪ L) (j : M ↪ I)
    (support : ∀ m, ∃ p, P (l m) (j m) = some p) (reg : Supported P) :
    Nonempty (CompleteMapping P) := by
  classical
  have bigM : ℵ₀ ≤ #M := (aleph0_le_mk I).trans size
  let _ : Infinite M := aleph0_le_mk_iff.mp bigM
  let m₀ := Classical.choice (Infinite.nonempty M)
  let l₀ := l m₀
  let i₀ := j m₀
  let _ : Infinite (Cell I G L) := Infinite.of_injective
    (fun i : I => (⟨i,1,l₀⟩ : Cell I G L)) (fun _ _ h => congrArg Cell.row h)
  have hC : #(Cell I G L) ≤ #M := by
    rw [cellCard, ← same, mul_eq_right (aleph0_le_mk I) smallG (mk_ne_zero G),
      mul_eq_self (aleph0_le_mk I)]
    exact size
  have large : LargeTable M (Admissible P) := by
    refine ⟨?_,?_,?_⟩
    · intro x
      obtain ⟨i,p,hp⟩ := reg.1 x.col
      refine ⟨⟨fun m => ⟨i,1,l m⟩,fun _ _ he => l.injective (congrArg Cell.col he)⟩,
        ⟨fun m => ⟨x.row,x.val*p,l m⟩,fun _ _ he => l.injective (congrArg Cell.col he)⟩,
        fun m => ?_⟩
      change prodCell P x ⟨i,1,l m⟩ = some ⟨x.row,x.val*p,l m⟩
      simp [prodCell,hp]
    · intro y
      obtain ⟨k,p,hp⟩ := reg.2 y.row
      refine ⟨⟨fun m => ⟨j m,1,k⟩,fun _ _ he => j.injective (congrArg Cell.row he)⟩,
        ⟨fun m => ⟨j m,p*y.val,y.col⟩,fun _ _ he => j.injective (congrArg Cell.row he)⟩,
        fun m => ?_⟩
      change prodCell P ⟨j m,1,k⟩ y = some ⟨j m,p*y.val,y.col⟩
      simp [prodCell,hp]
    · intro z
      let p (m : M) := Classical.choose (support m)
      refine ⟨⟨fun m => ⟨z.row,1,l m⟩,fun _ _ he => l.injective (congrArg Cell.col he)⟩,
        ⟨fun m => ⟨j m,(p m)⁻¹*z.val,z.col⟩,fun _ _ he => j.injective (congrArg Cell.row he)⟩,
        fun m => ?_⟩
      have hp : P (l m) (j m) = some (p m) := Classical.choose_spec (support m)
      change prodCell P ⟨z.row,1,l m⟩ ⟨j m,(p m)⁻¹*z.val,z.col⟩ = some z
      simp [prodCell,hp]
  exact ⟨liftMatching (largeMatching large hC ⟨i₀,1,l₀⟩)⟩

#print axioms strictlyDominantRow
#print axioms balancedWithSupportMatching

end ReesZeroTransversal
