import KYSyntacticLiteralEastonStagePacks
import KYPriorEastonRows

set_option Elab.async false
set_option maxHeartbeats 3500000

/-! The actual sparse row-permutation pool of the source, read in its
own membership structure. The two-point transposition is a literal
member, not an assumed generic automorphism. -/

namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableEaston

open InternalLos InternalZF
open KYGroundModel ZFSyntax FiniteRowTransfer GroundHS
open scoped Classical

noncomputable section
universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)
local notation "entry" => PortableCohen.tuple R M

def MovedOnly (g z₀ : A) : Prop :=
  ∀ z, R z g → ∃ a n i j, z=entry a n i j z₀ ∧ i≠j

theorem realize_movedOnly {k} (g z₀ : Fin k) (ρ : Fin k → A) :
    realize R (PriorEastonRows.movedOnlyAt g z₀) ρ ↔ MovedOnly R M (ρ g) (ρ z₀) := by
  simp only [PriorEastonRows.movedOnlyAt,MovedOnly,realize_model_boundedAll R,realize,
    PortableCohen.realize_tupleAt R M,PriorEastonConditions.up5]
  rfl

def RowValue (g z₀ a n i j : A) : Prop :=
  R (entry a n i j z₀) g ∨ (i=j ∧ ¬ ∃ d, R (entry a n i d z₀) g)

theorem realize_rowValue {k} (g z₀ a n i j : Fin k) (ρ : Fin k → A) :
    realize R (PriorEastonRows.rowValueAt g z₀ a n i j) ρ ↔
      RowValue R M (ρ g) (ρ z₀) (ρ a) (ρ n) (ρ i) (ρ j) := by
  simp only [PriorEastonRows.rowValueAt,RowValue,Axioms.realize_disj,realize,PortableCohen.realize_hasTupleAt R M]
  rfl

structure RowPerm (g z₀ a n L : A) : Prop where
  total : ∀ i, R i L → ∃ j, R j L ∧ RowValue R M g z₀ a n i j
  onto : ∀ j, R j L → ∃ i, R i L ∧ RowValue R M g z₀ a n i j
  single : ∀ i, R i L → ∀ j, R j L → ∀ d, R d L →
    RowValue R M g z₀ a n i j ∧ RowValue R M g z₀ a n i d → j=d
  one : ∀ j, R j L → ∀ i, R i L → ∀ d, R d L →
    RowValue R M g z₀ a n i j ∧ RowValue R M g z₀ a n d j → i=d

theorem realize_rowPerm {k} (g z₀ a n L : Fin k) (ρ : Fin k → A) :
    realize R (PriorEastonRows.rowPermAt g z₀ a n L) ρ ↔
      RowPerm R M (ρ g) (ρ z₀) (ρ a) (ρ n) (ρ L) := by
  simp only [PriorEastonRows.rowPermAt,realize_model_boundedAll R,realize_model_boundedEx R,
    Axioms.realize_imp,realize,realize_rowValue R M,PriorEastonConditions.up3]
  exact ⟨fun ⟨t,o,s,i⟩ => ⟨t,o,s,i⟩,fun h => ⟨h.total,h.onto,h.single,h.one⟩⟩

def decodeColumn {g z₀ a n L : A} (S : RowPerm R M g z₀ a n L) :
    Equiv.Perm {i : A // R i L} := by
  let f (i : {i : A // R i L}) := Classical.choose (S.total i.val i.property)
  have hf (i : {i : A // R i L}) := Classical.choose_spec (S.total i.val i.property)
  let F (i : {i : A // R i L}) : {i : A // R i L} := ⟨f i,(hf i).1⟩
  apply Equiv.ofBijective F
  constructor
  · intro i d he
    have hVal : f i=f d := congrArg Subtype.val he
    exact Subtype.ext (S.one (f i) (hf i).1 i.val i.property d.val d.property
      ⟨(hf i).2,hVal.symm ▸ (hf d).2⟩)
  · intro j
    obtain ⟨i,hi,hr⟩ := S.onto j.val j.property
    let i' : {i : A // R i L} := ⟨i,hi⟩
    exact ⟨i',Subtype.ext (S.single i hi (f i') (hf i').1 j.val j.property ⟨(hf i').2,hr⟩)⟩

theorem decodeColumn_spec {g z₀ a n L : A} (S : RowPerm R M g z₀ a n L)
    (i j : {i : A // R i L}) :
    decodeColumn R M S i=j ↔ RowValue R M g z₀ a n i.val j.val := by
  have h : RowValue R M g z₀ a n i.val ((decodeColumn R M S i).val) :=
    (Classical.choose_spec (S.total i.val i.property)).2
  exact ⟨fun e => e ▸ h,fun h' =>
    Subtype.ext (S.single i.val i.property _ (decodeColumn R M S i).property _ j.property ⟨h,h'⟩)⟩

structure Rows (g D Ω C z₀ : A) : Prop where
  moved : MovedOnly R M g z₀
  permutes : ∀ a, R a D → ∀ n, R n Ω → ∀ L, Edge R C a L → RowPerm R M g z₀ a n L

theorem realize_rows {k} (g D Ω C z₀ : Fin k) (ρ : Fin k → A) :
    realize R (PriorEastonRows.rowsAt g D Ω C z₀) ρ ↔ Rows R M (ρ g) (ρ D) (ρ Ω) (ρ C) (ρ z₀) := by
  simp only [PriorEastonRows.rowsAt,realize,realize_movedOnly R M,realize_model_boundedAll R,
    Axioms.realize_all,Axioms.realize_imp,realize_edge,realize_rowPerm R M,PriorEastonConditions.up3]
  exact ⟨fun ⟨h₁,h₂⟩ => ⟨h₁,h₂⟩,fun h => ⟨h.moved,h.permutes⟩⟩

def GroupPool (G Q D Ω C z₀ : A) : Prop :=
  ∀ g, R g G ↔ R g Q ∧ Rows R M g D Ω C z₀

theorem exists_groupPool (Q D Ω C z₀ : A) : ∃ G, GroupPool R M G Q D Ω C z₀ := by
  let φ : Def R (fun g => Rows R M g D Ω C z₀) :=
    ⟨4,PriorEastonRows.rowsAt 0 1 2 3 4,![D,Ω,C,z₀],fun g => realize_rows R M 0 1 2 3 4 _⟩
  exact ⟨InternalZF.sep R M Q φ,fun g => mem_sep R M Q φ g⟩

theorem rowValue_literalSwap {a n ξ ζ z₀ : A} (hNe : ξ≠ζ) (s k i j : A) :
    RowValue R M (PortableCohen.literalSwap R M a n ξ ζ z₀) z₀ s k i j ↔
      j=PortableCohen.swappedRow a n ξ ζ s k i := by
  unfold RowValue
  simp only [PortableCohen.literalSwap_iff,true_and]
  by_cases localKey : s=a ∧ k=n
  · obtain ⟨hs,hk⟩ := localKey
    subst s
    subst k
    by_cases hξ : i=ξ
    · subst i
      simp [PortableCohen.swappedRow,hNe]
    · by_cases hζ : i=ζ
      · subst i
        simp [PortableCohen.swappedRow,hNe.symm]
      · simp [PortableCohen.swappedRow,hξ,hζ,eq_comm]
  · simp only [PortableCohen.swappedRow,ite_eq_right localKey]
    constructor
    · intro h
      exact h.elim (fun e => (localKey ⟨e.1,e.2.1⟩).elim) (fun e => e.1.symm)
    · intro e
      exact .inr ⟨e.symm,fun ⟨_,h⟩ => localKey ⟨h.1,h.2.1⟩⟩

theorem literalSwap_movedRows {D Ω C a n ξ ζ z₀ L : A}
    (hC : GraphOn R D C) (hL : Edge R C a L) (hξ : R ξ L) (hζ : R ζ L) (hne : ξ≠ζ) :
    Rows R M (PortableCohen.literalSwap R M a n ξ ζ z₀) D Ω C z₀ := by
  refine ⟨?_,?_⟩
  · intro x hx
    rcases (mem_upair R M _ _ _).mp hx with e|e
    · exact ⟨a,n,ξ,ζ,e,hne⟩
    · exact ⟨a,n,ζ,ξ,e,hne.symm⟩
  · intro s hs k hk L' hL'
    let f := PortableCohen.swappedRow a n ξ ζ s k
    have read (x y : A) := rowValue_literalSwap R M (a:=a) (n:=n) (z₀:=z₀) hne s k x y
    have hf (i : A) (hi : R i L') : R (f i) L' := by
      by_cases hsk : s=a ∧ k=n
      · have es := hsk.1
        have e : L'=L := hC.functional a L' L (es ▸ hL') hL
        by_cases hξ' : i=ξ
        · simpa [f,PortableCohen.swappedRow,hsk,hξ',e] using hζ
        · by_cases hζ' : i=ζ
          · simpa [f,PortableCohen.swappedRow,hsk,hξ',hζ',e,hne.symm] using hξ
          · simpa [f,PortableCohen.swappedRow,hsk,hξ',hζ'] using hi
      · simpa [f,PortableCohen.swappedRow,hsk] using hi
    have inv : Function.Involutive f := PortableCohen.swappedRow_involutive hne s k
    exact ⟨fun i hi => ⟨f i,hf i hi,(read i (f i)).mpr rfl⟩,
      fun j hj => ⟨f j,hf j hj,(read (f j) j).mpr (inv j).symm⟩,
      fun i _ j _ d _ h => ((read i j).mp h.1).trans ((read i d).mp h.2).symm,
      fun j _ i _ d _ h => inv.injective (((read i j).mp h.1).symm.trans ((read d j).mp h.2))⟩

theorem literalSwap_in_pool {G Q D Ω C Bit Cuts a n ξ ζ z₀ L : A}
    (P : Pool R M Q D Ω C Bit Cuts) (S : GroupPool R M G Q D Ω C z₀)
    (cutNonempty : ∀ δ, R δ Cuts → R (InternalOmega.zero R M) δ)
    (hSize : ∀ a, R a D → ∃ L, Edge R C a L ∧ R (InternalOmega.succ R M
      (InternalOmega.succ R M (InternalOmega.zero R M))) L)
    (hC : GraphOn R D C) (hL : Edge R C a L) (hξ : R ξ L) (hζ : R ζ L)
    (hn : R n Ω) (h0 : R z₀ Bit) (hne : ξ≠ζ) :
    R (PortableCohen.literalSwap R M a n ξ ζ z₀) G := by
  exact (S _).mpr ⟨pool_two_writes R M P cutNonempty hSize
    ⟨hC.edge_index hL,hn,h0,L,hL,hξ,hζ⟩ ⟨hC.edge_index hL,hn,h0,L,hL,hζ,hξ⟩ (.inr (.inl hne)),
    literalSwap_movedRows R M hC hL hξ hζ hne⟩

#print axioms exists_groupPool
#print axioms literalSwap_in_pool
end
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableEaston
