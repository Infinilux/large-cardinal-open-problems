import KYPriorEastonConditions

set_option maxHeartbeats 450000
set_option Elab.async false

/-! The sparse prior-ground row permutation pool. It uses the exact same
literal five-coordinate tuples as conditions. Only genuine ground-owned
sparse graphs are selected, and identity is recovered off their moved rows. -/
namespace KYGroundModel.PriorEastonRows
open KYForcingNames GroundDischarge GroundHS
open KaragilaYuan.InternalLos
open KYGroundModel.UltrapowerSentence (boundedAll boundedEx realize_boundedAll realize_boundedEx)
open KYGroundModel.PriorEastonConditions
open KYGroundModel.WBaseClosure (modelSep)
open scoped Classical
universe u
variable {P : Type u} (C : CodedGround P) (M : GroundModelZF C)
local notation "T" => GroundType C

def movedOnlyAt {k} (g Zero : Fin k) : Formula k :=
  boundedAll g (.ex (.ex (.ex (.ex ((tupleAt 4 3 2 1 0 (up5 Zero)).and
    (.not (.eq 1 0)))))))

def MovedOnly (g Zero : T) : Prop :=
  ∀ z : T, z.val ∈ g.val → ∃ a n i j : T,
    z.val = tuple a.val n.val i.val j.val Zero.val ∧ i ≠ j

include M in
theorem realize_movedOnlyAt {k} (g Zero : Fin k) (η : Fin k → T) :
    realize GroundMem (movedOnlyAt g Zero) η ↔ MovedOnly C (η g) (η Zero) := by
  simp only [movedOnlyAt,MovedOnly,realize_boundedAll C,realize,realize_tupleAt (M:=M),up5]
  rfl

def rowValueAt {k} (g Zero a n i j : Fin k) : Formula k :=
  Axioms.disj (hasTupleAt g a n i j Zero) (.and (.eq i j)
    (.not (.ex (hasTupleAt g.succ a.succ n.succ i.succ 0 Zero.succ))))

def RowValue (g Zero a n i j : T) : Prop :=
  tuple a.val n.val i.val j.val Zero.val ∈ g.val ∨
    (i=j ∧ ¬∃ d : T, tuple a.val n.val i.val d.val Zero.val ∈ g.val)

include M in
theorem realize_rowValueAt {k} (g Zero a n i j : Fin k) (η : Fin k → T) :
    realize GroundMem (rowValueAt g Zero a n i j) η ↔
      RowValue C (η g) (η Zero) (η a) (η n) (η i) (η j) := by
  simp only [rowValueAt,RowValue,Axioms.realize_disj,realize,realize_hasTupleAt (M:=M)]
  rfl

def rowPermAt {k} (g Zero a n α : Fin k) : Formula k :=
  .and (boundedAll α (boundedEx α.succ
    (rowValueAt g.succ.succ Zero.succ.succ a.succ.succ n.succ.succ 1 0)))
  (.and (boundedAll α (boundedEx α.succ
    (rowValueAt g.succ.succ Zero.succ.succ a.succ.succ n.succ.succ 0 1)))
  (.and (boundedAll α (boundedAll α.succ (boundedAll α.succ.succ
    (Axioms.imp
      ((rowValueAt (up3 g) (up3 Zero) (up3 a) (up3 n) 2 1).and
        (rowValueAt (up3 g) (up3 Zero) (up3 a) (up3 n) 2 0))
      (.eq 1 0)))))
    (boundedAll α (boundedAll α.succ (boundedAll α.succ.succ
      (Axioms.imp
        ((rowValueAt (up3 g) (up3 Zero) (up3 a) (up3 n) 1 2).and
          (rowValueAt (up3 g) (up3 Zero) (up3 a) (up3 n) 0 2))
        (.eq 1 0)))))))

structure RowPerm (g Zero a n α : T) : Prop where
  total : ∀ i : T, i.val ∈ α.val → ∃ j : T, j.val ∈ α.val ∧ RowValue C g Zero a n i j
  onto : ∀ j : T, j.val ∈ α.val → ∃ i : T, i.val ∈ α.val ∧ RowValue C g Zero a n i j
  single : ∀ i : T, i.val ∈ α.val → ∀ j : T, j.val ∈ α.val → ∀ d : T, d.val ∈ α.val →
    RowValue C g Zero a n i j ∧ RowValue C g Zero a n i d → j=d
  injective : ∀ j : T, j.val ∈ α.val → ∀ i : T, i.val ∈ α.val → ∀ d : T, d.val ∈ α.val →
    RowValue C g Zero a n i j ∧ RowValue C g Zero a n d j → i=d

include M in
theorem realize_rowPermAt {k} (g Zero a n α : Fin k) (η : Fin k → T) :
    realize GroundMem (rowPermAt g Zero a n α) η ↔
      RowPerm C (η g) (η Zero) (η a) (η n) (η α) := by
  simp only [rowPermAt,realize,realize_boundedAll C,realize_boundedEx C,
    Axioms.realize_imp,realize_rowValueAt (M:=M),up3]
  exact ⟨fun ⟨t,o,s,i⟩ => ⟨t,o,s,i⟩,fun h => ⟨h.total,h.onto,h.single,h.injective⟩⟩

noncomputable def decodeRow {g Zero a n α : T} (h : RowPerm C g Zero a n α) :
    Equiv.Perm {i : T // i.val ∈ α.val} := by
  let f (i : {i : T // i.val ∈ α.val}) := Classical.choose (h.total i.val i.property)
  have hf (i : {i : T // i.val ∈ α.val}) := Classical.choose_spec (h.total i.val i.property)
  let F (i : {i : T // i.val ∈ α.val}) : {i : T // i.val ∈ α.val} := ⟨f i,(hf i).1⟩
  apply Equiv.ofBijective F
  constructor
  · intro i d he
    have hVal : f i = f d := congrArg Subtype.val he
    exact Subtype.ext (h.injective (f i) (hf i).1 i.val i.property d.val d.property
      ⟨(hf i).2,hVal.symm ▸ (hf d).2⟩)
  · intro j
    obtain ⟨i,hi,hr⟩ := h.onto j.val j.property
    let i' : {i : T // i.val ∈ α.val} := ⟨i,hi⟩
    exact ⟨i',Subtype.ext (h.single i hi (f i') (hf i').1 j.val j.property ⟨(hf i').2,hr⟩)⟩

theorem decodeRow_spec {g Zero a n α : T} (h : RowPerm C g Zero a n α)
    (i j : {i : T // i.val ∈ α.val}) :
    (decodeRow C h) i = j ↔ RowValue C g Zero a n i.val j.val := by
  constructor
  · intro he
    have hv : RowValue C g Zero a n i.val (((decodeRow C h) i).val) :=
      (Classical.choose_spec (h.total i.val i.property)).2
    exact he ▸ hv
  · intro hv
    have hw : RowValue C g Zero a n i.val (((decodeRow C h) i).val) :=
      (Classical.choose_spec (h.total i.val i.property)).2
    exact Subtype.ext (h.single i.val i.property _ ((decodeRow C h) i).property j.val j.property ⟨hw,hv⟩)

def rowsAt {k} (g A W L Zero : Fin k) : Formula k :=
  .and (movedOnlyAt g Zero)
    (boundedAll A (boundedAll W.succ (Axioms.all
      (Axioms.imp (pairMemAt (up3 L) 2 0) (rowPermAt (up3 g) (up3 Zero) 2 1 0)))))

structure Rows (g A W L Zero : T) : Prop where
  moved : MovedOnly C g Zero
  permutation : ∀ a : T, a.val ∈ A.val → ∀ n : T, n.val ∈ W.val → ∀ α : T,
    ZFSet.pair a.val α.val ∈ L.val → RowPerm C g Zero a n α

include M in
theorem realize_rowsAt {k} (g A W L Zero : Fin k) (η : Fin k → T) :
    realize GroundMem (rowsAt g A W L Zero) η ↔
      Rows C (η g) (η A) (η W) (η L) (η Zero) := by
  simp only [rowsAt,realize,realize_movedOnlyAt (M:=M),realize_boundedAll C,
    Axioms.realize_all,Axioms.realize_imp,realize_pairMemAt C M,realize_rowPermAt (M:=M),up3]
  exact ⟨fun ⟨h₁,h₂⟩ => ⟨h₁,h₂⟩,fun h => ⟨h.moved,h.permutation⟩⟩

def poolAt {k} (G Q A W L Zero : Fin k) : Formula k :=
  Axioms.all (Axioms.equiv (.mem 0 G.succ)
    (.and (.mem 0 Q.succ) (rowsAt 0 A.succ W.succ L.succ Zero.succ)))

include M in
theorem realize_poolAt {k} (G Q A W L Zero : Fin k) (η : Fin k → T) :
    realize GroundMem (poolAt G Q A W L Zero) η ↔
      ∀ g : T, g.val ∈ (η G).val ↔ g.val ∈ (η Q).val ∧ Rows C g (η A) (η W) (η L) (η Zero) := by
  simp only [poolAt,Axioms.realize_all,Axioms.realize_equiv,realize,realize_rowsAt (M:=M)]
  rfl

include M in
theorem exists_pool (Q A W L Zero : T) : ∃ G : T,
    ∀ g : T, g.val ∈ G.val ↔ g.val ∈ Q.val ∧ Rows C g A W L Zero := by
  obtain ⟨G,hG⟩ := modelSep (n:=4) C M (rowsAt 0 1 2 3 4) ![A,W,L,Zero] Q
  exact ⟨G,fun g => (hG g).trans (Iff.rfl.and
    (realize_rowsAt C (M:=M) 0 1 2 3 4 (extend g ![A,W,L,Zero])))⟩

#print axioms decodeRow_spec
#print axioms exists_pool
end KYGroundModel.PriorEastonRows
