import KYPriorEastonAction
import KYPriorEastonStages

set_option maxHeartbeats 700000
set_option Elab.async false

/-! Literal composition of native sparse row codes. This file checks the
actual product graph and its per-frame permutations independently of the
separate small-domain union lemma for the resulting moved graph. -/
namespace KYGroundModel.PriorEastonRowProduct
open KYForcingNames GroundDischarge GroundHS GroundOrbit
open KaragilaYuan.InternalLos
open KYGroundModel.UltrapowerSentence
open KYGroundModel.CriticalSentenceParts (GraphFunction)
open KYGroundModel.PriorEastonConditions
open KYGroundModel.PriorEastonRows
open KYGroundModel.PriorEastonAction (tuple_inj value_in_bound)
open KYGroundModel.WBaseClosure (modelSep)
open scoped Classical
universe u

variable {P : Type u} (C : CodedGround P) (M : GroundModelZF C)
local notation "T" => GroundType C

def up4 {n} (i : Fin n) : Fin (n+4) := i.succ.succ.succ.succ

def composeValueAt {k} (g h Zero a n α i j : Fin k) : Formula k :=
  boundedEx α ((rowValueAt h.succ Zero.succ a.succ n.succ i.succ 0).and
    (rowValueAt g.succ Zero.succ a.succ n.succ 0 j.succ))

def ComposeValue (g h Zero a n α i j : T) : Prop :=
  ∃ t : T, t.val ∈ α.val ∧ RowValue C h Zero a n i t ∧ RowValue C g Zero a n t j

include M in
theorem realize_composeValueAt {k} (g h Zero a n α i j : Fin k) (η : Fin k → T) :
    realize GroundMem (composeValueAt g h Zero a n α i j) η ↔
      ComposeValue C (η g) (η h) (η Zero) (η a) (η n) (η α) (η i) (η j) := by
  simp only [composeValueAt,ComposeValue,realize_boundedEx C,realize,
    realize_rowValueAt (M:=M)]
  rfl

def productEntryAt {k} (g h Zero A W L z : Fin k) : Formula k :=
  .ex (.ex (.ex (.ex ((tupleAt (up4 z) 3 2 1 0 (up4 Zero)).and
    ((Formula.mem 3 (up4 A)).and ((Formula.mem 2 (up4 W)).and
      ((Formula.not (.eq 1 0)).and (.ex ((pairMemAt (up5 L) 4 0).and
        ((Formula.mem 2 0).and ((Formula.mem 1 0).and
          (composeValueAt (up5 g) (up5 h) (up5 Zero) 4 3 0 2 1))))))))))))

def ProductEntry (g h Zero A W L z : T) : Prop :=
  ∃ a n i j : T, z.val = tuple a.val n.val i.val j.val Zero.val ∧ a.val ∈ A.val ∧ n.val ∈ W.val ∧
    i ≠ j ∧ ∃ α : T, ZFSet.pair a.val α.val ∈ L.val ∧ i.val ∈ α.val ∧ j.val ∈ α.val ∧
      ComposeValue C g h Zero a n α i j

include M in
theorem realize_productEntryAt {k} (g h Zero A W L z : Fin k) (η : Fin k → T) :
    realize GroundMem (productEntryAt g h Zero A W L z) η ↔
      ProductEntry C (η g) (η h) (η Zero) (η A) (η W) (η L) (η z) := by
  simp only [productEntryAt,ProductEntry,realize,realize_tupleAt (M:=M),up4,up5,
    realize_pairMemAt C M,realize_composeValueAt (M:=M)]
  rfl

include M in
theorem exists_product_code (A W L K Bit Zero g h : T)
    (hZ : Zero.val ∈ Bit.val) (hK : K.val.IsOrdinal) (hL : GraphFunction L.val A.val K.val) :
    ∃ q : T, ∀ z : T, z.val ∈ q.val ↔ ProductEntry C g h Zero A W L z := by
  let bound : T :=
    ⟨ZFSet.prod A.val (ZFSet.prod W.val (ZFSet.prod K.val (ZFSet.prod K.val Bit.val))),
      tuple_bound C (M:=M) A W K Bit⟩
  obtain ⟨q,hq⟩ := modelSep (n:=6) C M (productEntryAt 1 2 3 4 5 6 0) ![g,h,Zero,A,W,L] bound
  refine ⟨q,fun z => ((hq z).trans (and_congr Iff.rfl
    (realize_productEntryAt C (M:=M) 1 2 3 4 5 6 0 (extend z ![g,h,Zero,A,W,L])))).trans
      ⟨And.right,?_⟩⟩
  rintro ⟨a,n,i,j,he,ha,hn,hij,α,hα,hi,hj,hComp⟩
  refine ⟨?_,a,n,i,j,he,ha,hn,hij,α,hα,hi,hj,hComp⟩
  obtain ⟨β,hβ,hp⟩ := hL.total a.val ha
  have hαK : α.val ∈ K.val := (hL.single _ _ _ hp hα) ▸ hβ
  change z.val ∈ ZFSet.prod A.val (ZFSet.prod W.val (ZFSet.prod K.val (ZFSet.prod K.val Bit.val)))
  rw [he]
  exact ZFSet.pair_mem_prod.2 ⟨ha,ZFSet.pair_mem_prod.2 ⟨hn,
    ZFSet.pair_mem_prod.2 ⟨hK.isTransitive.mem_trans hi hαK,
      ZFSet.pair_mem_prod.2 ⟨hK.isTransitive.mem_trans hj hαK,hZ⟩⟩⟩⟩

theorem compose_functional {g h Zero a n α i j j' : T}
    (hG : RowPerm C g Zero a n α) (hH : RowPerm C h Zero a n α)
    (hi : i.val ∈ α.val) (hj : j.val ∈ α.val) (hj' : j'.val ∈ α.val)
    (h₁ : ComposeValue C g h Zero a n α i j) (h₂ : ComposeValue C g h Zero a n α i j') : j=j' := by
  obtain ⟨t,ht,hh,hg⟩ := h₁
  obtain ⟨t',ht',hh',hg'⟩ := h₂
  have he := hH.single i hi t ht t' ht' ⟨hh,hh'⟩
  exact hG.single t ht j hj j' hj' ⟨hg,he.symm ▸ hg'⟩

include M in
theorem exact_product_row {q g h Zero A W L K a n α i j : T}
    (hL : GraphFunction L.val A.val K.val)
    (hRowsG : Rows C g A W L Zero) (hRowsH : Rows C h A W L Zero)
    (hq : ∀ z : T, z.val ∈ q.val ↔ ProductEntry C g h Zero A W L z)
    (ha : a.val ∈ A.val) (hn : n.val ∈ W.val) (hα : ZFSet.pair a.val α.val ∈ L.val)
    (hi : i.val ∈ α.val) (hj : j.val ∈ α.val) :
    RowValue C q Zero a n i j ↔ ComposeValue C g h Zero a n α i j := by
  let p (x : T) : T := ⟨_,rawPair_ground C M a.property
    (rawPair_ground C M n.property (rawPair_ground C M i.property
      (rawPair_ground C M x.property Zero.property)))⟩
  have exactEntry (x : T) :
      tuple a.val n.val i.val x.val Zero.val ∈ q.val ↔
        i≠x ∧ x.val ∈ α.val ∧ ComposeValue C g h Zero a n α i x := by
    constructor
    · intro he
      obtain ⟨a',n',i',x',hEq,_,_,hne,α',hα',_,hx',h⟩ := (hq (p x)).1 he
      obtain ⟨ha',hn',hi',hx',_⟩ := tuple_inj C hEq
      subst a'; subst n'; subst i'; subst x'
      have e : α'=α := Subtype.ext (hL.single _ _ _ hα' hα)
      subst α'
      exact ⟨hne,by assumption,h⟩
    · rintro ⟨hne,hx,h⟩
      exact (hq (p x)).2 ⟨a,n,i,x,rfl,ha,hn,hne,α,hα,hi,hx,h⟩
  have hg := hRowsG.permutation a ha n hn α hα
  have hh := hRowsH.permutation a ha n hn α hα
  constructor
  · rintro (h|⟨rfl,hno⟩)
    · exact ((exactEntry j).1 h).2.2
    · obtain ⟨t,ht,h₁⟩ := hh.total i hi
      obtain ⟨r,hr,h₂⟩ := hg.total t ht
      have hc : ComposeValue C g h Zero a n α i r := ⟨t,ht,h₁,h₂⟩
      by_cases e : i=r
      · exact e.symm ▸ hc
      · exact (hno ⟨r,(exactEntry r).2 ⟨e,hr,hc⟩⟩).elim
  · intro h
    by_cases e : i=j
    · refine .inr ⟨e,?_⟩
      rintro ⟨x,hx⟩
      obtain ⟨hne,hxα,hComp⟩ := (exactEntry x).1 hx
      exact hne (e.trans (compose_functional C hg hh hi hj hxα h hComp))
    · exact .inl ((exactEntry j).2 ⟨e,hj,h⟩)

include M in
theorem product_rows_and_valid {q g h Zero A W L K Bit : T}
    (hZ : Zero.val ∈ Bit.val) (hL : GraphFunction L.val A.val K.val)
    (hRowsG : Rows C g A W L Zero) (hRowsH : Rows C h A W L Zero)
    (hq : ∀ z : T, z.val ∈ q.val ↔ ProductEntry C g h Zero A W L z) :
    Rows C q A W L Zero ∧ Valid C q A W L Bit ∧ Partial C q := by
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · intro z hz
    obtain ⟨a,n,i,j,he,_,_,hne,_⟩ := (hq z).1 hz
    exact ⟨a,n,i,j,he,hne⟩
  · intro a ha n hn α hα
    have hg := hRowsG.permutation a ha n hn α hα
    have hh := hRowsH.permutation a ha n hn α hα
    have exact (i j : T) (hi : i.val ∈ α.val) (hj : j.val ∈ α.val) :=
      exact_product_row C (M:=M) hL hRowsG hRowsH hq ha hn hα hi hj
    refine ⟨?_,?_,?_,?_⟩
    · intro i hi
      obtain ⟨t,ht,h₁⟩ := hh.total i hi
      obtain ⟨j,hj,h₂⟩ := hg.total t ht
      exact ⟨j,hj,(exact i j hi hj).2 ⟨t,ht,h₁,h₂⟩⟩
    · intro j hj
      obtain ⟨t,ht,h₂⟩ := hg.onto j hj
      obtain ⟨i,hi,h₁⟩ := hh.onto t ht
      exact ⟨i,hi,(exact i j hi hj).2 ⟨t,ht,h₁,h₂⟩⟩
    · intro i hi j hj j' hj' h
      exact compose_functional C hg hh hi hj hj' ((exact i j hi hj).1 h.1) ((exact i j' hi hj').1 h.2)
    · intro j hj i hi i' hi' h
      obtain ⟨t,ht,h₁,h₂⟩ := (exact i j hi hj).1 h.1
      obtain ⟨t',ht',h₁',h₂'⟩ := (exact i' j hi' hj).1 h.2
      have he := hg.injective j hj t ht t' ht' ⟨h₂,h₂'⟩
      exact hh.injective t ht i hi i' hi' ⟨h₁,he.symm ▸ h₁'⟩
  · intro z hz
    obtain ⟨a,n,i,j,he,ha,hn,_,α,hα,hi,hj,_⟩ := (hq z).1 hz
    exact ⟨a,n,i,j,Zero,he,ha,hn,hZ,α,hα,hi,hj⟩
  · intro a n i j b b' hb hb'
    have same (c : T) (hc : tuple a.val n.val i.val j.val c.val ∈ q.val) : c=Zero := by
      obtain ⟨a₁,n₁,i₁,j₁,he,_,_,_,_⟩ := (hq ⟨_,C.transitive hc q.property⟩).1 hc
      exact (tuple_inj C he).2.2.2.2
    exact (same b hb).trans (same b' hb').symm

#print axioms exists_product_code
#print axioms product_rows_and_valid

theorem product_bounded_support {q g h Zero A W L Bit R : T}
    (hCut : ∀ δ : T, δ.val ∈ R.val → δ.val.IsOrdinal)
    (hG : Condition C g A W L Bit R) (hH : Condition C h A W L Bit R)
    (hq : ∀ z : T, z.val ∈ q.val ↔ ProductEntry C g h Zero A W L z) :
    Bounded C q A R := by
  have hasStage (s a : T) (hn : ∃ n i j : T, tuple a.val n.val i.val j.val Zero.val ∈ s.val) :
      ∃ tail : T, ZFSet.pair a.val tail.val ∈ s.val := by
    obtain ⟨n,i,j,hm⟩ := hn
    have htail := (pair_components_ground C s.property hm).2
    exact ⟨⟨_,htail⟩,hm⟩
  have active {a : T} (hq' : ∃ tail : T, ZFSet.pair a.val tail.val ∈ q.val) :
      (∃ tail : T, ZFSet.pair a.val tail.val ∈ g.val) ∨
      (∃ tail : T, ZFSet.pair a.val tail.val ∈ h.val) := by
    obtain ⟨tail,ht⟩ := hq'
    obtain ⟨a',n,i,j,he,_,_,hne,α,_,_,_,t,_,hh,hg⟩ :=
      (hq ⟨_,C.transitive ht q.property⟩).1 ht
    have heq : a=a' := Subtype.ext (ZFSet.pair_inj.1 he).1
    subst a'
    rcases hh with hh|⟨he' ,_⟩
    · exact .inr (hasStage _ _ ⟨n,i,t,hh⟩)
    · subst t
      rcases hg with hg|⟨hej,_⟩
      · exact .inl (hasStage _ _ ⟨n,i,j,hg⟩)
      · exact (hne hej).elim
  intro δ hδ
  obtain ⟨β,hβ,hb⟩ := hG.support δ hδ
  obtain ⟨γ,hγ,hc⟩ := hH.support δ hδ
  have hδo := hCut δ hδ
  have up {x b c : T} (hc : c.val.IsOrdinal) (hbc : b.val ∈ c.val)
      (hx : x.val ∈ b.val ∨ x=b) : x.val ∈ c.val :=
    hx.elim (fun h => hc.isTransitive.mem_trans h hbc) (fun h => h.symm ▸ hbc)
  rcases ZFSet.IsOrdinal.mem_trichotomous (hδo.mem hβ) (hδo.mem hγ) with h|h|h
  · exact ⟨γ,hγ,fun a ha had hs => (active hs).elim
      (fun hg => .inl (up (hδo.mem hγ) h (hb a ha had hg))) (hc a ha had)⟩
  · have he : β=γ := Subtype.ext h
    exact ⟨γ,hγ,fun a ha had hs => (active hs).elim
      (fun hg => he ▸ (hb a ha had hg)) (hc a ha had)⟩
  · exact ⟨β,hβ,fun a ha had hs => (active hs).elim
      (hb a ha had) (fun hh => .inl (up (hδo.mem hβ) h (hc a ha had hh)))⟩

#print axioms product_bounded_support

end KYGroundModel.PriorEastonRowProduct
