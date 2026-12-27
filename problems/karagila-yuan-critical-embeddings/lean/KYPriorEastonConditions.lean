import KYUltrapowerSentence
import KYWBaseClosure

set_option maxHeartbeats 500000
set_option Elab.async false

/-! Source-relative Easton condition codes. Coordinate and cutoff data are
objects of the supplied prior transitive model, not ambient cardinals.
Cardinal comparison is by an admitted injection into a smaller ordinal. -/
namespace KYGroundModel.PriorEastonConditions
open KYForcingNames GroundDischarge GroundHS
open KaragilaYuan.InternalLos
open KYGroundModel.UltrapowerSentence
open KYGroundModel.CriticalSentenceParts (GraphFunction arrowAt realize_arrowAt)
open KYGroundModel.WBaseClosure (modelSep)
open scoped Classical

universe u
variable {P : Type u} (C : CodedGround P) (M : GroundModelZF C)
local notation "T" => GroundType C

def tuple (a n i d b : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.pair a (ZFSet.pair n (ZFSet.pair i (ZFSet.pair d b)))

def up3 {n} (i : Fin n) : Fin (n+3) := i.succ.succ.succ
def up5 {n} (i : Fin n) : Fin (n+5) := i.succ.succ.succ.succ.succ
def up6 {n} (i : Fin n) : Fin (n+6) := i.succ.succ.succ.succ.succ.succ

def tupleAt {k} (z a n i d b : Fin k) : Formula k :=
  .ex (.ex (.ex (.and (pairAt (up3 z) (up3 a) 2)
    (.and (pairAt 2 (up3 n) 1) (.and (pairAt 1 (up3 i) 0) (pairAt 0 (up3 d) (up3 b)))))))

include M in
theorem realize_tupleAt {k} (z a n i d b : Fin k) (η : Fin k → T) :
    realize GroundMem (tupleAt z a n i d b) η ↔
      (η z).val = tuple (η a).val (η n).val (η i).val (η d).val (η b).val := by
  simp only [tupleAt,realize,ground_realize_pairAt C M]
  change (∃ p q r : T,
    (η z).val = ZFSet.pair (η a).val p.val ∧
      p.val = ZFSet.pair (η n).val q.val ∧ q.val = ZFSet.pair (η i).val r.val ∧
        r.val = ZFSet.pair (η d).val (η b).val) ↔ _
  constructor
  · rintro ⟨p,q,r,hp,hq,hr,hs⟩
    simpa only [hq,hr,hs,tuple] using hp
  · intro h
    let r : T := ⟨_,GroundOrbit.rawPair_ground C M (η d).property (η b).property⟩
    let q : T := ⟨_,GroundOrbit.rawPair_ground C M (η i).property r.property⟩
    let p : T := ⟨_,GroundOrbit.rawPair_ground C M (η n).property q.property⟩
    exact ⟨p,q,r,h,rfl,rfl,rfl⟩

def hasTupleAt {k} (p a n i d b : Fin k) : Formula k :=
  boundedEx p (tupleAt 0 a.succ n.succ i.succ d.succ b.succ)

include M in
theorem realize_hasTupleAt {k} (p a n i d b : Fin k) (η : Fin k → T) :
    realize GroundMem (hasTupleAt p a n i d b) η ↔
      tuple (η a).val (η n).val (η i).val (η d).val (η b).val ∈ (η p).val := by
  simp only [hasTupleAt,realize_boundedEx C,realize_tupleAt (M:=M)]
  change (∃ z : T, z.val ∈ (η p).val ∧
    z.val = tuple (η a).val (η n).val (η i).val (η d).val (η b).val) ↔ _
  exact ⟨fun ⟨z,hz,he⟩ => he ▸ hz,
    fun h => ⟨⟨_,C.transitive h (η p).property⟩,h,rfl⟩⟩

def keyAt {k} (A W L Bit a n i d b : Fin k) : Formula k :=
  .and (.mem a A) (.and (.mem n W) (.and (.mem b Bit)
    (.ex (.and (pairMemAt L.succ a.succ 0)
      (.and (.mem i.succ 0) (.mem d.succ 0))))))

include M in
theorem realize_keyAt {k} (A W L Bit a n i d b : Fin k) (η : Fin k → T) :
    realize GroundMem (keyAt A W L Bit a n i d b) η ↔
      (η a).val ∈ (η A).val ∧ (η n).val ∈ (η W).val ∧ (η b).val ∈ (η Bit).val ∧
      ∃ α : T, ZFSet.pair (η a).val α.val ∈ (η L).val ∧
        (η i).val ∈ α.val ∧ (η d).val ∈ α.val := by
  simp only [keyAt,realize,realize_pairMemAt C M]
  rfl

def validAt {k} (p A W L Bit : Fin k) : Formula k :=
  boundedAll p (.ex (.ex (.ex (.ex (.ex ((tupleAt 5 4 3 2 1 0).and
    (keyAt (up6 A) (up6 W) (up6 L) (up6 Bit) 4 3 2 1 0)))))))

def finiteFunctionAt {k} (p : Fin k) : Formula k :=
  Axioms.all (Axioms.all (Axioms.all (Axioms.all (Axioms.all (Axioms.all
    (Axioms.imp ((hasTupleAt (up6 p) 5 4 3 2 1).and (hasTupleAt (up6 p) 5 4 3 2 0))
      (.eq 1 0)))))))

def activeAt {k} (p a : Fin k) : Formula k := .ex (pairMemAt p.succ a.succ 0)

def supportAt {k} (p A Cutoff : Fin k) : Formula k :=
  boundedAll Cutoff (boundedEx 0 (boundedAll A.succ.succ
    (Axioms.imp ((Formula.mem 0 2).and (activeAt p.succ.succ.succ 0))
      (Axioms.disj (.mem 0 1) (.eq 0 1)))))

def coordSliceAt {k} (p a D : Fin k) : Formula k :=
  traceAt p D (.ex (pairAt 1 a.succ.succ 0))

def localSmallAt {k} (p A L : Fin k) : Formula k :=
  boundedAll A (.ex (.ex (.ex (boundedEx 2
    ((pairMemAt (up5 L) 4 3).and ((coordSliceAt (up5 p) 4 2).and
      ((arrowAt 1 2 0).and (oneToOneAt 1 2 0))))))))

def conditionAt {k} (p A W L Bit Cutoff : Fin k) : Formula k :=
  .and (validAt p A W L Bit) (.and (finiteFunctionAt p)
    (.and (supportAt p A Cutoff) (localSmallAt p A L)))

def Valid (p A W L Bit : T) : Prop :=
  ∀ z : T, z.val ∈ p.val → ∃ a n i d b : T, z.val = tuple a.val n.val i.val d.val b.val ∧
    a.val ∈ A.val ∧ n.val ∈ W.val ∧ b.val ∈ Bit.val ∧
      ∃ α : T, ZFSet.pair a.val α.val ∈ L.val ∧ i.val ∈ α.val ∧ d.val ∈ α.val

def Partial (p : T) : Prop :=
  ∀ a n i d b b' : T, tuple a.val n.val i.val d.val b.val ∈ p.val →
    tuple a.val n.val i.val d.val b'.val ∈ p.val → b = b'

def Bounded (p A Cutoff : T) : Prop :=
  ∀ δ : T, δ.val ∈ Cutoff.val → ∃ β : T, β.val ∈ δ.val ∧
    ∀ a : T, a.val ∈ A.val → a.val ∈ δ.val →
      (∃ tail : T, ZFSet.pair a.val tail.val ∈ p.val) → a.val ∈ β.val ∨ a = β

def SmallAt (p A L : T) : Prop :=
  ∀ a : T, a.val ∈ A.val → ∃ α D I β : T, β.val ∈ α.val ∧ ZFSet.pair a.val α.val ∈ L.val ∧
    (∀ z : T, z.val ∈ D.val ↔ z.val ∈ p.val ∧ ∃ tail : T, z.val = ZFSet.pair a.val tail.val) ∧
    GraphFunction I.val D.val β.val ∧
    (∀ x : T, x.val ∈ D.val → ∀ y : T, y.val ∈ D.val → ∀ z : T, z.val ∈ β.val →
      ZFSet.pair x.val z.val ∈ I.val ∧ ZFSet.pair y.val z.val ∈ I.val → x=y)

structure Condition (p A W L Bit Cutoff : T) : Prop where
  valid : Valid C p A W L Bit
  functional : Partial C p
  support : Bounded C p A Cutoff
  size : SmallAt C p A L

include M in
theorem realize_conditionAt {k} (p A W L Bit Cutoff : Fin k) (η : Fin k → T) :
    realize GroundMem (conditionAt p A W L Bit Cutoff) η ↔
      Condition C (η p) (η A) (η W) (η L) (η Bit) (η Cutoff) := by
  have hv : realize GroundMem (validAt p A W L Bit) η ↔
      Valid C (η p) (η A) (η W) (η L) (η Bit) := by
    simp only [validAt,Valid,realize_boundedAll C,realize,realize_tupleAt (M:=M),
      realize_keyAt (M:=M),up6]
    rfl
  have hf : realize GroundMem (finiteFunctionAt p) η ↔ Partial C (η p) := by
    simp only [finiteFunctionAt,Partial,Axioms.realize_all,Axioms.realize_imp,realize,
      realize_hasTupleAt (M:=M),up6]
    exact ⟨fun h a n i d b b' hb hb' => h a n i d b b' ⟨hb,hb'⟩,
      fun h a n i d b b' hb => h a n i d b b' hb.1 hb.2⟩
  have hb : realize GroundMem (supportAt p A Cutoff) η ↔ Bounded C (η p) (η A) (η Cutoff) := by
    simp only [supportAt,Bounded,activeAt,realize_boundedAll C,realize_boundedEx C,
      Axioms.realize_imp,Axioms.realize_disj,realize,realize_pairMemAt C M]
    constructor
    · intro h δ hδ
      obtain ⟨β,hβ,hh⟩ := h δ hδ
      exact ⟨β,hβ,fun a ha had hp => hh a ha ⟨had,hp⟩⟩
    · intro h δ hδ
      obtain ⟨β,hβ,hh⟩ := h δ hδ
      exact ⟨β,hβ,fun a ha hA => hh a ha hA.1 hA.2⟩
  have hs : realize GroundMem (localSmallAt p A L) η ↔ SmallAt C (η p) (η A) (η L) := by
    simp only [localSmallAt,SmallAt,coordSliceAt,realize_boundedAll C,realize_boundedEx C,
      realize_traceAt C,realize_pairMemAt C M,realize_arrowAt C M,oneToOneAt,
      Axioms.realize_imp,realize,ground_realize_pairAt C M,up5]
    rfl
  simp only [conditionAt,realize,hv,hf,hb,hs]
  exact ⟨fun ⟨a,b,c,d⟩ => ⟨a,b,c,d⟩,fun h => ⟨h.valid,h.functional,h.support,h.size⟩⟩

def poolAt {k} (Q A W L Bit Cutoff : Fin k) : Formula k :=
  Axioms.all (Axioms.equiv (.mem 0 Q.succ)
    (conditionAt 0 A.succ W.succ L.succ Bit.succ Cutoff.succ))

include M in
theorem realize_poolAt {k} (Q A W L Bit Cutoff : Fin k) (η : Fin k → T) :
    realize GroundMem (poolAt Q A W L Bit Cutoff) η ↔
      ∀ p : T, p.val ∈ (η Q).val ↔ Condition C p (η A) (η W) (η L) (η Bit) (η Cutoff) := by
  simp only [poolAt,Axioms.realize_all,Axioms.realize_equiv,realize,
    realize_conditionAt (M:=M)]
  rfl

/-- Successor bounds are below the given internal κ. No comparison of
their *ambient* cardinalities is used. -/
def BoundsWithin (A L K : T) : Prop :=
  ∀ a α : T, a.val ∈ A.val → ZFSet.pair a.val α.val ∈ L.val → α.val ⊆ K.val

include M in
theorem tuple_bound (A W K Bit : T) :
    ZFSet.prod A.val (ZFSet.prod W.val (ZFSet.prod K.val (ZFSet.prod K.val Bit.val))) ∈ C.ground :=
  prod_ground C M A.property
    (prod_ground C M W.property (prod_ground C M K.property (prod_ground C M K.property Bit.property)))

include M in
/-- Separation in the internal power of one literal tuple bound constructs
all and only the Easton condition codes the prior ground actually owns. -/
theorem exists_pool (A W L Bit Cutoff K : T) (hL : BoundsWithin C A L K) :
    ∃ Q : T, ∀ p : T, p.val ∈ Q.val ↔ Condition C p A W L Bit Cutoff := by
  obtain ⟨U,hU,hPow⟩ := internal_power_ground C M (tuple_bound C M A W K Bit)
  let bound : T := ⟨U,hU⟩
  let φ : Formula 6 := conditionAt 0 1 2 3 4 5
  obtain ⟨Q,hQ⟩ := modelSep (n:=5) C M φ ![A,W,L,Bit,Cutoff] bound
  refine ⟨Q,fun p => ?_⟩
  have h := (hQ p).trans (and_congr Iff.rfl
    (realize_conditionAt C (M:=M) 0 1 2 3 4 5 (extend p ![A,W,L,Bit,Cutoff])))
  refine h.trans ⟨And.right,fun hp => ⟨(hPow p.val).2 ⟨p.property,?_⟩,hp⟩⟩
  intro z hz
  obtain ⟨a,n,i,d,b,he,ha,hn,hb,α,hα,hi,hd⟩ := hp.valid
    ⟨z,C.transitive hz p.property⟩ hz
  have hαK := hL a α ha hα
  change z = tuple a.val n.val i.val d.val b.val at he
  rw [he]
  exact ZFSet.pair_mem_prod.2 ⟨ha,ZFSet.pair_mem_prod.2 ⟨hn,
    ZFSet.pair_mem_prod.2 ⟨hαK hi,ZFSet.pair_mem_prod.2 ⟨hαK hd,hb⟩⟩⟩⟩

#print axioms realize_conditionAt
#print axioms exists_pool
end KYGroundModel.PriorEastonConditions
