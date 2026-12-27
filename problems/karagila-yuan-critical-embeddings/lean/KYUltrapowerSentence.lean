import KYCriticalSentenceParts

/-! Literal normal-measure and bounded-ultrapower certificate predicates in
the pure set-membership language. -/

namespace KYGroundModel.UltrapowerSentence

open GroundDischarge GroundHS GroundRank CriticalSentenceParts KaragilaYuan.InternalLos
open scoped Classical
universe u

variable {P : Type u} (C : CodedGround P) (M : GroundModelZF C)

def boundedAll {n} (a : Fin n) (φ : Formula (n+1)) : Formula n :=
  Axioms.all (Axioms.imp (.mem 0 a.succ) φ)

def boundedEx {n} (a : Fin n) (φ : Formula (n+1)) : Formula n :=
  .ex (.and (.mem 0 a.succ) φ)

theorem realize_boundedAll {n} (a : Fin n) (φ : Formula (n+1))
    (ρ : Fin n → GroundType C) :
    realize GroundMem (boundedAll a φ) ρ ↔
      ∀ x : GroundType C, x.val∈(ρ a).val → realize GroundMem φ (extend x ρ) := by
  simp only [boundedAll,Axioms.realize_all,Axioms.realize_imp,realize]
  rfl

theorem realize_boundedEx {n} (a : Fin n) (φ : Formula (n+1))
    (ρ : Fin n → GroundType C) :
    realize GroundMem (boundedEx a φ) ρ ↔
      ∃ x : GroundType C, x.val∈(ρ a).val ∧ realize GroundMem φ (extend x ρ) := by
  simp only [boundedEx,realize]
  rfl

def traceAt {n} (K s : Fin n) (φ : Formula (n+1)) : Formula n :=
  Axioms.all (Axioms.equiv (.mem 0 s.succ) (.and (.mem 0 K.succ) φ))

theorem realize_traceAt {n} (K s : Fin n) (φ : Formula (n+1))
    (ρ : Fin n → GroundType C) :
    realize GroundMem (traceAt K s φ) ρ ↔
      ∀ i : GroundType C, i.val∈(ρ s).val ↔
        i.val∈(ρ K).val ∧ realize GroundMem φ (extend i ρ) := by
  simp only [traceAt,Axioms.realize_all,Axioms.realize_equiv,realize]
  rfl

def properAt {n} (K U : Fin n) : Formula n :=
  .and (.mem K U) (boundedAll U (.and (subsetAt 0 K.succ) (.not (emptyAt 0))))

def upwardAt {n} (K U : Fin n) : Formula n :=
  boundedAll U (Axioms.all (Axioms.imp (.and (subsetAt 0 K.succ.succ) (subsetAt 1 0))
    (.mem 0 U.succ.succ)))

def intersectionAt {n} (K U : Fin n) : Formula n :=
  boundedAll U (boundedAll U.succ (boundedEx U.succ.succ
    (traceAt K.succ.succ.succ 0 (.and (.mem 0 3) (.mem 0 2)))))

def complementAt {n} (K U : Fin n) : Formula n :=
  Axioms.all (Axioms.imp (subsetAt 0 K.succ)
    (Axioms.disj (.mem 0 U.succ) (boundedEx U.succ (traceAt K.succ.succ 0 (.not (.mem 0 2))))))

def coSingletonAt {n} (K U : Fin n) : Formula n :=
  boundedAll K (boundedEx U.succ (traceAt K.succ.succ 0 (.not (.eq 0 2))))

def completeAt {n} (K U : Fin n) : Formula n :=
  boundedAll K (Axioms.all (Axioms.imp (arrowAt 0 1 U.succ.succ)
    (boundedEx U.succ.succ (traceAt K.succ.succ.succ 0
      (boundedAll 3 (Axioms.all (Axioms.imp (pairMemAt 4 1 0) (.mem 2 0))))))))

def regressiveOnAt {n} (s f : Fin n) : Formula n :=
  boundedAll s (Axioms.all (Axioms.imp (pairMemAt f.succ.succ 1 0) (.mem 0 1)))

def normalAt {n} (K U : Fin n) : Formula n :=
  Axioms.all (Axioms.imp (arrowAt 0 K.succ K.succ)
    (boundedAll U.succ (Axioms.imp (regressiveOnAt 0 1)
      (boundedEx K.succ.succ (boundedEx U.succ.succ.succ
        (traceAt K.succ.succ.succ.succ 0 (pairMemAt 4 0 2)))))))

/-- All quantifiers below range over genuine admitted sets. In particular the
completeness condition quantifies over admitted families of measure members. -/
structure NormalOn (K U : GroundType C) : Prop where
  proper : K.val∈U.val ∧
    ∀ s : GroundType C, s.val∈U.val → s.val⊆K.val ∧ s.val≠∅
  upward : ∀ s : GroundType C, s.val∈U.val → ∀ t : GroundType C,
    t.val⊆K.val ∧ s.val⊆t.val → t.val∈U.val
  inter : ∀ s : GroundType C, s.val∈U.val → ∀ t : GroundType C, t.val∈U.val →
    ∃ z : GroundType C, z.val∈U.val ∧ ∀ i : GroundType C, i.val∈z.val ↔
      i.val∈K.val ∧ (i.val∈s.val ∧ i.val∈t.val)
  ultra : ∀ s : GroundType C, s.val⊆K.val → s.val∈U.val ∨
    ∃ t : GroundType C, t.val∈U.val ∧ ∀ i : GroundType C, i.val∈t.val ↔
      i.val∈K.val ∧ i.val∉s.val
  nonprincipal : ∀ j : GroundType C, j.val∈K.val →
    ∃ s : GroundType C, s.val∈U.val ∧ ∀ i : GroundType C, i.val∈s.val ↔
      i.val∈K.val ∧ i≠j
  complete : ∀ α : GroundType C, α.val∈K.val → ∀ f : GroundType C,
    GraphFunction f.val α.val U.val →
    ∃ s : GroundType C, s.val∈U.val ∧ ∀ i : GroundType C, i.val∈s.val ↔
      i.val∈K.val ∧ ∀ j : GroundType C, j.val∈α.val → ∀ t : GroundType C,
      ZFSet.pair j.val t.val∈f.val → i.val∈t.val
  normal : ∀ f : GroundType C, GraphFunction f.val K.val K.val →
    ∀ s : GroundType C, s.val∈U.val → (∀ i : GroundType C, i.val∈s.val →
      ∀ y : GroundType C, ZFSet.pair i.val y.val∈f.val → y.val∈i.val) →
    ∃ y : GroundType C, y.val∈K.val ∧ ∃ t : GroundType C, t.val∈U.val ∧
      ∀ i : GroundType C, i.val∈t.val ↔
        i.val∈K.val ∧ ZFSet.pair i.val y.val∈f.val

def normalMeasureAt {n} (K U : Fin n) : Formula n :=
  .and (properAt K U) (.and (upwardAt K U) (.and (intersectionAt K U)
    (.and (complementAt K U) (.and (coSingletonAt K U) (.and (completeAt K U) (normalAt K U))))))

include M in
theorem realize_normalMeasureAt {n} (K U : Fin n) (ρ : Fin n → GroundType C) :
    realize GroundMem (normalMeasureAt K U) ρ ↔ NormalOn C (ρ K) (ρ U) := by
  simp only [normalMeasureAt, properAt,upwardAt,intersectionAt,complementAt,coSingletonAt,
    completeAt,normalAt,regressiveOnAt, realize_boundedAll C,realize_boundedEx C,realize_traceAt C,
    realize_subsetAt C,realize_emptyAt C,realize_arrowAt C M,realize_pairMemAt C M,
    Axioms.realize_all,Axioms.realize_imp,Axioms.realize_disj,realize]
  exact ⟨fun ⟨a,b,c,d,e,f,g⟩ => ⟨a,b,c,d,e,f,g⟩,fun h =>
    ⟨h.proper,h.upward,h.inter,h.ultra,h.nonprincipal,h.complete,h.normal⟩⟩


/-- The pool contains every internally available K → t graph, and only those. -/
def poolAt {n} (K t B : Fin n) : Formula n :=
  Axioms.all (Axioms.equiv (.mem 0 B.succ) (arrowAt 0 K.succ t.succ))

include M in
theorem realize_poolAt {n} (K t B : Fin n) (ρ : Fin n → GroundType C) :
    realize GroundMem (poolAt K t B) ρ ↔ ∀ f : GroundType C,
      f.val∈(ρ B).val ↔ GraphFunction f.val (ρ K).val (ρ t).val := by
  simp only [poolAt,Axioms.realize_all,Axioms.realize_equiv,realize_arrowAt C M,realize]
  rfl

def pointAt {n} (membership : Bool) (i f g : Fin n) : Formula n :=
  .ex (.ex (.and (pairMemAt f.succ.succ i.succ.succ 1)
    (.and (pairMemAt g.succ.succ i.succ.succ 0)
      (if membership then .mem 1 0 else .eq 1 0))))

def Point (membership : Bool) (i f g : GroundType C) : Prop :=
  ∃ x y : GroundType C, ZFSet.pair i.val x.val∈f.val ∧
    ZFSet.pair i.val y.val∈g.val ∧ (if membership then x.val∈y.val else x=y)

include M in
theorem realize_pointAt {n} (membership : Bool) (i f g : Fin n)
    (ρ : Fin n → GroundType C) :
    realize GroundMem (pointAt membership i f g) ρ ↔ Point C membership (ρ i) (ρ f) (ρ g) := by
  cases membership <;> simp only [pointAt,Point, Bool.false_eq_true,ite_false,ite_true,
    realize,realize_pairMemAt C M] <;> rfl

def largeAt {n} (membership : Bool) (K U f g : Fin n) : Formula n :=
  boundedEx U (traceAt K.succ 0
    (pointAt membership 0 f.succ.succ g.succ.succ))

def LargeComparison (membership : Bool) (K U f g : GroundType C) : Prop :=
  ∃ s : GroundType C, s.val∈U.val ∧ ∀ i : GroundType C, i.val∈s.val ↔
    i.val∈K.val ∧ Point C membership i f g

include M in
theorem realize_largeAt {n} (membership : Bool) (K U f g : Fin n)
    (ρ : Fin n → GroundType C) :
    realize GroundMem (largeAt membership K U f g) ρ ↔
      LargeComparison C membership (ρ K) (ρ U) (ρ f) (ρ g) := by
  simp only [largeAt,LargeComparison,realize_boundedEx C,realize_traceAt C,realize_pointAt C M]
  rfl

def classAt {n} (K U B q f : Fin n) : Formula n :=
  Axioms.all (Axioms.equiv (.mem 0 q.succ)
    (.and (.mem 0 B.succ) (largeAt false K.succ U.succ 0 f.succ)))

def ClassOf (K U B q f : GroundType C) : Prop :=
  ∀ g : GroundType C, g.val∈q.val ↔
    g.val∈B.val ∧ LargeComparison C false K U g f

include M in
theorem realize_classAt {n} (K U B q f : Fin n) (ρ : Fin n → GroundType C) :
    realize GroundMem (classAt K U B q f) ρ ↔ ClassOf C (ρ K) (ρ U) (ρ B) (ρ q) (ρ f) := by
  simp only [classAt,ClassOf,Axioms.realize_all,Axioms.realize_equiv,realize,realize_largeAt C M]
  rfl

def quotientAt {n} (K U B Q : Fin n) : Formula n :=
  Axioms.all (Axioms.equiv (.mem 0 Q.succ)
    (boundedEx B.succ (classAt K.succ.succ U.succ.succ B.succ.succ 1 0)))

include M in
theorem realize_quotientAt {n} (K U B Q : Fin n) (ρ : Fin n → GroundType C) :
    realize GroundMem (quotientAt K U B Q) ρ ↔ ∀ q : GroundType C,
      q.val∈(ρ Q).val ↔ ∃ f : GroundType C, f.val∈(ρ B).val ∧
        ClassOf C (ρ K) (ρ U) (ρ B) q f := by
  simp only [quotientAt,Axioms.realize_all,Axioms.realize_equiv,realize_boundedEx C,
    realize_classAt C M,realize]
  rfl

def quotientRelationAt {n} (K U Q S : Fin n) : Formula n :=
  Axioms.all (Axioms.equiv (.mem 0 S.succ)
    (boundedEx Q.succ (boundedEx Q.succ.succ (.and (pairAt 2 1 0)
      (boundedEx 1 (boundedEx 1 (largeAt true K.succ.succ.succ.succ.succ
        U.succ.succ.succ.succ.succ 1 0)))))))

def QuotientRelation (K U Q S : GroundType C) : Prop :=
  ∀ p : GroundType C, p.val∈S.val ↔
    ∃ q : GroundType C, q.val∈Q.val ∧
      ∃ r : GroundType C, r.val∈Q.val ∧ p.val=ZFSet.pair q.val r.val ∧
        ∃ f : GroundType C, f.val∈q.val ∧ ∃ g : GroundType C, g.val∈r.val ∧
          LargeComparison C true K U f g

include M in
theorem realize_quotientRelationAt {n} (K U Q S : Fin n) (ρ : Fin n → GroundType C) :
    realize GroundMem (quotientRelationAt K U Q S) ρ ↔
      QuotientRelation C (ρ K) (ρ U) (ρ Q) (ρ S) := by
  simp only [quotientRelationAt,QuotientRelation,Axioms.realize_all,Axioms.realize_equiv,
    realize_boundedEx C,ground_realize_pairAt C M,realize_largeAt C M,realize]
  rfl

def ontoAt {n} (F Q T : Fin n) : Formula n :=
  boundedAll T (boundedEx Q.succ (pairMemAt F.succ.succ 0 1))

def oneToOneAt {n} (F Q T : Fin n) : Formula n :=
  boundedAll Q (boundedAll Q.succ (boundedAll T.succ.succ
    (Axioms.imp (.and (pairMemAt F.succ.succ.succ 2 0) (pairMemAt F.succ.succ.succ 1 0))
      (.eq 2 1))))

def relationIsoAt {n} (F Q T S : Fin n) : Formula n :=
  boundedAll Q (boundedAll Q.succ (boundedAll T.succ.succ (boundedAll T.succ.succ.succ
    (Axioms.imp (.and (pairMemAt F.succ.succ.succ.succ 3 1)
      (pairMemAt F.succ.succ.succ.succ 2 0))
      (Axioms.equiv (pairMemAt S.succ.succ.succ.succ 3 2) (.mem 1 0))))))

def collapseAt {n} (F Q T S : Fin n) : Formula n :=
  .and (transAt T) (.and (arrowAt F Q T)
    (.and (ontoAt F Q T) (.and (oneToOneAt F Q T) (relationIsoAt F Q T S))))

/-- Actual transitive Mostowski collapse; no well-foundedness hypothesis.
The bijection and ambient Foundation imply that property. -/
structure Collapse (F Q T S : GroundType C) : Prop where
  transitive : T.val.IsTransitive
  graph : GraphFunction F.val Q.val T.val
  onto : ∀ y : GroundType C, y.val∈T.val → ∃ a : GroundType C,
    a.val∈Q.val ∧ ZFSet.pair a.val y.val∈F.val
  oneToOne : ∀ a : GroundType C, a.val∈Q.val → ∀ b : GroundType C, b.val∈Q.val →
    ∀ y : GroundType C, y.val∈T.val →
      (ZFSet.pair a.val y.val∈F.val ∧ ZFSet.pair b.val y.val∈F.val) → a=b
  iso : ∀ a : GroundType C, a.val∈Q.val → ∀ b : GroundType C, b.val∈Q.val →
    ∀ x : GroundType C, x.val∈T.val → ∀ y : GroundType C, y.val∈T.val →
      (ZFSet.pair a.val x.val∈F.val ∧ ZFSet.pair b.val y.val∈F.val) →
      (ZFSet.pair a.val b.val∈S.val ↔ x.val∈y.val)

include M in
theorem realize_collapseAt {n} (F Q T S : Fin n) (ρ : Fin n → GroundType C) :
    realize GroundMem (collapseAt F Q T S) ρ ↔ Collapse C (ρ F) (ρ Q) (ρ T) (ρ S) := by
  simp only [collapseAt,ontoAt,oneToOneAt,relationIsoAt,realize_transAt C,
    realize_arrowAt C M,realize_boundedAll C,realize_boundedEx C,realize_pairMemAt C M,
    Axioms.realize_imp,Axioms.realize_equiv,realize]
  exact ⟨fun ⟨a,b,c,d,e⟩ => ⟨a,b,c,d,e⟩,fun h =>
    ⟨h.transitive,h.graph,h.onto,h.oneToOne,h.iso⟩⟩

/-- The image of a is the collapse value of the class containing its
literal constant graph. -/
def imageAt {n} (K Q F a b : Fin n) : Formula n :=
  boundedEx Q (.and (pairMemAt F.succ 0 b.succ)
    (boundedEx 0 (boundedAll K.succ.succ
      (pairMemAt 1 0 a.succ.succ.succ))))

def DiagonalImage (K Q F a b : GroundType C) : Prop :=
  ∃ q : GroundType C, q.val∈Q.val ∧ ZFSet.pair q.val b.val∈F.val ∧
    ∃ f : GroundType C, f.val∈q.val ∧ ∀ i : GroundType C, i.val∈K.val →
      ZFSet.pair i.val a.val∈f.val

include M in
theorem realize_imageAt {n} (K Q F a b : Fin n) (ρ : Fin n → GroundType C) :
    realize GroundMem (imageAt K Q F a b) ρ ↔ DiagonalImage C (ρ K) (ρ Q) (ρ F) (ρ a) (ρ b) := by
  simp only [imageAt,DiagonalImage,realize_boundedEx C,realize_boundedAll C,realize_pairMemAt C M,realize]
  rfl

def restrictionAt {n} (K Q F d N g : Fin n) : Formula n :=
  .and (imageAt K Q F d N) (.and (arrowAt g d N)
    (boundedAll d (boundedAll N.succ
      (Axioms.equiv (pairMemAt g.succ.succ 1 0) (imageAt K.succ.succ Q.succ.succ F.succ.succ 1 0)))))

def DiagonalRestriction (K Q F d N g : GroundType C) : Prop :=
  DiagonalImage C K Q F d N ∧ GraphFunction g.val d.val N.val ∧
    ∀ a : GroundType C, a.val∈d.val → ∀ b : GroundType C, b.val∈N.val →
      (ZFSet.pair a.val b.val∈g.val ↔ DiagonalImage C K Q F a b)

include M in
theorem realize_restrictionAt {n} (K Q F d N g : Fin n) (ρ : Fin n → GroundType C) :
    realize GroundMem (restrictionAt K Q F d N g) ρ ↔
      DiagonalRestriction C (ρ K) (ρ Q) (ρ F) (ρ d) (ρ N) (ρ g) := by
  simp only [restrictionAt,DiagonalRestriction,realize_boundedAll C,realize_imageAt C M,
    realize_arrowAt C M,realize_pairMemAt C M,Axioms.realize_equiv,realize]
  rfl

def boundedUltrapowerAt {n} (K U t B Q S F T d N g : Fin n) : Formula n :=
  .and (transAt t) (.and (.mem d t) (.and (poolAt K t B) (.and (quotientAt K U B Q)
    (.and (quotientRelationAt K U Q S) (.and (collapseAt F Q T S) (restrictionAt K Q F d N g))))))

structure BoundedUltrapower (K U t B Q S F T d N g : GroundType C) : Prop where
  carrier_trans : t.val.IsTransitive
  domain_in_carrier : d.val∈t.val
  pool : ∀ f : GroundType C, f.val∈B.val ↔ GraphFunction f.val K.val t.val
  quotient : ∀ q : GroundType C, q.val∈Q.val ↔ ∃ f : GroundType C, f.val∈B.val ∧
    ClassOf C K U B q f
  relation : QuotientRelation C K U Q S
  collapse : Collapse C F Q T S
  diagonal : DiagonalRestriction C K Q F d N g

include M in
theorem realize_boundedUltrapowerAt {n} (K U t B Q S F T d N g : Fin n)
    (ρ : Fin n → GroundType C) :
    realize GroundMem (boundedUltrapowerAt K U t B Q S F T d N g) ρ ↔
      BoundedUltrapower C (ρ K) (ρ U) (ρ t) (ρ B) (ρ Q) (ρ S) (ρ F) (ρ T) (ρ d) (ρ N) (ρ g) := by
  simp only [boundedUltrapowerAt,realize_transAt C,realize_poolAt C M,realize_quotientAt C M,
    realize_quotientRelationAt C M,realize_collapseAt C M,realize_restrictionAt C M,realize]
  exact ⟨fun ⟨a,b,c,d,e,f,g⟩ => ⟨a,b,c,d,e,f,g⟩,fun h =>
    ⟨h.carrier_trans,h.domain_in_carrier,h.pool,h.quotient,h.relation,h.collapse,h.diagonal⟩⟩

def seven {n} (i : Fin n) : Fin (n+7) := i.succ.succ.succ.succ.succ.succ.succ

def existsBoundedUltrapowerAt {n} (K d N g : Fin n) : Formula n :=
  .ex (.ex (.ex (.ex (.ex (.ex (.ex
    (.and (normalMeasureAt (seven K) 6)
      (boundedUltrapowerAt (seven K) 6 5 4 3 2 1 0 (seven d) (seven N) (seven g)))))))))

include M in
theorem realize_existsBoundedUltrapowerAt {n} (K d N g : Fin n)
    (ρ : Fin n → GroundType C) :
    realize GroundMem (existsBoundedUltrapowerAt K d N g) ρ ↔
      ∃ U t B Q S F T : GroundType C, NormalOn C (ρ K) U ∧
        BoundedUltrapower C (ρ K) U t B Q S F T (ρ d) (ρ N) (ρ g) := by
  simp only [existsBoundedUltrapowerAt,realize_boundedUltrapowerAt C M,realize_normalMeasureAt C M,realize]
  rfl

/-- Positive witness kernel with genuine normal measure, not an arbitrary
rank-critical elementary graph. For the complete target sentence one
separately conjoins the certified full-elementarity predicate. -/
def positiveKernelAt {n} (κ d N g ω : Fin n) : Formula n :=
  .and (omegaAt ω) (.and (ordinalAt κ) (.and (.mem ω κ)
    (.and (rankDomainAt d κ) (.and (transAt N) (.and (criticalMovementAt κ g)
      (existsBoundedUltrapowerAt κ d N g))))))

include M in
theorem realize_positiveKernelAt {n} (κ d N g ω : Fin n) (ρ : Fin n → GroundType C) :
    realize GroundMem (positiveKernelAt κ d N g ω) ρ ↔
      (ρ ω).val=Ordinal.omega0.{u}.toZFSet ∧ (ρ κ).val.IsOrdinal ∧
      (ρ ω).val∈(ρ κ).val ∧
      (∀ x : GroundType C, x.val∈(ρ d).val ↔ x.val.rank≤(ρ κ).val.rank) ∧
      (ρ N).val.IsTransitive ∧
      ((∀ x∈(ρ κ).val, ZFSet.pair x x∈(ρ g).val) ∧
        ∃ η : GroundType C, η.val.IsOrdinal ∧ (ρ κ).val∈η.val ∧
          ZFSet.pair (ρ κ).val η.val∈(ρ g).val) ∧
      ∃ U t B Q S F T : GroundType C, NormalOn C (ρ κ) U ∧
        BoundedUltrapower C (ρ κ) U t B Q S F T (ρ d) (ρ N) (ρ g) := by
  simp only [positiveKernelAt,realize_omegaAt C M,realize_ordinalAt C,realize_transAt C,
    realize_criticalMovementAt C M,realize_existsBoundedUltrapowerAt C M,realize]
  exact and_congr_right' (and_congr_right (fun ho =>
    and_congr_right' ((realize_rankDomainAt C M d κ ρ ho).and Iff.rfl)))


include M in
/-- The equivalence class of every admitted graph is itself admitted by
one Separation instance. Thus a quotient certificate cannot omit a
representative simply by omitting its class object. -/
theorem exists_class (K U B f : GroundType C) :
    ∃ q : GroundType C, ClassOf C K U B q f := by
  let pred (z : ZFSet.{u}) := ∃ g : GroundType C, g.val=z ∧ LargeComparison C false K U g f
  let ρ : Fin 3 → GroundType C := vec3 K U f
  have hg := sep_ground_of_definable C M B.property (R:=pred)
    ⟨3,largeAt false 1 2 0 3,ρ,?_⟩
  · refine ⟨⟨_,hg⟩,?_⟩
    intro g
    rw [ZFSet.mem_sep]
    constructor
    · rintro ⟨hb,h,he,hc⟩
      exact ⟨hb,(Subtype.ext he : h=g) ▸ hc⟩
    · rintro ⟨hb,hc⟩
      exact ⟨hb,g,rfl,hc⟩
  · intro z hz
    rw [realize_largeAt C M]
    change pred z.val ↔ LargeComparison C false K U z f
    exact ⟨fun ⟨g,he,h⟩ => (Subtype.ext he : g=z) ▸ h,fun h => ⟨z,rfl,h⟩⟩

include M in
theorem exists_unique_quotient_class {K U t B Q S F T d N g : GroundType C}
    (h : BoundedUltrapower C K U t B Q S F T d N g)
    (f : GroundType C) (hf : f.val∈B.val) :
    ∃! q : GroundType C, q.val∈Q.val ∧ ClassOf C K U B q f := by
  obtain ⟨q,hq⟩ := exists_class C M K U B f
  refine ⟨q,⟨(h.quotient q).mpr ⟨f,hf,hq⟩,hq⟩,?_⟩
  rintro r ⟨_,hr⟩
  apply Subtype.ext
  ext z
  constructor
  · intro hz
    let z' : GroundType C := ⟨z,C.transitive hz r.property⟩
    exact (hq z').mpr ((hr z').mp hz)
  · intro hz
    let z' : GroundType C := ⟨z,C.transitive hz q.property⟩
    exact (hr z').mpr ((hq z').mp hz)

/-- Foundation gives external well-foundedness of a checked bounded
quotient's relation; no ambient generic extension or WF premise occurs. -/
theorem collapse_wellFounded {F Q T S : GroundType C} (h : Collapse C F Q T S) :
    WellFounded (fun (a b : {q : GroundType C // q.val∈Q.val}) =>
      ZFSet.pair a.val.val b.val.val∈S.val) := by
  choose image mem graph using fun (a : {q : GroundType C // q.val∈Q.val}) =>
    h.graph.total a.val.val a.property
  let im (a : {q : GroundType C // q.val∈Q.val}) : GroundType C :=
    ⟨image a,C.transitive (mem a) T.property⟩
  apply Subrelation.wf (r := InvImage (fun a b : ZFSet.{u} => a∈b) image) ?_
    (InvImage.wf image ZFSet.mem_wf)
  intro a b hab
  exact (h.iso a.val a.property b.val b.property (im a) (mem a) (im b) (mem b)
    ⟨graph a,graph b⟩).mp hab

theorem diagonal_target_member_of_collapse {K U t B Q S F T d N g : GroundType C}
    (h : BoundedUltrapower C K U t B Q S F T d N g) :
    N.val∈T.val := by
  obtain ⟨q,hq,hpair,_⟩ := h.diagonal.1
  obtain ⟨x,hx,hxy⟩ := h.collapse.graph.total q.val hq
  have he := h.collapse.graph.single _ _ _ hpair hxy
  exact he.symm ▸ hx

#print axioms KYGroundModel.UltrapowerSentence.realize_normalMeasureAt
#print axioms KYGroundModel.UltrapowerSentence.realize_boundedUltrapowerAt
#print axioms KYGroundModel.UltrapowerSentence.realize_positiveKernelAt

end KYGroundModel.UltrapowerSentence
