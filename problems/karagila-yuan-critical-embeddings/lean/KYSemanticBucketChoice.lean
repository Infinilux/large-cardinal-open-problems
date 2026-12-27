import KYWBaseClosure
import Mathlib.Tactic.FinCases
import KYFinalRankNoClosure

/-! The support-bucket argument after valuation. In particular no
genericity for externally specified condition/index tables is used. -/
namespace KYGroundModel.SemanticBucketChoice

open KYForcingNames
open GroundDischarge GroundHS GroundOrbit
open KaragilaYuan.InternalLos
open UniformSupportChoice.ActualNameBridge
open WBaseClosure (modelSep)
open KYFinalRank (ωSet natSet mem_ωSet natSet_inj)
open scoped Classical
universe u v

/-- An ordinal-indexed internal enumeration. It may use only a subset of
the ordinal and repeat values, but every used index has at most one value.
Both the ordinal and graph are objects of the same model. -/
structure Enumeration {P : Type u} (C : CodedGround P) (X : GroundType C) where
  order : GroundType C
  ordinal : order.val.IsOrdinal
  graph : GroundType C
  hits : ∀ y : GroundType C, y.val ∈ X.val ↔
    ∃ a : GroundType C, a.val ∈ order.val ∧ ZFSet.pair a.val y.val ∈ graph.val
  single : ∀ a y z : GroundType C, a.val ∈ order.val →
    ZFSet.pair a.val y.val ∈ graph.val → ZFSet.pair a.val z.val ∈ graph.val → y = z

/-- Exact actual evaluation of one name for the family X₀,X₁,…;
its individual ordinal enumerations need not share a support. -/
structure BucketFamily {P : Type u} (C : CodedGround P) where
  seq : GroundType C
  range : ℕ → GroundType C
  row : ∀ a : GroundType C, ∀ n,
    ZFSet.pair (natSet n) a.val ∈ seq.val ↔ a = range n
  ordered : ∀ n, Nonempty (Enumeration C (range n))

def meetsAt {n} (i j A X : Fin n) : Formula n :=
  .ex ((pairMemAt X.succ j.succ 0).and
    (.ex ((Formula.mem 0 1).and (pairMemAt A.succ.succ i.succ.succ 0))))

def missCutF : Formula 4 := .not (meetsAt 0 1 2 3)

def missOutputF : Formula 5 :=
  Formula.all ((Formula.mem 0 1).iff
    ((Formula.mem 0 5).and (.not (meetsAt 0 2 3 4))))

def entryVars : Fin 5 → Fin 6 := extend 0 (vec4 2 3 4 5)

def missEntryF : Formula 5 :=
  .ex ((pairAt 1 2 0).and (missOutputF.rename entryVars))

section Internal
variable {P : Type u} (C : CodedGround P) (M : GroundModelZF C)

include M in
theorem realize_meetsAt {n} (i j A X : Fin n) (ρ : Fin n → GroundType C) :
    realize GroundMem (meetsAt i j A X) ρ ↔
      ∃ s y : GroundType C, ZFSet.pair (ρ j).val s.val ∈ (ρ X).val ∧
        y.val ∈ s.val ∧ ZFSet.pair (ρ i).val y.val ∈ (ρ A).val := by
  simp only [meetsAt,realize,realize_pairMemAt C M]
  exact ⟨fun ⟨s,hs,y,hy,h⟩ => ⟨s,y,hs,hy,h⟩,fun ⟨s,y,hs,hy,h⟩ => ⟨s,hs,y,hy,h⟩⟩

def hit (A X : GroundType C) (i : ZFSet.{u}) : Prop :=
  ∃ y : GroundType C, y.val ∈ X.val ∧ ZFSet.pair i y.val ∈ A.val

include M in
theorem coded_miss_sequence (S : BucketFamily C) (A K Ω : GroundType C) (_hΩ : Ω.val = ωSet) :
    ∃ seq : GroundType C, ∃ F : ℕ → GroundType C,
      (∀ z, z ∈ seq.val ↔ ∃ n, ZFSet.pair (natSet n) (F n).val = z) ∧
      ∀ n z, z ∈ (F n).val ↔ z ∈ K.val ∧ ¬ hit C A (S.range n) z := by
  let j (n : ℕ) : GroundType C := ⟨natSet n,
    C.transitive (_hΩ.symm ▸ (mem_ωSet _).2 ⟨n,rfl⟩) Ω.property⟩
  let params := vec3 A S.seq K
  have hitQuery (n : ℕ) (i : GroundType C) :
      realize GroundMem (meetsAt 0 1 2 3) (vec4 i (j n) A S.seq) ↔
        hit C A (S.range n) i.val := by
    rw [realize_meetsAt C M]
    constructor
    · rintro ⟨s,y,hS,hy,hAy⟩
      exact ⟨y,((S.row s n).1 hS) ▸ hy,hAy⟩
    · rintro ⟨y,hy,hAy⟩
      exact ⟨S.range n,y,(S.row _ n).2 rfl,hy,hAy⟩
  have existsRow (n : ℕ) : ∃ d : GroundType C, ∀ s : GroundType C,
      s.val ∈ d.val ↔ s.val ∈ K.val ∧ ¬ hit C A (S.range n) s.val := by
    obtain ⟨d,hd⟩ := modelSep C M missCutF (vec3 (j n) A S.seq) K
    exact ⟨d,fun s => (hd s).trans (and_congr_right' (not_congr (hitQuery n s)))⟩
  choose F hF using existsRow
  have rowExact (n : ℕ) (z : ZFSet.{u}) :
      z ∈ (F n).val ↔ z ∈ K.val ∧ ¬ hit C A (S.range n) z := by
    constructor
    · intro hz
      exact (hF n ⟨z,C.transitive hz (F n).property⟩).1 hz
    · intro hz
      exact (hF n ⟨z,C.transitive hz.1 K.property⟩).2 hz
  have outputExact (n : ℕ) (d : GroundType C) :
      realize GroundMem missOutputF (extend d (extend (j n) params)) ↔ d = F n := by
    simp only [missOutputF,realize,realize_all,realize_iff]
    change (∀ z : GroundType C, z.val ∈ d.val ↔
      z.val ∈ K.val ∧ ¬ realize GroundMem (meetsAt 0 2 3 4)
        (extend z (extend d (extend (j n) params)))) ↔ _
    have test (z : GroundType C) :
        realize GroundMem (meetsAt 0 2 3 4) (extend z (extend d (extend (j n) params))) ↔
          hit C A (S.range n) z.val := by
      rw [realize_meetsAt C M]
      exact (realize_meetsAt C M 0 1 2 3 (vec4 z (j n) A S.seq)).symm.trans (hitQuery n z)
    constructor
    · intro h
      apply Subtype.ext
      apply ZFSet.ext
      intro z
      constructor
      · intro hz
        let a : GroundType C := ⟨z,C.transitive hz d.property⟩
        have ht := (h a).1 hz
        exact (rowExact n z).2 ⟨ht.1,fun hn => ht.2 ((test a).2 hn)⟩
      · intro hz
        have ht := (rowExact n z).1 hz
        let a : GroundType C := ⟨z,C.transitive ht.1 K.property⟩
        exact (h a).2 ⟨ht.1,fun hh => ht.2 ((test a).1 hh)⟩
    · rintro rfl z
      exact (hF n z).trans (and_congr_right' (not_congr (test z).symm))
  have entryExact (n : ℕ) (z : GroundType C) :
      realize GroundMem missEntryF (extend z (extend (j n) params)) ↔
        z.val = ZFSet.pair (natSet n) (F n).val := by
    simp only [missEntryF,realize,ground_realize_pairAt C M,realize_rename]
    have envEq (d : GroundType C) :
        (fun i => extend d (extend z (extend (j n) params)) (entryVars i)) =
          extend d (extend (j n) params) := by
      funext i
      fin_cases i <;> rfl
    simp only [envEq,outputExact]
    exact ⟨fun ⟨d,h,hd⟩ => hd ▸ h,fun h => ⟨F n,h,rfl⟩⟩
  have existsNat (i : GroundType C) (hi : i.val ∈ Ω.val) : ∃ n, i = j n := by
    rw [_hΩ,mem_ωSet] at hi
    exact hi.imp fun _ he => Subtype.ext he
  obtain ⟨seq,hseq,hSeq⟩ := replace_ground_range C M Ω missEntryF params (by
    intro i hi
    obtain ⟨n,rfl⟩ := existsNat i hi
    let p : GroundType C := ⟨_,rawPair_ground C M (j n).property (F n).property⟩
    exact ⟨p,(entryExact n p).2 rfl,fun z hz => Subtype.ext ((entryExact n z).1 hz)⟩)
  refine ⟨⟨seq,hseq⟩,F,?_,rowExact⟩
  intro z
  constructor
  · intro hz
    let zz : GroundType C := ⟨z,C.transitive hz hseq⟩
    obtain ⟨i,hi,hφ⟩ := (hSeq zz).1 hz
    obtain ⟨n,rfl⟩ := existsNat i hi
    exact ⟨n,((entryExact n zz).1 hφ).symm⟩
  · rintro ⟨n,rfl⟩
    let z : GroundType C := ⟨_,rawPair_ground C M (j n).property (F n).property⟩
    exact (hSeq z).2 ⟨j n,_hΩ.symm ▸ (mem_ωSet _).2 ⟨n,rfl⟩,(entryExact n z).2 rfl⟩

end Internal


section Selector
variable {P : Type u} (C : CodedGround P) (M : GroundModelZF C)

def hitF : Formula 3 := .ex ((Formula.mem 0 3).and (pairMemAt 2 1 0))

include M in
theorem hitF_correct (i A X : GroundType C) :
    realize GroundMem hitF (vec3 i A X) ↔ hit C A X i.val := by
  simp only [hitF,hit,realize,realize_pairMemAt C M]
  rfl

include M in
theorem coded_hit (A K X : GroundType C) :
    ∃ D : GroundType C, ∀ z, z ∈ D.val ↔ z ∈ K.val ∧ hit C A X z := by
  obtain ⟨D,hd⟩ := modelSep C M hitF (vec2 A X) K
  refine ⟨D,fun z => ?_⟩
  constructor
  · intro h
    let a : GroundType C := ⟨z,C.transitive h D.property⟩
    have ht := (hd a).1 h
    exact ⟨ht.1,(hitF_correct C M a A X).1 ht.2⟩
  · intro h
    let a : GroundType C := ⟨z,C.transitive h.1 K.property⟩
    exact (hd a).2 ⟨h.1,(hitF_correct C M a A X).2 h.2⟩

def leastAt {n} (i y A O E : Fin n) : Formula n :=
  .ex ((Formula.mem 0 O.succ).and ((pairMemAt E.succ 0 y.succ).and
    (Formula.all ((Formula.mem 0 1).imp
      (Formula.all ((pairMemAt E.succ.succ.succ 1 0).imp
        (.not (pairMemAt A.succ.succ.succ i.succ.succ.succ 0))))))))

def selectionF : Formula 4 :=
  .ex (.ex ((pairAt 2 1 0).and ((pairMemAt 3 1 0).and (leastAt 1 0 3 4 5))))

def Earliest {X : GroundType C} (A : GroundType C) (e : Enumeration C X)
    (i y : GroundType C) : Prop :=
  ∃ a : GroundType C, a.val ∈ e.order.val ∧ ZFSet.pair a.val y.val ∈ e.graph.val ∧
    ∀ b z : GroundType C, b.val ∈ a.val → ZFSet.pair b.val z.val ∈ e.graph.val →
      ZFSet.pair i.val z.val ∉ A.val

include M in
theorem realize_leastAt {n} (i y A O E : Fin n) (ρ : Fin n → GroundType C) :
    realize GroundMem (leastAt i y A O E) ρ ↔
      ∃ a : GroundType C, a.val ∈ (ρ O).val ∧ ZFSet.pair a.val (ρ y).val ∈ (ρ E).val ∧
        ∀ b z : GroundType C, b.val ∈ a.val → ZFSet.pair b.val z.val ∈ (ρ E).val →
          ZFSet.pair (ρ i).val z.val ∉ (ρ A).val := by
  simp only [leastAt,realize,realize_all,realize_imp,realize_pairMemAt C M]
  apply exists_congr
  intro a
  apply and_congr_right'
  apply and_congr_right'
  exact ⟨fun h b z hb hz => h b hb z hz,fun h b hb z hz => h b z hb hz⟩

include M in
theorem selectionF_correct {X} (A : GroundType C) (e : Enumeration C X)
    (p i y : GroundType C) (_hp : p.val = ZFSet.pair i.val y.val) :
    realize GroundMem selectionF (vec4 p A e.order e.graph) ↔
      ZFSet.pair i.val y.val ∈ A.val ∧ Earliest C A e i y := by
  simp only [selectionF,realize,ground_realize_pairAt C M,realize_pairMemAt C M]
  have test := realize_leastAt C M 1 0 3 4 5 (extend y (extend i (vec4 p A e.order e.graph)))
  constructor
  · rintro ⟨i',y',he,hr,hm⟩
    obtain ⟨hI,hY⟩ := ZFSet.pair_inj.1 (he.symm.trans _hp)
    have hi : i' = i := Subtype.ext hI
    have hy : y' = y := Subtype.ext hY
    subst i'
    subst y'
    exact ⟨hr,test.1 hm⟩
  · rintro ⟨hr,hm⟩
    exact ⟨i,y,_hp,hr,test.2 hm⟩

theorem earliest_exists {X} (A : GroundType C) (e : Enumeration C X)
    (i : GroundType C) (_h : hit C A X i.val) :
    ∃ y : GroundType C, y.val ∈ X.val ∧ ZFSet.pair i.val y.val ∈ A.val ∧ Earliest C A e i y := by
  let candidates : Set (GroundType C) :=
    {a | a.val ∈ e.order.val ∧ ∃ y : GroundType C, ZFSet.pair a.val y.val ∈ e.graph.val ∧
      ZFSet.pair i.val y.val ∈ A.val}
  have hn : candidates.Nonempty := by
    obtain ⟨y,hy,hAy⟩ := _h
    obtain ⟨a,ha,he⟩ := (e.hits y).1 hy
    exact ⟨a,ha,y,he,hAy⟩
  obtain ⟨a,⟨ha,y,hy,hr⟩,hmin⟩ := (InvImage.wf (Subtype.val : GroundType C → ZFSet.{u})
    ZFSet.mem_wf).has_min candidates hn
  refine ⟨y,(e.hits y).2 ⟨a,ha,hy⟩,hr,⟨a,ha,hy,?_⟩⟩
  intro b z hb hz hzz
  exact hmin b ⟨e.ordinal.mem_trans hb ha,z,hz,hzz⟩ hb

theorem earliest_unique {X} (A : GroundType C) (e : Enumeration C X) (i y z : GroundType C)
    (_hy : Earliest C A e i y) (_hz : Earliest C A e i z)
    (_ry : ZFSet.pair i.val y.val ∈ A.val) (_rz : ZFSet.pair i.val z.val ∈ A.val) : y = z := by
  obtain ⟨a,ha,he,hmin⟩ := _hy
  obtain ⟨b,hb,hf,hmin'⟩ := _hz
  rcases ZFSet.IsOrdinal.mem_trichotomous (e.ordinal.mem ha) (e.ordinal.mem hb) with h|h|h
  · exact (hmin' a y h he _ry).elim
  · exact e.single a y z ha he (h.symm ▸ hf)
  · exact (hmin b z h hf _rz).elim

include M in
theorem coded_selector {X : GroundType C} (A K : GroundType C) (e : Enumeration C X) :
    ∃ N : GroundType C, ∀ (i y : GroundType C), i.val ∈ K.val →
      (ZFSet.pair i.val y.val ∈ N.val ↔
        y.val ∈ X.val ∧ ZFSet.pair i.val y.val ∈ A.val ∧ Earliest C A e i y) := by
  let b : GroundType C := ⟨ZFSet.prod K.val X.val,prod_ground C M K.property X.property⟩
  obtain ⟨N,hN⟩ := modelSep C M selectionF (vec3 A e.order e.graph) b
  refine ⟨N,?_⟩
  intro i y hi
  constructor
  · intro hn
    let p : GroundType C := ⟨_,C.transitive hn N.property⟩
    obtain ⟨hp,hr⟩ := (hN p).1 hn
    exact ⟨(ZFSet.pair_mem_prod.1 hp).2,(selectionF_correct C M A e p i y rfl).1 hr⟩
  · rintro ⟨hy,ha,he⟩
    have hp : ZFSet.pair i.val y.val ∈ b.val := ZFSet.pair_mem_prod.2 ⟨hi,hy⟩
    let p : GroundType C := ⟨_,C.transitive hp b.property⟩
    exact (hN p).2 ⟨hp,(selectionF_correct C M A e p i y rfl).2 ⟨ha,he⟩⟩

end Selector


section Actual
variable {P I : Type u} {G : Type v} [Group G] [MulAction G P]
variable {V : GroundArena P} {H : ℕ → Subgroup G} {F : Set P}

local notation "W₀" => WType V (acceptable H) F
local notation "Cw" => evaluatedSetCarrier V H F

/-- Once the actual bucket graph and individual internal ordinal
enumerations are provided, the entire remaining U-choice argument is
in the same W. No custom forcing formulas or table genericity occur. -/
theorem uChoice_of_buckets
    (model : ZFSyntax.WModelOfZF (WMem (V := V) (S := acceptable H) (F := F)))
    {idx : I → ZFSet.{u}} (O : WCodeOperations V H F idx)
    (U K Ω : W₀) (_hΩ : Ω.val = ωSet)
    (idxExact : ∀ z, z ∈ K.val ↔ ∃ i, idx i = z)
    (hU : WIndexedUltra V H F idx U)
    (hCC : WCountablyComplete V H F natSet U)
    (𝒰 : InternalU (groundData O))
    (same : ∀ a : W₀, WMem a U → 𝒰.Large (fun i => idx i ∈ a.val))
    (buckets : ∀ A : W₀, (∀ i, ∃ y : W₀, ZFSet.pair (idx i) y.val ∈ A.val) →
      ∃ S : BucketFamily Cw, ∀ i, ∃ n, hit Cw A (S.range n) (idx i)) :
    UChoice 𝒰 := by
  intro R hR hTotal
  obtain ⟨A,hA⟩ := hR
  have ag (i : I) (a : W₀) : R i a ↔ ZFSet.pair (idx i) a.val ∈ A.val :=
    Iff.of_eq (congrFun (congrFun hA i) a)
  have ha : ∀ i, ∃ y : W₀, ZFSet.pair (idx i) y.val ∈ A.val := fun i =>
    (hTotal i).imp fun a => (ag i a).1
  obtain ⟨B,hB⟩ := buckets A ha
  have hg : GroundModelZF Cw := model
  obtain ⟨seq,Mis,hSeq,hMis⟩ := coded_miss_sequence Cw hg B A K Ω _hΩ
  choose Hit hHit using fun n => coded_hit Cw hg A K (B.range n)
  have decision (n : ℕ) : WMem (Hit n) U ∨ WMem (Mis n) U := by
    apply hU.decide (Hit n) (Mis n)
    · intro z hz
      exact (idxExact z).1 ((hHit n z).1 hz).1
    · intro z
      rw [hMis,← idxExact,hHit]
      tauto
  have big : ∃ n, WMem (Hit n) U := by
    by_contra hn
    have all : ∀ n, WMem (Mis n) U := fun n => (decision n).resolve_left (fun h => hn ⟨n,h⟩)
    obtain ⟨E,hEU,hE⟩ := hCC.complete seq Mis hSeq all
    have hEmpty : E.val = ∅ := by
      apply (ZFSet.eq_empty E.val).2
      intro z hz
      have hall := (hE z).1 hz
      obtain ⟨i,rfl⟩ := (idxExact z).1 ((hMis 0 z).1 (hall 0)).1
      obtain ⟨n,hn⟩ := hB i
      exact ((hMis n _).1 (hall n)).2 hn
    exact hU.proper (hEmpty ▸ hEU)
  obtain ⟨n,hn⟩ := big
  obtain ⟨e⟩ := B.ordered n
  obtain ⟨N,hN⟩ := coded_selector Cw hg A K e
  let S (i : I) := idx i ∈ (Hit n).val
  let G' (i : I) (y : W₀) := ZFSet.pair (idx i) y.val ∈ N.val
  let i' (i : I) : W₀ := ⟨idx i,transitive K.property ((idxExact _).2 ⟨i,rfl⟩)⟩
  refine ⟨S,G',⟨Hit n,rfl⟩,same (Hit n) hn,⟨N,rfl⟩,?_,?_⟩
  · intro i hsi
    have hi : (i' i).val ∈ K.val := (idxExact _).2 ⟨i,rfl⟩
    obtain ⟨y,hy,hr,hM⟩ := earliest_exists Cw A e (i' i) ((hHit n _).1 hsi).2
    refine ⟨y,(hN (i' i) y hi).2 ⟨hy,hr,hM⟩,?_⟩
    intro z hz
    obtain ⟨_,hz',hMz⟩ := (hN (i' i) z hi).1 hz
    exact earliest_unique Cw A e (i' i) z y hMz hM hz' hr
  · intro i y hy
    have hi : (i' i).val ∈ K.val := (idxExact _).2 ⟨i,rfl⟩
    obtain ⟨hx,hr,_⟩ := (hN (i' i) y hi).1 hy
    exact ⟨(hHit n _).2 ⟨hi,y,hx,hr⟩,(ag i y).2 hr⟩

end Actual

#print axioms coded_miss_sequence
#print axioms uChoice_of_buckets

end KYGroundModel.SemanticBucketChoice
