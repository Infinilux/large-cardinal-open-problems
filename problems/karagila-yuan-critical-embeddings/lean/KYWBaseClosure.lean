import KYGroundRankedCollection
import KYWCodeOperations
import KYActualPositive

set_option maxHeartbeats 200000
set_option Elab.async false

/-! Every value in the Łoś separation/collection clauses is an actual
Kuratowski graph lookup in the same W. The translation below preserves
first-order definability even when the formula has nested quantifiers. -/
namespace KYGroundModel.WBaseClosure

open KaragilaYuan.InternalLos
open GroundDischarge GroundHS GroundCollection
open KYForcingNames UniformSupportChoice.ActualNameBridge
open scoped Classical

universe u v

inductive Source (n : ℕ)
  | direct (x : Fin n)
  | apply (i graph : Fin n)

def Source.up : Source n → Source (n+1)
  | .direct x => .direct x.succ
  | .apply i g => .apply i.succ g.succ

def Source.query (s : Source n) (y : Fin n) : Formula n :=
  match s with
  | .direct x => .eq y x
  | .apply i g => pairMemAt g i y

def substitute : Formula n → (Fin n → Source m) → Formula m
  | .eq i j, ν => .ex (.ex (((ν i).up.up.query 1).and (((ν j).up.up.query 0).and (.eq 1 0))))
  | .mem i j, ν => .ex (.ex (((ν i).up.up.query 1).and (((ν j).up.up.query 0).and (.mem 1 0))))
  | .not φ, ν => .not (substitute φ ν)
  | .and φ ψ, ν => .and (substitute φ ν) (substitute ψ ν)
  | .ex φ, ν => .ex (substitute φ (Fin.cons (.direct 0) (fun i => (ν i).up)))

section Compiler
variable {P : Type u} (C : CodedGround P) (M : GroundModelZF C)

def Reads (C : CodedGround P) {n} (s : Source n) (η : Fin n → GroundType C)
    (y : GroundType C) : Prop :=
  match s with
  | .direct i => y = η i
  | .apply i g => ZFSet.pair (η i).val y.val ∈ (η g).val

include M in
theorem realize_query_old {n} (s : Source n) (y a : GroundType C)
    (η : Fin n → GroundType C) :
    realize GroundMem (s.up.up.query 1) (extend a (extend y η)) ↔ Reads C s η y := by
  cases s <;> simp only [Reads,Source.up,Source.query,realize,realize_pairMemAt C M] <;> rfl

include M in
theorem realize_query_new {n} (s : Source n) (y a : GroundType C)
    (η : Fin n → GroundType C) :
    realize GroundMem (s.up.up.query 0) (extend a (extend y η)) ↔ Reads C s η a := by
  cases s <;> simp only [Reads,Source.up,Source.query,realize,realize_pairMemAt C M] <;> rfl

include M in
theorem substitute_correct {n m} (φ : Formula n) (ν : Fin n → Source m)
    (η : Fin m → GroundType C) (ρ : Fin n → GroundType C)
    (_hr : ∀ i y, Reads C (ν i) η y ↔ y = ρ i) :
    realize GroundMem (substitute φ ν) η ↔ realize GroundMem φ ρ := by
  induction φ generalizing m with
  | eq i j =>
    simp only [substitute,realize,realize_query_old C M,realize_query_new C M]
    change (∃ a b : GroundType C, Reads C (ν i) η a ∧ Reads C (ν j) η b ∧ a = b) ↔ _
    simp only [_hr]
    exact ⟨fun ⟨a,b,ha,hb,h⟩ => ha ▸ hb ▸ h,fun h => ⟨_,_,rfl,rfl,h⟩⟩
  | mem i j =>
    simp only [substitute,realize,realize_query_old C M,realize_query_new C M]
    change (∃ a b : GroundType C, Reads C (ν i) η a ∧ Reads C (ν j) η b ∧ GroundMem a b) ↔ _
    simp only [_hr]
    exact ⟨fun ⟨a,b,ha,hb,h⟩ => ha ▸ hb ▸ h,fun h => ⟨_,_,rfl,rfl,h⟩⟩
  | not φ ih => exact not_congr (ih ν η ρ _hr)
  | and φ ψ ihφ ihψ => exact (ihφ ν η ρ _hr).and (ihψ ν η ρ _hr)
  | ex φ ih =>
    simp only [substitute,realize]
    apply exists_congr
    intro a
    apply ih
    intro i y
    refine Fin.cases Iff.rfl (fun j => ?_) i
    have he (s : Source m) : Reads C s.up (extend a η) y ↔ Reads C s η y := by
      cases s <;> rfl
    exact (he (ν j)).trans (_hr j y)

include M in
theorem modelSep {n} (φ : Formula (n+1)) (ρ : Fin n → GroundType C) (a : GroundType C) :
    ∃ b : GroundType C, ∀ z : GroundType C,
      GroundMem z b ↔ GroundMem z a ∧ realize GroundMem φ (extend z ρ) :=
  (ZFSyntax.realize_axSeparation GroundMem φ ρ).1
    ((ZFSyntax.realize_allClose GroundMem _).1 (M _ (.separation φ)) ρ) a

end Compiler


section Formulas
variable {P : Type u} (C : CodedGround P) (M : GroundModelZF C)

def traceAt {n m} (φ : Formula n) (a : Fin m) (gs : Fin n → Fin m) : Formula m :=
  substitute φ (fun i => Source.apply a (gs i))

def witnessAt {n m} (φ : Formula (n+1)) (a y : Fin m)
    (gs : Fin n → Fin m) : Formula m :=
  substitute φ (Fin.cons (.direct y) (fun i => Source.apply a (gs i)))

def traceF (φ : Formula n) : Formula (n+1) :=
  traceAt φ 0 Fin.succ

def witnessF (φ : Formula (n+1)) : Formula (n+2) :=
  witnessAt φ 1 0 (fun j => j.succ.succ)

def familyF (φ : Formula (n+1)) : Formula (n+2) :=
  .ex (.ex ((pairAt 2 1 0).and
    (Axioms.disj (witnessAt φ 1 0 (fun j => j.succ.succ.succ.succ))
      ((Formula.not (traceAt (.ex φ) 1 (fun j => j.succ.succ.succ.succ))).and (.eq 0 3)))))

include M in
theorem traceAt_correct {n m} (φ : Formula n) (a : Fin m) (gs : Fin n → Fin m)
    (η : Fin m → GroundType C) (vs : Fin n → GroundType C)
    (_graphSpec : ∀ i y, ZFSet.pair (η a).val y.val ∈ (η (gs i)).val ↔ y = vs i) :
    realize GroundMem (traceAt φ a gs) η ↔ realize GroundMem φ vs :=
  substitute_correct C M φ _ η vs _graphSpec

include M in
theorem witnessAt_correct {n m} (φ : Formula (n+1)) (a y : Fin m) (gs : Fin n → Fin m)
    (η : Fin m → GroundType C) (vs : Fin n → GroundType C)
    (_graphSpec : ∀ i z, ZFSet.pair (η a).val z.val ∈ (η (gs i)).val ↔ z = vs i) :
    realize GroundMem (witnessAt φ a y gs) η ↔ realize GroundMem φ (extend (η y) vs) := by
  apply substitute_correct C M
  intro i w
  exact Fin.cases Iff.rfl (fun j => _graphSpec j w) i

include M in
theorem realize_familyF {n} (φ : Formula (n+1)) (z a b default : GroundType C)
    (gs vs : Fin n → GroundType C) (_hp : z.val = ZFSet.pair a.val b.val)
    (_graphSpec : ∀ i y, ZFSet.pair a.val y.val ∈ (gs i).val ↔ y = vs i) :
    realize GroundMem (familyF φ) (extend z (extend default gs)) ↔
      realize GroundMem φ (extend b vs) ∨
        (¬ realize GroundMem (.ex φ) vs) ∧ b = default := by
  let η := extend b (extend a (extend z (extend default gs)))
  have hw := witnessAt_correct C M φ 1 0 (fun j => j.succ.succ.succ.succ) η vs _graphSpec
  have he := traceAt_correct C M (.ex φ) 1 (fun j => j.succ.succ.succ.succ) η vs _graphSpec
  simp only [familyF,realize,Axioms.realize_disj,ground_realize_pairAt C M]
  constructor
  · rintro ⟨a',b',hPair,h⟩
    have hEq := ZFSet.pair_inj.1 (hPair.symm.trans _hp)
    have ha : a' = a := Subtype.ext hEq.1
    have hb : b' = b := Subtype.ext hEq.2
    subst a'
    subst b'
    exact (or_congr hw ((not_congr he).and Iff.rfl)).1 h
  · intro h
    exact ⟨a,b,_hp,(or_congr hw ((not_congr he).and Iff.rfl)).2 h⟩

end Formulas


section Actual
variable {P I : Type u} {G : Type v} [Group G] [MulAction G P]
variable (V : GroundArena P) (H : ℕ → Subgroup G) (F : Set P)

local notation "W₀" => WType V (acceptable H) F
local notation "Cg" => evaluatedSetCarrier V H F

variable (model : ZFSyntax.WModelOfZF (WMem (V:=V) (S:=acceptable H) (F:=F)))
variable (idx : I → ZFSet.{u}) (K : WType V (acceptable H) F) (hidx : ∀ i, idx i ∈ K.val)
variable (O : WCodeOperations V H F idx)

local notation "D" => groundData O

def sourceIndex (i : I) : W₀ := ⟨idx i, transitive K.property (hidx i)⟩

theorem graph_reads {n} (env : Fin n → IFun D) :
    ∃ gs : Fin n → W₀, ∀ j i (y : W₀),
      ZFSet.pair (idx i) y.val ∈ (gs j).val ↔ y = (env j).val i := by
  choose gs hg using fun j => (env j).property
  refine ⟨gs,fun j i y => ?_⟩
  exact (Iff.of_eq (congrFun (congrFun (hg j) i) y)).symm

include model K hidx in
theorem separation_of_modelOfZF {n} (φ : Formula n) (env : Fin n → IFun D) :
    WSetCode V H F idx (evSet WMem φ env) := by
  let C := Cg
  have hG : GroundModelZF C := model
  obtain ⟨gs,hgs⟩ := graph_reads V H F idx O env
  obtain ⟨A,hA⟩ := modelSep (n := n) C hG (traceF φ) gs K
  refine ⟨A,?_⟩
  funext i
  apply propext
  let a : W₀ := ⟨idx i,transitive K.property (hidx i)⟩
  have h := traceAt_correct C hG φ 0 Fin.succ (extend a gs) (atIndex env i)
    (fun j y => hgs j i y)
  exact ⟨fun hp => (hA a).2 ⟨hidx i,h.2 hp⟩,fun ha => h.1 ((hA a).1 ha).2⟩

include model K hidx in
theorem collection_of_modelOfZF {n} (φ : Formula (n+1)) (env : Fin n → IFun D) :
    ∃ R : I → W₀ → Prop, WGraphCode V H F idx R ∧
      (∀ i, ∃ x, R i x) ∧
      ∀ i x, R i x → evSet WMem (.ex φ) env i → realize WMem φ (extend x (atIndex env i)) := by
  let C := Cg
  have hG : GroundModelZF C := model
  obtain ⟨gs,hgs⟩ := graph_reads V H F idx O env
  let a₀ : W₀ := ⟨∅,empty_ground C hG⟩
  obtain ⟨B,hB⟩ := ranked_collection C hG (witnessF φ) gs K
  have hBplus : ZFSet.sUnion ({B.val,{a₀.val}} : ZFSet.{u}) ∈ C.ground :=
    sUnion_ground C hG (pair_ground C hG B.property (singleton_ground C hG a₀.property))
  let Bplus : W₀ := ⟨_,hBplus⟩
  have hVa : a₀.val ∈ Bplus.val := by
    change a₀.val ∈ ZFSet.sUnion ({B.val,{a₀.val}} : ZFSet.{u})
    exact ZFSet.mem_sUnion.2 ⟨{a₀.val},ZFSet.mem_pair.2 (.inr rfl),ZFSet.mem_singleton.2 rfl⟩
  have hVB (x : W₀) (hx : x.val ∈ B.val) : x.val ∈ Bplus.val := by
    change x.val ∈ ZFSet.sUnion ({B.val,{a₀.val}} : ZFSet.{u})
    exact ZFSet.mem_sUnion.2 ⟨B.val,ZFSet.mem_pair.2 (.inl rfl),hx⟩
  let bound : W₀ := ⟨ZFSet.prod K.val Bplus.val,prod_ground C hG K.property Bplus.property⟩
  let props : Fin (n+1) → GroundType C := extend a₀ gs
  obtain ⟨L,hL⟩ := modelSep (n := n+1) C hG (familyF φ) props bound
  have hExact (p : W₀) : p.val ∈ L.val ↔ p.val ∈ ZFSet.prod K.val Bplus.val ∧
    realize (GroundMem (C := C)) (familyF φ) (extend p props) := hL p
  let R (i : I) (y : W₀) := ZFSet.pair (idx i) y.val ∈ L.val
  have read (i : I) (y : W₀) :
      R i y ↔ y.val ∈ Bplus.val ∧
        (realize WMem φ (extend y (atIndex env i)) ∨
          (¬ evSet WMem (.ex φ) env i) ∧ y = a₀) := by
    let a : W₀ := ⟨idx i,transitive K.property (hidx i)⟩
    constructor
    · intro h
      let p : W₀ := ⟨_,transitive L.property h⟩
      obtain ⟨hbound,hprop⟩ := (hExact p).1 h
      exact ⟨(ZFSet.pair_mem_prod.1 hbound).2,
        (realize_familyF C hG φ p a y a₀ gs (atIndex env i) rfl (fun j z => hgs j i z)).1 hprop⟩
    · rintro ⟨hy,h⟩
      have hp : ZFSet.pair (idx i) y.val ∈ bound.val := ZFSet.pair_mem_prod.2 ⟨hidx i,hy⟩
      let p : W₀ := ⟨_,transitive bound.property hp⟩
      exact (hExact p).2 ⟨hp,(realize_familyF C hG φ p a y a₀ gs (atIndex env i) rfl
        (fun j z => hgs j i z)).2 h⟩
  refine ⟨R,⟨L,rfl⟩,?_,?_⟩
  · intro i
    let a : W₀ := ⟨idx i,transitive K.property (hidx i)⟩
    by_cases hx : evSet WMem (.ex φ) env i
    · change (∃ y : W₀, realize WMem φ (extend y (atIndex env i))) at hx
      have hcorrect (y : W₀) :
          realize (GroundMem (C := C)) (witnessF φ) (extend y (extend a gs)) ↔
          realize WMem φ (extend y (atIndex env i)) :=
        witnessAt_correct C hG φ 1 0 (fun j => j.succ.succ) (extend y (extend a gs))
          (atIndex env i) (fun j z => hgs j i z)
      obtain ⟨y,hy,hs⟩ := hB a (hidx i) (hx.imp fun y hy => (hcorrect y).2 hy)
      exact ⟨y,(read i y).2 ⟨hVB y hy,.inl ((hcorrect y).1 hs)⟩⟩
    · exact ⟨a₀,(read i a₀).2 ⟨hVa,.inr ⟨hx,rfl⟩⟩⟩
  · intro i y hy hi
    rcases ((read i y).1 hy).2 with h|⟨hn,_⟩
    · exact h
    · exact (hn hi).elim


include model K hidx in
/-- The actual W supplies both base clauses of the internal Łoś theorem. -/
theorem baseClosure_of_modelOfZF : BaseClosure D WMem :=
  ⟨separation_of_modelOfZF V H F model idx K hidx O,
    collection_of_modelOfZF V H F model idx K hidx O⟩

end Actual

#print axioms baseClosure_of_modelOfZF
end KYGroundModel.WBaseClosure
