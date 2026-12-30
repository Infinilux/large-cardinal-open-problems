import KYPortableOwnedTailGeneric
import KYSyntacticOwnedInjection
import KYPortableMeasureWF

/-! Model-owned short recursion with labelled records.  Closure is applied
to the actual projected tail graph, not to a graph of head/value records. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalZF.Palette
open InternalLos KYGroundModel ZFSyntax GroundHS GroundDischarge InternalSeed
open KYGroundModel.UltrapowerSentence (boundedAll)
open KYGroundModel.PortableMeasure (NamedChoice LeastNamed)
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 1750000
universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)
local notation "E" => InternalSeed.Edge R M

theorem history_edge_typed {F D B i q : A} (hF : FunctionCode R M F D B)
    (he : E F i q) : R i D ∧ R q B := by
  obtain ⟨j,r,hj,hr,eq⟩ := hF.entries _ he
  obtain ⟨rfl,rfl⟩ := pair_inj R M eq
  exact ⟨hj,hr⟩

def First (q t : A) : Prop := ∃ x, q=pair R M t x

def firstAt {n} (q t : Fin n) : Formula n := .ex (pairAt q.succ t.succ 0)

theorem realize_firstAt {n} (q t : Fin n) (ρ : Fin n → A) :
    realize R (firstAt q t) ρ ↔ First R M (ρ q) (ρ t) := by
  simp only [firstAt,First,realize,realize_pairAt_any R M]
  rfl

theorem first_single {q t s : A} (h : First R M q t) (h' : First R M q s) : t=s := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := h'
  exact (pair_inj R M (ha.symm.trans hb)).1

theorem exists_first_graph {D T X F : A}
    (hF : FunctionCode R M F D (product R M T X)) :
    ∃ G, FunctionCode R M G D T ∧ ∀ i t, E G i t ↔ ∃ q, E F i q ∧ First R M q t := by
  let P (i t : A) := ∃ q, E F i q ∧ First R M q t
  let ψ : Def R (fun w => ∃ i t, w=pair R M i t ∧ P i t) := by
    refine ⟨1,.ex (.ex ((pairAt 2 1 0).and
      (.ex ((pairMemAt 4 2 0).and (firstAt 0 1))))),![F],fun w => ?_⟩
    simp only [realize,realize_pairAt_any R M,realize_pairMemAt_any R M,
      realize_firstAt R M,P,InternalSeed.Edge]
    rfl
  obtain ⟨G,hG,hEntries⟩ := owned_graph_trace R M D T P ψ
  have hRead (i t : A) : E G i t ↔ P i t := by
    refine (hG i t).trans ⟨fun h => h.2.2,?_⟩
    rintro ⟨q,hq,ht⟩
    obtain ⟨j,r,hj,hr,eq⟩ := hF.entries _ hq
    obtain ⟨rfl,rfl⟩ := pair_inj R M eq
    obtain ⟨s,x,hs,_,e⟩ := (mem_product R M T X q).1 hr
    exact ⟨hj,first_single R M ⟨x,e⟩ ht ▸ hs,q,hq,ht⟩
  refine ⟨G,⟨?_,hEntries,?_⟩,hRead⟩
  · intro i hi
    obtain ⟨q,hq,he⟩ := hF.total i hi
    obtain ⟨t,x,ht,_,e⟩ := (mem_product R M T X q).1 hq
    exact ⟨t,ht,(hRead i t).2 ⟨q,he,x,e⟩⟩
  · intro i t s ht hs
    obtain ⟨q,hq,e⟩ := (hRead i t).1 ht
    obtain ⟨r,hr,e'⟩ := (hRead i s).1 hs
    exact first_single R M e ((hF.single _ _ _ hq hr).symm ▸ e')

def Good {n} (χ : Formula (n+2)) (ρ : Fin n → A) (B a i H q : A) : Prop :=
  R q B ∧ ∃ t, First R M q t ∧ sub R a t ∧
    (∀ j r s, E H j r → First R M r s → sub R s t) ∧
    BinaryDecision R χ ρ i q

def allFirstBelowAt {n} (H t : Fin n) : Formula n :=
  Axioms.all (Axioms.all (Axioms.all (Axioms.imp
    ((pairMemAt H.succ.succ.succ 2 1).and (firstAt 1 0))
    (subAt 0 t.succ.succ.succ))))

theorem realize_allFirstBelowAt {n} (H t : Fin n) (ρ : Fin n → A) :
    realize R (allFirstBelowAt H t) ρ ↔
      ∀ j r s, E (ρ H) j r → First R M r s → sub R s (ρ t) := by
  simp only [allFirstBelowAt,Axioms.realize_all,Axioms.realize_imp,realize,
    realize_pairMemAt_any R M,realize_firstAt R M,realize_subAt R,InternalSeed.Edge]
  exact ⟨fun h j r s a b => h j r s ⟨a,b⟩,fun h j r s a => h j r s a.1 a.2⟩

def goodAt {n m} (χ : Formula (n+2)) (q i H B a : Fin m)
    (xs : Fin n → Fin m) : Formula m :=
  (Formula.mem q B).and (.ex ((firstAt q.succ 0).and
    ((subAt a.succ 0).and ((allFirstBelowAt H.succ 0).and
      (binaryDecisionAt χ q.succ i.succ (fun j => (xs j).succ))))))

theorem realize_goodAt {n m} (χ : Formula (n+2)) (q i H B a : Fin m)
    (xs : Fin n → Fin m) (ρ : Fin m → A) :
    realize R (goodAt χ q i H B a xs) ρ ↔
      Good R M χ (ρ ∘ xs) (ρ B) (ρ a) (ρ i) (ρ H) (ρ q) := by
  simp only [goodAt,Good,realize,realize_firstAt R M,realize_subAt R,
    realize_allFirstBelowAt R M,realize_binaryDecisionAt R]
  rfl

def Least {n} (χ : Formula (n+2)) (ρ : Fin n → A) (B a W i H q : A) : Prop :=
  Good R M χ ρ B a i H q ∧ ∀ r, Good R M χ ρ B a i H r → r=q ∨ E W q r

def leastAt {n m} (χ : Formula (n+2)) (q i H B a W : Fin m)
    (xs : Fin n → Fin m) : Formula m :=
  (goodAt χ q i H B a xs).and
    (Axioms.all (Axioms.imp
      (goodAt χ 0 i.succ H.succ B.succ a.succ (fun j => (xs j).succ))
      (Axioms.disj (.eq 0 q.succ) (pairMemAt W.succ q.succ 0))))

theorem realize_leastAt {n m} (χ : Formula (n+2)) (q i H B a W : Fin m)
    (xs : Fin n → Fin m) (ρ : Fin m → A) :
    realize R (leastAt χ q i H B a W xs) ρ ↔
      Least R M χ (ρ ∘ xs) (ρ B) (ρ a) (ρ W) (ρ i) (ρ H) (ρ q) := by
  simp only [leastAt,Least,realize,Axioms.realize_all,Axioms.realize_imp,Axioms.realize_disj,
    realize_goodAt R M,realize_pairMemAt_any R M,InternalSeed.Edge]
  rfl

private def goodDef {n} (χ : Formula (n+2)) (ρ : Fin n → A) (B a i H : A) :
    Def R (Good R M χ ρ B a i H) :=
  ⟨n+4,goodAt χ 0 1 2 3 4 (fun j => j.succ.succ.succ.succ.succ),
    extend i (extend H (extend B (extend a ρ))),fun q =>
      realize_goodAt R M χ 0 1 2 3 4 (fun j => j.succ.succ.succ.succ.succ)
        (extend q (extend i (extend H (extend B (extend a ρ)))))⟩

theorem least_exists_unique {n} (χ : Formula (n+2)) (ρ : Fin n → A)
    {B a W i H : A}
    (hW : ∀ X, sub R X B → (∃ x, R x X) → ∃! x, LeastNamed R M X W x)
    (h : ∃ q, Good R M χ ρ B a i H q) :
    ∃! q, Least R M χ ρ B a W i H q := by
  let C := sep R M B (goodDef R M χ ρ B a i H)
  have hc (r : A) : R r C ↔ Good R M χ ρ B a i H r :=
    (mem_sep R M _ _ r).trans ⟨And.right,fun h => ⟨h.1,h⟩⟩
  obtain ⟨q,hq,hUn⟩ := hW C (fun r hr => ((hc r).1 hr).1)
    (by obtain ⟨x,hx⟩ := h; exact ⟨x,(hc x).2 hx⟩)
  exact ⟨q,⟨(hc _).1 hq.1,fun r hr => hq.2 r ((hc _).2 hr)⟩,
    fun r hr => hUn r ⟨(hc r).2 hr.1,fun s hs => hr.2 s ((hc s).1 hs)⟩⟩

private theorem history_read {n} (χ : Formula (n+2)) (ρ : Fin n → A)
    (B a W : A) (i H q : A) :
    HistoryStep R
       (leastAt χ 0 1 2 3 4 5 (fun j => j.succ.succ.succ.succ.succ.succ))
       (extend B (extend a (extend W ρ))) i H q ↔ Least R M χ ρ B a W i H q :=
  realize_leastAt R M χ 0 1 2 3 4 5 (fun j => j.succ.succ.succ.succ.succ.succ)
    (extend q (extend i (extend H (extend B (extend a (extend W ρ))))))

theorem tail_lower_of_tagged_history {n} (χ : Formula (n+2)) (ρ : Fin n → A)
    {floor T X anchor W γ F : A} (hγ : R γ floor) (hAnchor : R anchor T)
    (closed : CodedPrefixClosure R M floor T)
    (hF : HistoryRun R M (Least R M χ ρ (product R M T X) anchor W)
      (product R M T X) γ F) :
    ∃ t, R t T ∧ sub R anchor t ∧
      ∀ i q, E F i q → ∀ s, First R M q s → sub R s t := by
  obtain ⟨G,hG,hProj⟩ := exists_first_graph R M hF.fn
  have first_below (i q : A) (he : E F i q) :
      ∃ s, First R M q s ∧ sub R anchor s := by
    obtain ⟨j,r,hj,hr,e⟩ := hF.fn.entries _ he
    obtain ⟨rfl,rfl⟩ := pair_inj R M e
    obtain ⟨H,_,hs⟩ := hF.steps i q hj hr he
    obtain ⟨s,hst,hA,_,_⟩ := hs.1.2
    exact ⟨s,hst,hA⟩
  have hDesc : CodedDescending R M T γ G := by
    intro i j p t hi hj hij _ ht hp hte
    obtain ⟨r,hr,hrp⟩ := (hProj i p).1 hp
    obtain ⟨q,hq,hqt⟩ := (hProj j t).1 hte
    obtain ⟨j',q',_,hq',eq⟩ := hF.fn.entries _ hq
    obtain ⟨rfl,rfl⟩ := pair_inj R M eq
    obtain ⟨H,hH,hs⟩ := hF.steps j q hj hq' hq
    obtain ⟨s,hqs,_,hBelow,_⟩ := hs.1.2
    exact (first_single R M hqs hqt) ▸
      hBelow i r p ((restrictOrderGraph_edge R M hH i r).2 ⟨hij,hr⟩) hrp
  by_cases hNE : ∃ i, R i γ
  · obtain ⟨t,ht,hLower⟩ := closed γ G hγ hG hDesc
    have all (i q : A) (he : E F i q) (s : A) (hS : First R M q s) : sub R s t := by
      have e := (hProj i s).2 ⟨q,he,hS⟩
      exact hLower s (history_edge_typed R M hG e).2 ⟨i,e⟩
    obtain ⟨i,hi⟩ := hNE
    obtain ⟨q,_,e⟩ := hF.fn.total i hi
    obtain ⟨s,hs,hAS⟩ := first_below i q e
    exact ⟨t,ht,fun x hx => all i q e s hs x (hAS x hx),all⟩
  · exact ⟨anchor,hAnchor,(fun _ h => h),fun i q he => (hNE ⟨i,(history_edge_typed R M hF.fn he).1⟩).elim⟩

theorem exists_tagged_descent {n} (χ : Formula (n+2)) (ρ : Fin n → A)
    (AC : NamedChoice R M)
    {floor T X anchor γ : A} (hFloor : CodedOrdinal R floor) (hγ : R γ floor)
    (hAnchor : R anchor T) (closed : CodedPrefixClosure R M floor T)
    (next : ∀ i t, R i γ → R t T → sub R anchor t →
      ∃ s x, R s T ∧ R x X ∧ sub R t s ∧ BinaryDecision R χ ρ i (pair R M s x)) :
    ∃ F t, FunctionCode R M F γ (product R M T X) ∧ R t T ∧ sub R anchor t ∧
      ∀ i q, E F i q → ∃ s x, q=pair R M s x ∧ R s T ∧ R x X ∧
        sub R s t ∧ BinaryDecision R χ ρ i q := by
  let B := product R M T X
  let φ : Formula ((n+3)+3) :=
    leastAt χ 0 1 2 3 4 5 (fun j => j.succ.succ.succ.succ.succ.succ)
  obtain ⟨W,hW⟩ := AC B
  let ν := extend B (extend anchor (extend W ρ))
  let step := HistoryStep R φ ν
  have read (i H q : A) : step i H q ↔ Least R M χ ρ B anchor W i H q :=
    history_read R M χ ρ B anchor W i H q
  have run (i F : A) (hRun : HistoryRun R M step B i F) :
      HistoryRun R M (Least R M χ ρ B anchor W) B i F :=
    ⟨hRun.fn,fun j q hj hq he => by
      obtain ⟨H,hH,hS⟩ := hRun.steps j q hj hq he
      exact ⟨H,hH,(read j H q).1 hS⟩⟩
  have next' (i H : A) (hi : R i γ) (hRun : HistoryRun R M step B i H) :
      ∃ q, R q B ∧ step i H q := by
    obtain ⟨t,ht,hAt,hB⟩ := tail_lower_of_tagged_history R M χ ρ (hFloor.1 i γ hi hγ)
      hAnchor closed (run i H hRun)
    obtain ⟨s,x,hs,hx,hts,hDec⟩ := next i t hi ht hAt
    have good : Good R M χ ρ B anchor i H (pair R M s x) :=
      ⟨(pair_mem_product R M T X s x).2 ⟨hs,hx⟩,s,⟨x,rfl⟩,
        fun y hy => hts y (hAt y hy),
        fun j r v he hv y hy => hts y (hB j r he v hv y hy),hDec⟩
    obtain ⟨q,hq,_⟩ := least_exists_unique R M χ ρ hW ⟨_,good⟩
    exact ⟨q,hq.1.1,(read i H q).2 hq⟩
  have unique (i H q r : A) (hq : step i H q) (hr : step i H r) : q=r := by
    have hq' := (read i H q).1 hq
    obtain ⟨s,_,hs⟩ := least_exists_unique R M χ ρ hW ⟨q,hq'.1⟩
    exact (hs q hq').trans (hs r ((read i H r).1 hr)).symm
  obtain ⟨F,hF⟩ := internal_formula_history_recursion R M φ ν γ B
    (CodedOrdinal.member R M hFloor hγ) next' unique
  obtain ⟨t,ht,hAt,hLower⟩ := tail_lower_of_tagged_history R M χ ρ hγ
    hAnchor closed (run γ F hF)
  refine ⟨F,t,hF.fn,ht,hAt,fun i q he => ?_⟩
  have h := history_edge_typed R M hF.fn he
  obtain ⟨s,x,hs,hx,eq⟩ := (mem_product R M T X q).1 h.2
  obtain ⟨H,_,hQ⟩ := hF.steps i q h.1 h.2 he
  obtain ⟨s',_,_,_,hDec⟩ := ((read i H q).1 hQ).1.2
  exact ⟨s,x,eq,hs,hx,hLower i q he s ⟨x,eq⟩,hDec⟩

#print axioms exists_tagged_descent
end KaragilaYuan.SyntacticForcingModel.InternalZF.Palette
