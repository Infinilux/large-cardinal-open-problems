import KYSyntacticSquareMaxLex
import KYPortableMeasureTraces

/-! The literal ground square used in Karagila–Yuan §6.  Complete
nonprincipal measures suffice; all traces, graph images and the
max-lex order type belong to the arbitrary membership model. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalZF
open InternalLos KYGroundModel GroundDischarge GroundHS ZFSyntax
open KYGroundModel.PortableMeasure
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 1200000

universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)

theorem coded_square_of_no_short_square_embedding {K : A}
    (hK : CodedOrdinal R K)
    (hLimit : ∀ m, R m K → R (InternalOmega.succ R M m) K)
    (noInj : ∀ β, R β K → ¬ ∃ F, CodedInjection R M K (product R M β β) F) :
    ∃ F, CodedInjection R M (product R M K K) K F := by
  obtain ⟨rel,hrel⟩ := square_less_code R M K
  have hLin := square_less_linear R M hK hrel
  obtain ⟨O,F,h⟩ := internal_orderType_exists R M (square_less_setWF R M hK hrel) hLin
  have hO : CodedOrdinal R O :=
    ⟨h.target_transitive,internal_orderType_target_linear R M hLin h⟩
  have hF : CodedInjection R M (product R M K K) O F := by
    refine ⟨h.total,h.entries,h.single,fun x y z hx hy => ?_⟩
    obtain ⟨hx',hz⟩ := InternalOrderIso.edge_read R M h hx
    obtain ⟨hy',_⟩ := InternalOrderIso.edge_read R M h hy
    rcases hLin x y hx' hy' with e|e|e
    · exact e
    · exact (InternalOmega.not_self R M z ((h.order x y z z hx hy).2 e)).elim
    · exact (InternalOmega.not_self R M z ((h.order y x z z hy hx).2 e)).elim
  have hBound : sub R O K := by
    intro v hv
    by_contra hvK
    have hvO := CodedOrdinal.member R M hO hv
    have hKv := CodedOrdinal.sub_of_not_mem R M hK hvO hvK
    obtain ⟨x,hx,ex⟩ := h.onto v hv
    obtain ⟨m,hm,hWin⟩ := square_less_window R M hK hx hrel
    let β := InternalOmega.succ R M m
    have hβ : R β K := hLimit m hm
    apply noInj β hβ
    apply coded_inverse_onto_window R M hF
    intro w hw
    have hwv := hKv w hw
    obtain ⟨y,_,ey⟩ := h.onto w (hO.1 w v hwv hv)
    exact ⟨y,hWin y ((h.order y x w v ey ex).1 hwv),ey⟩
  exact ⟨F,hF.sub_codomain R M hBound⟩

theorem CompleteMeasure.limit_index {K U : A}
    (hU : CompleteMeasure R M K U) (hK : CodedOrdinal R K) :
    ∀ m, R m K → R (InternalOmega.succ R M m) K := by
  intro m hm
  have hSucc := CodedOrdinal.succ R M (CodedOrdinal.member R M hK hm)
  rcases CodedOrdinal.eq_or_mem_of_sub R M hSucc hK (CodedOrdinal.succ_sub R M hK hm) with e|e
  · exfalso
    let φ : Formula 2 := .not (.eq 0 1)
    have hφ (i b : A) : realize R φ (extend i (extend b Fin.elim0)) ↔ i≠b := by rfl
    have hAll := large_bounded_all R M hU hm φ Fin.elim0 (fun b hb =>
      large_congr R (hU.nonprincipal b (hK.1 b m hb hm)) (fun i _ => (hφ i b).symm))
    have hBoth := large_and R M hU hAll (hU.nonprincipal m hm)
    apply no_large_empty R M hU hBoth
    intro i hi ⟨hall,hn⟩
    have ht : R i (InternalOmega.succ R M m) := e.symm ▸ hi
    rcases (InternalOmega.mem_succ R M _ _).1 ht with rfl|hi'
    · exact hn rfl
    · exact (hφ i i).1 (hall i hi') rfl
  · exact e

/-- The range of a coded relation over a measure-one domain cannot
cover the domain using only small fibers indexed below the completeness. -/
theorem exists_large_definable_fiber {K U β : A}
    (hU : CompleteMeasure R M K U) (hβ : R β K)
    {n : ℕ} (φ : Formula (n+2)) (env : Fin n → A)
    (hTot : ∀ i, R i K → ∃ b, R b β ∧ realize R φ (extend i (extend b env))) :
    ∃ b, R b β ∧ Large R K U (fun i => realize R φ (extend i (extend b env))) := by
  classical
  by_contra hn
  have hSmall (b : A) (hb : R b β) :
      Large R K U (fun i => realize R (.not φ) (extend i (extend b env))) := by
    obtain ⟨S,hS⟩ := exists_trace R M K φ (extend b env)
    exact large_not R M hU hS (fun hb' => hn ⟨b,hb,hb'⟩)
  have hAll := large_bounded_all R M hU hβ (.not φ) env hSmall
  apply no_large_empty R M hU hAll
  intro i hi h
  obtain ⟨b,hb,hφ⟩ := hTot i hi
  exact h b hb hφ

private def leftFiberF : Formula 3 := .ex (.ex
  ((pairAt 0 3 1).and (pairMemAt 4 2 0)))

private def rightFiberF : Formula 3 := .ex (.ex
  ((pairAt 0 1 3).and (pairMemAt 4 2 0)))

private theorem realize_leftFiberF (i b F : A) :
    realize R leftFiberF (extend i (extend b ![F])) ↔
      ∃ x, ordEdge R M F i (pair R M b x) := by
  simp only [leftFiberF,realize,realize_pairAt_any R M,realize_pairMemAt_any R M]
  exact ⟨fun ⟨x,p,hp,hg⟩ => ⟨x,hp ▸ hg⟩,fun ⟨x,hx⟩ => ⟨x,_,rfl,hx⟩⟩

private theorem realize_rightFiberF (i b F : A) :
    realize R rightFiberF (extend i (extend b ![F])) ↔
      ∃ x, ordEdge R M F i (pair R M x b) := by
  simp only [rightFiberF,realize,realize_pairAt_any R M,realize_pairMemAt_any R M]
  exact ⟨fun ⟨x,p,hp,hg⟩ => ⟨x,hp ▸ hg⟩,fun ⟨x,hx⟩ => ⟨x,_,rfl,hx⟩⟩

theorem CompleteMeasure.no_short_square_embedding {K U β : A}
    (hU : CompleteMeasure R M K U) (hβ : R β K) :
    ¬ ∃ F, CodedInjection R M K (product R M β β) F := by
  rintro ⟨F,hF⟩
  have hLeft (i : A) (hi : R i K) :
      ∃ b, R b β ∧ realize R leftFiberF (extend i (extend b ![F])) := by
    obtain ⟨z,hz,ex⟩ := hF.total i hi
    obtain ⟨a,b,ha,_,rfl⟩ := (mem_product R M _ _ _).1 hz
    exact ⟨a,ha,(realize_leftFiberF R M _ _ _).2 ⟨b,ex⟩⟩
  have hRight (i : A) (hi : R i K) :
      ∃ b, R b β ∧ realize R rightFiberF (extend i (extend b ![F])) := by
    obtain ⟨z,hz,ex⟩ := hF.total i hi
    obtain ⟨a,b,_,hb,rfl⟩ := (mem_product R M _ _ _).1 hz
    exact ⟨b,hb,(realize_rightFiberF R M _ _ _).2 ⟨a,ex⟩⟩
  obtain ⟨a,_,ha⟩ := exists_large_definable_fiber R M hU hβ leftFiberF ![F] hLeft
  obtain ⟨b,_,hb⟩ := exists_large_definable_fiber R M hU hβ rightFiberF ![F] hRight
  have largePair : Large R K U (fun i => ordEdge R M F i (pair R M a b)) := by
    apply large_congr R (large_and R M hU ha hb)
    intro i _
    rw [realize_leftFiberF R M,realize_rightFiberF R M]
    constructor
    · rintro ⟨⟨x,hx⟩,⟨y,hy⟩⟩
      have eb := (pair_inj R M (hF.single _ _ _ hx hy)).2
      exact eb ▸ hx
    · intro h
      exact ⟨⟨b,h⟩,⟨a,h⟩⟩
  obtain ⟨s,hs,hS⟩ := largePair
  obtain ⟨i,his⟩ := (hU.proper.2 s hs).2
  obtain ⟨hi,hFi⟩ := (hS i).1 his
  apply no_large_empty R M hU (large_and R M hU ⟨s,hs,hS⟩ (hU.nonprincipal i hi))
  intro j _ ⟨hFj,hne⟩
  exact hne (hF.one _ _ _ hFj hFi)

theorem coded_square_of_completeMeasure {K U : A}
    (hU : CompleteMeasure R M K U) (hK : CodedOrdinal R K) :
    ∃ F, CodedInjection R M (product R M K K) K F :=
  coded_square_of_no_short_square_embedding R M hK
    (CompleteMeasure.limit_index R M hU hK)
    (fun β hβ => CompleteMeasure.no_short_square_embedding R M (β:=β) hU hβ)

theorem coded_small_square_of_completeMeasure {d K U E : A}
    (hU : CompleteMeasure R M K U) (hK : CodedOrdinal R K)
    (hE : CodedInjection R M d K E) :
    ∃ (c : A) (g : A → A),
      (∀ x, R x (product R M d d) → R (g x) K) ∧
      (∀ x y, R x (product R M d d) → R y K →
        (R (pair R M x y) c ↔ y=g x)) ∧
      (∀ x y, R x (product R M d d) → R y (product R M d d) →
        g x=g y → x=y) := by
  obtain ⟨F,hF⟩ := coded_square_of_completeMeasure R M hU hK
  exact coded_small_square R M hE hF

#print axioms CompleteMeasure.limit_index
#print axioms CompleteMeasure.no_short_square_embedding
#print axioms coded_square_of_completeMeasure
#print axioms coded_small_square_of_completeMeasure
end KaragilaYuan.SyntacticForcingModel.InternalZF
