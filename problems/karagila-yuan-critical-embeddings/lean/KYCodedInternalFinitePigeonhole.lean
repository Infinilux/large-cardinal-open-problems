import KYOriginal33TarskiSyntaxFormation
import KYSyntacticOwnedInjection
import KYSyntacticSeedMeasure

/-! Internal finite pigeonhole in an arbitrary model of ZF. The
recurrence removes the last input and swaps its value with the last
possible output. No external induction over the model's naturals. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalZF
open InternalLos InternalOmega InternalSeed KYGroundModel ZFSyntax GroundHS GroundDischarge
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 800000
universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)

theorem coded_injection_drop_last {a b F : A}
    (h : CodedInjection R M (succ R M a) (succ R M b) F)
    (distinct : ¬ R a a) :
    ∃ G, CodedInjection R M a b G := by
  obtain ⟨y,hy,hyF⟩ := h.total a ((mem_succ R M a a).2 (.inl rfl))
  let test (x w : A) := ∃ z, ordEdge R M F x z ∧
    ((z=b ∧ w=y) ∨ (z≠b ∧ w=z))
  let φ : Formula 4 := .ex (.ex ((pairAt 2 1 0).and
    (.ex ((pairMemAt 4 2 0).and (Axioms.disj
      ((Formula.eq 0 5).and (.eq 1 6))
      ((Formula.not (.eq 0 5)).and (.eq 1 0)))))))
  have hφ : Def R (fun w => ∃ x z, w=pair R M x z ∧ test x z) := by
    refine ⟨3,φ,![F,b,y],fun w => ?_⟩
    simp only [φ,test,realize,realize_pairAt_any R M,realize_pairMemAt_any R M,Axioms.realize_disj]
    rfl
  obtain ⟨G,hG,rows⟩ := owned_graph_trace R M a b test hφ
  have noY (x z : A) (hx : R x a) (hz : ordEdge R M F x z) : z≠y := by
    intro eq
    exact distinct (h.one x a y (eq ▸ hz) hyF ▸ hx)
  refine ⟨G,CodedInjection.of_trace R M hG rows ?_ ?_ ?_⟩
  · intro x hx
    obtain ⟨z,hz,hzx⟩ := h.total x ((mem_succ R M a x).2 (.inr hx))
    rcases (mem_succ R M b z).1 hz with eq|hz
    · have eny : y≠b := fun e => noY x z hx hzx (eq.trans e.symm)
      exact ⟨y,((mem_succ R M b y).1 hy).resolve_left eny,z,hzx,.inl ⟨eq,rfl⟩⟩
    · by_cases ez : z=b
      · have eny : y≠b := fun e => noY x z hx hzx (ez.trans e.symm)
        exact ⟨y,((mem_succ R M b y).1 hy).resolve_left eny,z,hzx,.inl ⟨ez,rfl⟩⟩
      · exact ⟨z,hz,z,hzx,.inr ⟨ez,rfl⟩⟩
  · intro x v w _ _ _
    rintro ⟨z,hz,hh⟩ ⟨z',hz',hh'⟩
    obtain rfl : z=z' := h.single x z z' hz hz'
    rcases hh with ⟨e,hv⟩|⟨e,hv⟩ <;> rcases hh' with ⟨e',hw⟩|⟨e',hw⟩
    · exact hv.trans hw.symm
    · exact (e' e).elim
    · exact (e e').elim
    · exact hv.trans hw.symm
  · intro x x' v hx hx' _
    rintro ⟨z,hz,hh⟩ ⟨z',hz',hh'⟩
    rcases hh with ⟨e,hv⟩|⟨e,hv⟩ <;> rcases hh' with ⟨e',hw⟩|⟨e',hw⟩
    · exact h.one x x' b (e ▸ hz) (e' ▸ hz')
    · exact (noY x' z' hx' hz' (hw.symm.trans hv)).elim
    · exact (noY x z hx hz (hv.symm.trans hw)).elim
    · exact h.one x x' z hz (hw.symm.trans hv ▸ hz')

theorem no_succ_injection_into_internal_nat (n : A) (hn : R n (omega R M)) :
    ¬ ∃ F, CodedInjection R M (succ R M n) n F := by
  let P (x : A) := ¬∃ F, CodedInjection R M (succ R M x) x F
  let φ : Formula 1 := .not (.ex (.ex
    ((successorAt 2 0).and (injectionAt 0 2 1))))
  have hφ : Def R P := by
    refine ⟨0,φ,Fin.elim0,fun x => ?_⟩
    simp only [φ,realize,realize_successorAt R M,realize_injectionAt R M]
    exact not_congr ⟨fun ⟨f,y,e,h⟩ => ⟨f,e ▸ h⟩,fun ⟨f,h⟩ => ⟨f,_,rfl,h⟩⟩
  apply induction_def R M hφ ?_ ?_ n hn
  · rintro ⟨F,hF⟩
    obtain ⟨y,hy,_⟩ := hF.total (zero R M) ((mem_succ R M _ _).2 (.inl rfl))
    exact not_mem_zero R M y hy
  · intro a _ ih
    rintro ⟨F,hF⟩
    exact ih (coded_injection_drop_last R M hF (not_self R M _))

theorem no_owned_omega_into_internal_nat (n : A) (hn : R n (omega R M)) :
    ¬∃ F, CodedInjection R M (omega R M) n F := by
  rintro ⟨F,hF⟩
  have subN : sub R (succ R M n) (omega R M) := by
    intro a ha
    exact ((mem_succ R M n a).1 ha).elim (fun he => he.symm ▸ hn) (fun h => omega_trans R M a n h hn)
  obtain ⟨L,hL⟩ := coded_inclusion R M subN
  exact no_succ_injection_into_internal_nat R M n hn (coded_compose R M hL hF)

#print axioms no_owned_omega_into_internal_nat
end KaragilaYuan.SyntacticForcingModel.InternalZF
