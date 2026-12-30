import KYPortableEastonHistoryUnion

/-! Ground completeness for a small set of partial requests. Each
inhabited section is a family of acceptable measure-one sets: one owned
choice on the short ordinal suffices to bound one request per section. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalZF.PortableGroundUltrapower
open InternalLos KYGroundModel GroundDischarge GroundHS ZFSyntax
open KYGroundModel.PortableMeasure (NamedChoice CompleteMeasure Graph)
open InternalAtomic.PortableEaston (choose_history_rows)
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 1000000
universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)

/-- The empty-section fill value K is allowed exactly when there is no
request at the given ordinal index. -/
private def RequestAt (J L K i c : A) : Prop :=
  (∃ e, ordEdge R M J e i ∧ ordEdge R M L e c) ∨
    (c=K ∧ ¬∃ e b, ordEdge R M J e i ∧ ordEdge R M L e b)

private def requestAtFormula {n} (J L K i c : Fin n) : Formula n :=
  Axioms.disj
    (.ex ((pairMemAt J.succ 0 i.succ).and (pairMemAt L.succ 0 c.succ)))
    ((Formula.eq c K).and (.not (.ex (.ex
      ((pairMemAt J.succ.succ 1 i.succ.succ).and (pairMemAt L.succ.succ 1 0))))))

private theorem realize_requestAt {n} (J L K i c : Fin n) (ρ : Fin n → A) :
    realize R (requestAtFormula J L K i c) ρ ↔
      RequestAt R M (ρ J) (ρ L) (ρ K) (ρ i) (ρ c) := by
  simp only [requestAtFormula,RequestAt,Axioms.realize_disj,realize,
    realize_pairMemAt_any R M,ordEdge]
  rfl

theorem small_request_cover {K U α E J L : A} (AC : NamedChoice R M)
    (m : CompleteMeasure R M K U) (hα : R α K)
    (inj : CodedInjection R M E α J) (requests : sub R L (product R M E U)) :
    ∃ b, R b U ∧ ∀ e, R e E → (∃ c, ordEdge R M L e c) →
      ∃ c, R c U ∧ ordEdge R M L e c ∧ sub R b c := by
  let P := RequestAt R M J L K
  let d : Def R (fun p => ∃ i c, p=pair R M i c ∧ P i c) := by
    refine ⟨3,.ex (.ex ((pairAt 2 1 0).and (requestAtFormula 3 4 5 1 0))),![J,L,K],?_⟩
    intro p
    simp only [P,realize,realize_pairAt_any R M,realize_requestAt R M]
    rfl
  have reqType {e c} (hc : ordEdge R M L e c) : R c U :=
    ((pair_mem_product R M E U e c).1 (requests _ hc)).2
  have total (i : A) (_hi : R i α) : ∃ c, R c U ∧ P i c := by
    by_cases existsReq : ∃ e c, ordEdge R M J e i ∧ ordEdge R M L e c
    · obtain ⟨e,c,he,hc⟩ := existsReq
      exact ⟨c,reqType hc,Or.inl ⟨e,he,hc⟩⟩
    · exact ⟨K,m.proper.1,Or.inr ⟨rfl,existsReq⟩⟩
  obtain ⟨F,hF,chosen⟩ := choose_history_rows R M AC α U P d total
  have g : Graph R M F α U := ⟨hF.total,hF.entries,hF.single⟩
  obtain ⟨B,hB,hTrace⟩ := m.complete α hα F g
  refine ⟨B,hB,?_⟩
  rintro e he ⟨wanted,hw⟩
  obtain ⟨i,hi,hei⟩ := inj.total e he
  obtain ⟨c,hc,hic⟩ := g.total i hi
  rcases chosen i c hic with ⟨e',he',hc'⟩ | ⟨_,no⟩
  · have eq := inj.one e' e i he' hei
    exact ⟨c,hc,eq ▸ hc',fun x hx => ((hTrace x).1 hx).2 i hi c hic⟩
  · exact (no ⟨e,wanted,hei,hw⟩).elim

#print axioms small_request_cover
end KaragilaYuan.SyntacticForcingModel.InternalZF.PortableGroundUltrapower
