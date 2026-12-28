import KYSyntacticCumulativeHierarchy

/-! Rank-domain facts used by the original §3 conclusions, internal to
any membership model. No external well-foundedness of the model is used. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalZF
open InternalLos KYGroundModel GroundDischarge GroundHS ZFSyntax
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 650000

universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)

theorem hierarchy_stage_transitive {α X : A} (hα : CodedOrdinal R α)
    (hX : HierarchyStage R M α X) : ∀ x y, R x y → R y X → R x X := by
  intro x y hxy hy
  obtain ⟨j,Y,hj,hY,hSub⟩ := (hierarchy_stage_equation R M hα hX y).1 hy
  exact hierarchy_stage_monotone R M hα hj hY hX x (hSub x hxy)

theorem ordinal_sub_hierarchy_stage {α X : A} (hα : CodedOrdinal R α)
    (hX : HierarchyStage R M α X) : sub R α X := by
  let P (b : A) := ∃ Y, HierarchyStage R M b Y ∧ sub R b Y
  have bad : Def R (fun b => ¬ P b) :=
    ⟨0,.not (.ex ((hierarchyStageAt 1 0).and (subAt 1 0))),Fin.elim0,by
      intro b
      simp only [P,realize,realize_hierarchyStageAt R M,realize_subAt R]
      rfl⟩
  have h : ∀ b, R b α → P b := by
    apply inductionOn_def R M (membership_setWF R M α) bad
    intro b hb ih
    have hbO := CodedOrdinal.member R M hα hb
    obtain ⟨Y,hY⟩ := hierarchy_stage_exists R M hbO
    refine ⟨Y,hY,?_⟩
    intro x hx
    obtain ⟨Z,hZ,h⟩ := ih x (hα.1 x b hx hb) hx
    exact (hierarchy_stage_equation R M hbO hY x).2 ⟨x,Z,hx,hZ,h⟩
  intro b hb
  obtain ⟨Y,hY,hSub⟩ := h b hb
  exact (hierarchy_stage_equation R M hα hX b).2 ⟨b,Y,hb,hY,hSub⟩

theorem ordinal_mem_successor_hierarchy_stage {α X : A} (hα : CodedOrdinal R α)
    (hX : HierarchyStage R M (InternalOmega.succ R M α) X) : R α X := by
  obtain ⟨Y,hY⟩ := hierarchy_stage_exists R M hα
  exact hierarchy_stage_succ_contains_subset R M hα hY hX
    (ordinal_sub_hierarchy_stage R M hα hY)

theorem hierarchy_stage_limit_lower {α X x : A} (hα : CodedOrdinal R α)
    (hNext : ∀ b, R b α → R (InternalOmega.succ R M b) α)
    (hX : HierarchyStage R M α X) (hx : R x X) :
    ∃ i Y, R i α ∧ HierarchyStage R M i Y ∧ R x Y := by
  obtain ⟨j,Y,hj,hY,hSub⟩ := (hierarchy_stage_equation R M hα hX x).1 hx
  have hjO := CodedOrdinal.member R M hα hj
  obtain ⟨Z,hZ⟩ := hierarchy_stage_exists R M (CodedOrdinal.succ R M hjO)
  exact ⟨_,Z,hNext j hj,hZ,hierarchy_stage_succ_contains_subset R M hjO hY hZ hSub⟩

theorem hierarchy_stage_limit_upair_closed {α X x y : A} (hα : CodedOrdinal R α)
    (hNext : ∀ b, R b α → R (InternalOmega.succ R M b) α)
    (hX : HierarchyStage R M α X) (hx : R x X) (hy : R y X) :
    R (upair R M x y) X := by
  obtain ⟨i,Y,hi,hY,hx⟩ := hierarchy_stage_limit_lower R M hα hNext hX hx
  obtain ⟨j,Z,hj,hZ,hy⟩ := hierarchy_stage_limit_lower R M hα hNext hX hy
  have hiO := CodedOrdinal.member R M hα hi
  have hjO := CodedOrdinal.member R M hα hj
  have pack (t T : A) (ht : R t α) (hT : HierarchyStage R M t T)
      (hxt : R x T) (hyt : R y T) : R (upair R M x y) X := by
    refine (hierarchy_stage_equation R M hα hX _).2 ⟨t,T,ht,hT,?_⟩
    intro z hz
    rcases (mem_upair R M x y z).1 hz with rfl | rfl
    · exact hxt
    · exact hyt
  have cmp : i=j ∨ R i j ∨ R j i := by
    rcases CodedOrdinal.sub_or_sub R M hiO hjO with h | h
    · rcases CodedOrdinal.eq_or_mem_of_sub R M hiO hjO h with eq | lt
      · exact .inl eq
      · exact .inr (.inl lt)
    · rcases CodedOrdinal.eq_or_mem_of_sub R M hjO hiO h with eq | lt
      · exact .inl eq.symm
      · exact .inr (.inr lt)
  rcases cmp with h | h | h
  · have he := hierarchy_stage_unique R M hjO (h ▸ hY) hZ
    exact pack j Z hj hZ (he ▸ hx) hy
  · exact pack j Z hj hZ (hierarchy_stage_monotone R M hjO h hY hZ x hx) hy
  · exact pack i Y hi hY hx (hierarchy_stage_monotone R M hiO h hZ hY y hy)

theorem hierarchy_stage_limit_pair_closed {α X x y : A} (hα : CodedOrdinal R α)
    (hNext : ∀ b, R b α → R (InternalOmega.succ R M b) α)
    (hX : HierarchyStage R M α X) (hx : R x X) (hy : R y X) :
    R (pair R M x y) X := by
  have close (a b : A) (ha : R a X) (hb : R b X) : R (upair R M a b) X :=
    hierarchy_stage_limit_upair_closed R M hα hNext hX ha hb
  exact close _ _ (close x x hx hx) (close x y hx hy)

#print axioms hierarchy_stage_transitive
#print axioms ordinal_mem_successor_hierarchy_stage
#print axioms hierarchy_stage_limit_pair_closed
/-- A graph whose labels are below a fixed ordinal and whose values are
sets of subsets of that ordinal already lies strictly below every limit
stage containing the ordinal. This bounds an entire local Cohen family
without assuming cardinal arithmetic in the symmetric model. -/
theorem hierarchy_local_family_mem {κ X L C : A}
    (hκ : CodedOrdinal R κ) (hNext : ∀ i, R i κ → R (InternalOmega.succ R M i) κ)
    (hX : HierarchyStage R M κ X) (hL : R L κ)
    (hRows : ∀ q, R q C → ∃ i B, q=pair R M i B ∧ R i L ∧
      ∀ v, R v B → sub R v L) : R C X := by
  let s := InternalOmega.succ R M
  let α₁ := s L
  let α₂ := s α₁
  let α₃ := s α₂
  let α₄ := s α₃
  let α₅ := s α₄
  have h₀ := CodedOrdinal.member R M hκ hL
  have o₁ : CodedOrdinal R α₁ := CodedOrdinal.succ R M h₀
  have o₂ : CodedOrdinal R α₂ := CodedOrdinal.succ R M o₁
  have o₃ : CodedOrdinal R α₃ := CodedOrdinal.succ R M o₂
  have o₄ : CodedOrdinal R α₄ := CodedOrdinal.succ R M o₃
  have o₅ : CodedOrdinal R α₅ := CodedOrdinal.succ R M o₄
  obtain ⟨Y₀,H₀⟩ := hierarchy_stage_exists R M h₀
  obtain ⟨Y₁,H₁⟩ := hierarchy_stage_exists R M o₁
  obtain ⟨Y₂,H₂⟩ := hierarchy_stage_exists R M o₂
  obtain ⟨Y₃,H₃⟩ := hierarchy_stage_exists R M o₃
  obtain ⟨Y₄,H₄⟩ := hierarchy_stage_exists R M o₄
  obtain ⟨Y₅,H₅⟩ := hierarchy_stage_exists R M o₅
  have i0 (i : A) (hi : R i L) : R i Y₂ := by
    have hlt : R L α₂ := (InternalOmega.mem_succ R M α₁ L).2
      (Or.inr ((InternalOmega.mem_succ R M L L).2 (Or.inl rfl)))
    exact hierarchy_stage_monotone R M o₂ hlt H₀ H₂ i (ordinal_sub_hierarchy_stage R M h₀ H₀ i hi)
  have bound : sub R C Y₄ := by
    intro q hq
    obtain ⟨i,B,rfl,hi,hB⟩ := hRows q hq
    have hI := i0 i hi
    have hB₂ : R B Y₂ := hierarchy_stage_succ_contains_subset R M o₁ H₁ H₂
      (fun v hv => hierarchy_stage_succ_contains_subset R M h₀ H₀ H₁
        (fun j hj => ordinal_sub_hierarchy_stage R M h₀ H₀ j (hB v hv j hj)))
    have hk (x y : A) (hx : R x Y₂) (hy : R y Y₂) : R (upair R M x y) Y₃ :=
      hierarchy_stage_succ_contains_subset R M o₂ H₂ H₃ (fun z hz =>
        ((mem_upair R M x y z).1 hz).elim (fun e => e.symm ▸ hx) (fun e => e.symm ▸ hy))
    have hs : R (single R M i) Y₃ := hk i i hI hI
    have hup := hk i B hI hB₂
    exact hierarchy_stage_succ_contains_subset R M o₃ H₃ H₄ (fun z hz =>
      ((mem_upair R M (single R M i) (upair R M i B) z).1 hz).elim
        (fun e => e.symm ▸ hs) (fun e => e.symm ▸ hup))
  have hC : R C Y₅ := hierarchy_stage_succ_contains_subset R M o₄ H₄ H₅ bound
  have h5 : R α₅ κ := hNext α₄ (hNext α₃ (hNext α₂ (hNext α₁ (hNext L hL))))
  exact hierarchy_stage_monotone R M hκ h5 H₅ hX C hC

#print axioms hierarchy_local_family_mem

end KaragilaYuan.SyntacticForcingModel.InternalZF
