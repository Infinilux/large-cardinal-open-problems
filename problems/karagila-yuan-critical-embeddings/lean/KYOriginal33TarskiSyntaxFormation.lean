import KYOriginal33TarskiBookFormation
import KYSyntacticHierarchyRecipe

namespace KaragilaYuan.SyntacticForcingModel.InternalZF.NativeTarski

open KYGroundModel GroundHS ZFSyntax InternalSeed InternalLos InternalOmega
open UltrapowerSentence (boundedEx)
open scoped Classical
set_option Elab.async false
universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)

theorem coded_omega : CodedOrdinal R (omega R M) := by
  refine ⟨fun i j hij hj => omega_trans R M i j hij hj,?_⟩
  let F := fun x : A => ∀ y, R y (omega R M) → x=y ∨ R x y ∨ R y x
  have d : Def R F := ⟨1,
    Axioms.all (Axioms.imp (.mem 0 2)
      (Axioms.disj (.eq 1 0) (Axioms.disj (.mem 1 0) (.mem 0 1)))),
    ![omega R M],fun x => by
      simp only [Axioms.realize_all,Axioms.realize_imp,Axioms.realize_disj,realize]
      rfl⟩
  intro a b ha hb
  refine (induction_def R M d ?_ ?_ a ha) b hb
  · intro y hy
    rcases omega_zero_or_succ R M hy with e|⟨j,hj,rfl⟩
    · exact .inl e.symm
    · exact .inr (.inl (zero_in_succ_of_omega R M j hj))
  · intro x hx ih y hy
    rcases ih y hy with rfl|hxy|hyx
    · exact .inr (.inr ((mem_succ R M x x).2 (.inl rfl)))
    · have he := (mem_succ R M y (succ R M x)).1 (succ_mem_succ_of_omega R M x y hxy hy)
      exact he.elim Or.inl (fun h => .inr (.inl h))
    · exact .inr (.inr ((mem_succ R M x y).2 (.inr hyx)))

include M in
theorem literal_history_exists (θ : A) (hθ : CodedOrdinal R θ) :
    ∃ H, realize R (TarskiSyntax.hierarchyValueAt (0 : Fin 2) 1) ![θ,H] := by
  obtain ⟨F,hF⟩ := internal_hierarchy_history R M (CodedOrdinal.succ R M hθ)
  obtain ⟨B,hB⟩ := hF
  obtain ⟨H,_,hH⟩ := hB.fn.total θ ((mem_succ R M θ θ).2 (.inl rfl))
  refine ⟨H,F,?_,(realize_pairMemAt_any R M 0 1 2 (extend F ![θ,H])).2 hH⟩
  simp only [InternalHierarchy.hierarchyAt,InternalHierarchy.throughAt,
    InternalHierarchy.subsetAt,Axioms.realize_all,Axioms.realize_imp,
    Axioms.realize_equiv,Axioms.realize_disj,realize,realize_pairAt_any R M,
    realize_pairMemAt_any R M]
  change (∀ a, R a θ ∨ a=θ → ∃ y, Edge R M F a y) ∧
    (∀ p, R p F → ∃ a y, (R a θ ∨ a=θ) ∧ p=pair R M a y) ∧
    (∀ a y, Edge R M F a y → ∀ x, R x y ↔ ∃ b v, R b a ∧ Edge R M F b v ∧ sub R x v)
  refine ⟨?_,?_,?_⟩
  · intro a ha
    obtain ⟨y,_,he⟩ := hB.fn.total a ((mem_succ R M θ a).2 (ha.elim Or.inr Or.inl))
    exact ⟨y,he⟩
  · intro p hp
    obtain ⟨a,y,ha,_,he⟩ := hB.fn.entries p hp
    exact ⟨a,y,((mem_succ R M θ a).1 ha).elim Or.inr Or.inl,he⟩
  · intro a y he
    obtain ⟨a',y',ha,hy,ep⟩ := hB.fn.entries (pair R M a y) he
    obtain ⟨rfl,rfl⟩ := pair_inj R M ep
    obtain ⟨G,hG,hRec⟩ := hB.steps a y ha hy he
    intro x
    rw [(historyStep_hierarchy R M a G y).1 hRec x]
    constructor
    · rintro ⟨b,v,hb,hev,hsv⟩
      exact ⟨b,v,hb,((restrictOrderGraph_edge R M hG b v).1 hev).2,hsv⟩
    · rintro ⟨b,v,hb,hev,hsv⟩
      exact ⟨b,v,hb,(restrictOrderGraph_edge R M hG b v).2 ⟨hb,hev⟩,hsv⟩

include M in
theorem exists_syntax_nodes (Ω H : A) (τ : Fin 5 → A) :
    ∃ S, realize R (TarskiSyntax.syntaxNodesAt (0 : Fin 8) 1 2
      (fun i => ⟨i.val+3,by omega⟩)) ![Ω,H,S,τ 0,τ 1,τ 2,τ 3,τ 4] := by
  let env : Fin 6 → A := ![Ω,τ 0,τ 1,τ 2,τ 3,τ 4]
  let tag : Fin 5 → Fin 7 := fun i => ⟨i.val+2,by omega⟩
  let d : Def R (fun f => ∃ B, R f B ∧ Closed R M B Ω τ) :=
    ⟨6,TarskiSyntax.validSyntaxAt 0 1 tag,env,fun f => by
      have he := realize_native_valid R M 0 1 tag (extend f env)
      have ht : extend f env ∘ tag = τ := by
        funext i
        fin_cases i <;> rfl
      rw [ht] at he
      exact he⟩
  let S := sep R M H d
  refine ⟨S,?_⟩
  simp only [TarskiSyntax.syntaxNodesAt,Axioms.realize_all,Axioms.realize_equiv,
    realize,realize_native_valid R M]
  intro f
  have ht :
      extend f (![Ω,H,S,τ 0,τ 1,τ 2,τ 3,τ 4] : Fin 8 → A) ∘
        (fun i : Fin 5 => (⟨i.val+3,by omega⟩ : Fin 8).succ) = τ := by
    funext i
    fin_cases i <;> rfl
  rw [ht]
  exact mem_sep R M H d f

end KaragilaYuan.SyntacticForcingModel.InternalZF.NativeTarski
