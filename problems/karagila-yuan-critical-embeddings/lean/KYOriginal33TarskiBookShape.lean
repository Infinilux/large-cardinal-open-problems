import KYOriginal33TarskiAgreement

namespace KaragilaYuan.SyntacticForcingModel.InternalZF.NativeTarski

open KYGroundModel GroundHS ZFSyntax InternalSeed InternalLos InternalOmega
open scoped Classical
set_option Elab.async false
universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)

theorem syntaxNodes_of_realize {n} (Ω H S : Fin n) (τ : Fin 5 → Fin n) (ρ : Fin n → A)
    (h : realize R (TarskiSyntax.syntaxNodesAt Ω H S τ) ρ) :
    ∀ a, R a (ρ S) ↔ R a (ρ H) ∧ ∃ B, R a B ∧ Closed R M B (ρ Ω) (ρ ∘ τ) := by
  simp only [TarskiSyntax.syntaxNodesAt,Axioms.realize_all,Axioms.realize_equiv,realize,
    realize_native_valid R M] at h
  exact h

theorem history_omega_pair_children {f H a b : A}
    (history : LiteralHistory R M (omega R M) f)
    (hH : Edge R M f (omega R M) H) (hp : R (pair R M a b) H) :
    R a H ∧ R b H := by
  obtain ⟨i,v,hi,hv,hs⟩ := (history.roll _ _ hH _).1 hp
  have hsu := (omega_inductive R M).2 i hi
  obtain ⟨u,hu⟩ := history.total _ (.inl hsu)
  have hpu := history_successor_sub R M history hv hu hs
  obtain ⟨⟨j,p,hj,hp,ha⟩,⟨k,q,hk,hq,hb⟩⟩ := stage_pair_child R M history hsu hu hpu
  have hj' := omega_trans R M j (succ R M i) hj hsu
  have hk' := omega_trans R M k (succ R M i) hk hsu
  exact ⟨history_mono R M history hp hH (fun g hg => omega_trans R M g j hg hj') _ ha,
    history_mono R M history hq hH (fun g hg => omega_trans R M g k hg hk') _ hb⟩

/-- Unlike the negative external adequacy result, this classifies every
internally admitted formula code. No standard-code extraction is used. -/
theorem shape_of_raw_books {n} (Ω H S : Fin n) (τ B : Fin 5 → Fin n) (ρ : Fin n → A)
    (hω : ρ Ω=omega R M)
    (hH : realize R (TarskiSyntax.hierarchyValueAt Ω H) ρ)
    (hS : realize R (TarskiSyntax.syntaxNodesAt Ω H S τ) ρ)
    (hD : realize R (TarskiSyntax.declarationBookAt Ω S τ B) ρ) :
    sub R (ρ S) (ρ H) ∧ ∀ a, R a (ρ S) → Cases R M (ρ S) a (ρ ∘ τ) (ρ ∘ B) := by
  obtain ⟨f,history,hF⟩ := hierarchy_value_of_realize R M Ω H ρ hH
  rw [hω] at history hF
  have hs := syntaxNodes_of_realize R M Ω H S τ ρ hS
  refine ⟨fun a ha => ((hs a).1 ha).1,?_⟩
  intro a ha
  obtain ⟨hHa,C,hCa,hC⟩ := (hs a).1 ha
  have child {x : A} (h₀ : R x (ρ H)) (h₁ : R x C) : R x (ρ S) :=
    (hs x).2 ⟨h₀,C,h₁,hC⟩
  rcases hD with ⟨eq,mem,neg,conj,ex⟩
  rcases hC a hCa with ⟨i,hi,j,hj,he⟩|⟨i,hi,j,hj,he⟩|⟨x,hx,he⟩|⟨x,hx,y,hy,he⟩|⟨x,hx,he⟩
  · exact .inl ⟨i,j,binary_decl_of_table R M _ _ _ _ ρ eq ha hi hj he⟩
  · exact .inr (.inl ⟨i,j,binary_decl_of_table R M _ _ _ _ ρ mem ha hi hj he⟩)
  · have hx' := child (history_omega_pair_children R M history hF (he ▸ hHa)).2 hx
    exact .inr (.inr (.inl ⟨x,hx',he,unary_decl_of_table R M _ _ _ _ ρ neg ha hx' he⟩))
  · have hp := (history_omega_pair_children R M history hF (he ▸ hHa)).2
    have hp' := history_omega_pair_children R M history hF hp
    have hx' := child hp'.1 hx
    have hy' := child hp'.2 hy
    exact .inr (.inr (.inr (.inl ⟨x,y,hx',hy',he,binary_decl_of_table R M _ _ _ _ ρ conj ha hx' hy' he⟩)))
  · have hx' := child (history_omega_pair_children R M history hF (he ▸ hHa)).2 hx
    exact .inr (.inr (.inr (.inr ⟨x,hx',he,unary_decl_of_table R M _ _ _ _ ρ ex ha hx' he⟩)))

end KaragilaYuan.SyntacticForcingModel.InternalZF.NativeTarski
