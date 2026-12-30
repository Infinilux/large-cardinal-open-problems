import KYOriginal33TarskiFromRaw
import KYOriginal33TarskiInternalInduction

namespace KaragilaYuan.SyntacticForcingModel.InternalZF.NativeTarski

open KYGroundModel GroundHS ZFSyntax InternalSeed InternalLos InternalOmega
open scoped Classical
set_option Elab.async false
universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)

def agreement (S E V W a : A) : Prop :=
  R a S → ∀ r, R r E → (Edge R M V a r ↔ Edge R M W a r)

private noncomputable def agreementDef (S E V W : A) :
    Def R (agreement R M S E V W) :=
  ⟨4,Axioms.imp (.mem 0 1)
    (Axioms.all (Axioms.imp (.mem 0 3)
      (Axioms.equiv (pairMemAt 4 1 0) (pairMemAt 5 1 0)))),
    ![S,E,V,W],fun _ => by
      simp only [agreement,Axioms.realize_all,Axioms.realize_imp,Axioms.realize_equiv,
        realize_pairMemAt_any R M,realize]
      rfl⟩

def Cases (S f : A) (τ B : Fin 5 → A) : Prop :=
  (∃ i j, Triple R M (B 0) f i j) ∨
  (∃ i j, Triple R M (B 1) f i j) ∨
  (∃ a, R a S ∧ f=pair R M (τ 2) a ∧ Edge R M (B 2) f a) ∨
  (∃ a b, R a S ∧ R b S ∧ f=pair R M (τ 3) (pair R M a b) ∧ Triple R M (B 3) f a b) ∨
  (∃ a, R a S ∧ f=pair R M (τ 4) a ∧ Edge R M (B 4) f a)

/-- Shared-domain comparison of literal satisfaction tables. The common
subpool may be the assignments of a literal end submodel, rather than all
externally owned assignments. Crucially, comparisons on nonstandard
formula nodes are proved by separation and Foundation inside the model. -/
theorem native_agreement_on_subpool
    {S E₀ E₁ D L₀ L₁ P₀ P₁ V W f H : A} {τ B : Fin 5 → A}
    (history : LiteralHistory R M (omega R M) f)
    (hH : Edge R M f (omega R M) H)
    (bound : sub R S H)
    (shape : ∀ a, R a S → Cases R M S a τ B)
    (envs : sub R E₀ E₁)
    (looks : ∀ r, R r E₀ → ∀ i x, Triple R M L₀ r i x ↔ Triple R M L₁ r i x)
    (pushes : ∀ r, R r E₀ → ∀ x, R x D → ∃ t, R t E₀ ∧
      (∀ u, R u E₀ → (Triple R M P₀ r x u ↔ u=t)) ∧
      (∀ u, R u E₁ → (Triple R M P₁ r x u ↔ u=t)))
    (vRules : Rules R M ![D,E₀,L₀,P₀,V,B 0,B 1,B 2,B 3,B 4])
    (wRules : Rules R M ![D,E₁,L₁,P₁,W,B 0,B 1,B 2,B 3,B 4]) :
    ∀ a, R a S → ∀ r, R r E₀ → (Edge R M V a r ↔ Edge R M W a r) := by
  have main := induction_on_omega_history R M (agreementDef R M S E₀ V W) history hH
    (fun i car a hi hc ha ih => by
      intro hS r hr
      have hr' := envs r hr
      rcases shape a hS with ⟨x,y,h⟩|⟨x,y,h⟩|⟨x,hx,he,h⟩|⟨x,y,hx,hy,he,h⟩|⟨x,hx,he,h⟩
      · have hV := vRules.eqRule a x y r h hr
        have hW := wRules.eqRule a x y r h hr'
        exact hV.trans ((exists_congr (fun u => exists_congr (fun v =>
          (looks r hr x u).and ((looks r hr y v).and Iff.rfl)))).trans hW.symm)
      · have hV := vRules.memRule a x y r h hr
        have hW := wRules.memRule a x y r h hr'
        exact hV.trans ((exists_congr (fun u => exists_congr (fun v =>
          (looks r hr x u).and ((looks r hr y v).and Iff.rfl)))).trans hW.symm)
      · have hap : R (pair R M (τ 2) x) car := he ▸ ha
        obtain ⟨j,u,hj,hu,hxu⟩ := (stage_pair_child R M history hi hc hap).2
        exact (vRules.notRule a x r h hr).trans
          ((not_congr (ih j u x hj hu hxu hx r hr)).trans (wRules.notRule a x r h hr').symm)
      · have hap : R (pair R M (τ 3) (pair R M x y)) car := he ▸ ha
        obtain ⟨k,t,hk,ht,hxy⟩ := (stage_pair_child R M history hi hc hap).2
        obtain ⟨⟨j,u,hj,hu,hxu⟩,⟨j',u',hj',hu',hyu'⟩⟩ :=
          stage_pair_child R M history (omega_trans R M k i hk hi) ht hxy
        have hx' := ih j u x (omega_element_transitive R M hi j k hj hk) hu hxu hx r hr
        have hy' := ih j' u' y (omega_element_transitive R M hi j' k hj' hk) hu' hyu' hy r hr
        exact (vRules.andRule a x y r h hr).trans
          ((hx'.and hy').trans (wRules.andRule a x y r h hr').symm)
      · have hap : R (pair R M (τ 4) x) car := he ▸ ha
        obtain ⟨j,u,hj,hu,hxu⟩ := (stage_pair_child R M history hi hc hap).2
        refine (vRules.exRule a x r h hr).trans (Iff.trans ?_ (wRules.exRule a x r h hr').symm)
        constructor
        · rintro ⟨b,t,hb,ht,hpt,hvt⟩
          obtain ⟨t',ht',hp₀,hp₁⟩ := pushes r hr b hb
          have htEq := (hp₀ t ht).1 hpt
          exact ⟨b,t',hb,envs t' ht',(hp₁ t' (envs t' ht')).2 rfl,
            (ih j u x hj hu hxu hx t' ht').1 (htEq ▸ hvt)⟩
        · rintro ⟨b,t,hb,ht,hpt,hwt⟩
          obtain ⟨t',ht',hp₀,hp₁⟩ := pushes r hr b hb
          have htEq := (hp₁ t ht).1 hpt
          exact ⟨b,t',hb,ht',(hp₀ t' ht').2 rfl,(ih j u x hj hu hxu hx t' ht').2 (htEq ▸ hwt)⟩)
  exact fun a ha => main a (bound a ha) ha

end KaragilaYuan.SyntacticForcingModel.InternalZF.NativeTarski
