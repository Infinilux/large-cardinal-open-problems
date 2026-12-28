import KYOriginal33TarskiEnvironment
import KYInternalHierarchy

namespace KaragilaYuan.SyntacticForcingModel.InternalZF.NativeTarski

open KYGroundModel GroundHS ZFSyntax InternalSeed InternalLos InternalOmega
open scoped Classical
set_option Elab.async false
universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)

/-- The literal portable interpretation of the older hierarchy graph. This
does not assert that the model's naturals are externally standard. -/
structure LiteralHistory (θ f : A) : Prop where
  total : ∀ a, R a θ ∨ a=θ → ∃ y, Edge R M f a y
  roll : ∀ a y, Edge R M f a y → ∀ x,
    R x y ↔ ∃ b v, R b a ∧ Edge R M f b v ∧ sub R x v

theorem history_of_realize {n} (θ f : Fin n) (ρ : Fin n → A)
    (h : realize R (InternalHierarchy.hierarchyAt θ f) ρ) :
    LiteralHistory R M (ρ θ) (ρ f) := by
  simp only [InternalHierarchy.hierarchyAt,InternalHierarchy.throughAt,
    InternalHierarchy.subsetAt,Axioms.realize_all,Axioms.realize_imp,
    Axioms.realize_equiv,Axioms.realize_disj,realize,realize_pairAt_any R M,
    realize_pairMemAt_any R M] at h
  exact ⟨h.1,h.2.2⟩

theorem hierarchy_value_of_realize {n} (ω H : Fin n) (ρ : Fin n → A)
    (h : realize R (TarskiSyntax.hierarchyValueAt ω H) ρ) :
    ∃ f, LiteralHistory R M (ρ ω) f ∧ Edge R M f (ρ ω) (ρ H) := by
  change (∃ f, realize R (InternalHierarchy.hierarchyAt ω.succ 0) (extend f ρ) ∧
    realize R (pairMemAt 0 ω.succ H.succ) (extend f ρ)) at h
  obtain ⟨f,hf,hH⟩ := h
  exact ⟨f,history_of_realize R M _ _ _ hf,
    (realize_pairMemAt_any R M _ _ _ _).1 hH⟩

theorem history_mono {θ f a b v w : A} (h : LiteralHistory R M θ f)
    (hv : Edge R M f a v) (hw : Edge R M f b w)
    (hsub : sub R a b) : sub R v w := by
  intro x hx
  obtain ⟨i,t,hi,ht,hs⟩ := (h.roll a v hv x).1 hx
  exact (h.roll b w hw x).2 ⟨i,t,hsub i hi,ht,hs⟩

theorem history_successor_sub {θ f a v w x : A} (h : LiteralHistory R M θ f)
    (hv : Edge R M f a v) (hw : Edge R M f (succ R M a) w)
    (hs : sub R x v) : R x w :=
  (h.roll _ _ hw x).2 ⟨a,v,(mem_succ R M a a).2 (.inl rfl),hv,hs⟩

noncomputable def finiteStage {f : A} (h : LiteralHistory R M (omega R M) f)
    (n : ℕ) : A := (h.total _ (.inl (numeral_mem_omega R M n))).choose

theorem finiteStage_spec {f : A} (h : LiteralHistory R M (omega R M) f)
    (n : ℕ) : Edge R M f (numeral R M n) (finiteStage R M h n) :=
  (h.total _ (.inl (numeral_mem_omega R M n))).choose_spec

theorem finiteStage_mono {f : A} (h : LiteralHistory R M (omega R M) f)
    {i j : ℕ} (hij : i ≤ j) : sub R (finiteStage R M h i) (finiteStage R M h j) := by
  induction hij with
  | refl => exact fun _ hx => hx
  | @step j hj ih =>
    exact fun x hx => history_mono R M h (finiteStage_spec R M h j)
      (finiteStage_spec R M h (j+1)) (fun t ht => (mem_succ R M _ _).2 (.inr ht)) x (ih x hx)

theorem numeral_sub_finiteStage {f : A} (h : LiteralHistory R M (omega R M) f)
    (n : ℕ) : sub R (numeral R M n) (finiteStage R M h n) := by
  induction n with
  | zero => exact fun x hx => (not_mem_zero R M x hx).elim
  | succ n ih =>
    intro x hx
    rcases (mem_succ R M (numeral R M n) x).1 hx with hx|hx
    · subst x
      exact history_successor_sub R M h (finiteStage_spec R M h n)
        (finiteStage_spec R M h (n+1)) ih
    · exact finiteStage_mono R M h (Nat.le_succ _) x (ih x hx)

theorem numeral_mem_finiteStage {f : A} (h : LiteralHistory R M (omega R M) f)
    (n : ℕ) : R (numeral R M n) (finiteStage R M h (n+1)) :=
  history_successor_sub R M h (finiteStage_spec R M h n)
    (finiteStage_spec R M h (n+1)) (numeral_sub_finiteStage R M h n)

theorem pair_mem_finiteStage {f x y : A} (h : LiteralHistory R M (omega R M) f)
    {n : ℕ} (hx : R x (finiteStage R M h n)) (hy : R y (finiteStage R M h n)) :
    R (pair R M x y) (finiteStage R M h (n+2)) := by
  have step {z} (hz : sub R z (finiteStage R M h n)) :
      R z (finiteStage R M h (n+1)) := history_successor_sub R M h
        (finiteStage_spec R M h n) (finiteStage_spec R M h (n+1)) hz
  have hs := step (z:=single R M x) (fun u hu =>
    ((mem_single R M x u).1 hu).symm ▸ hx)
  have hp := step (z:=upair R M x y) (fun u hu =>
    ((mem_upair R M x y u).1 hu).elim (fun e => e.symm ▸ hx) (fun e => e.symm ▸ hy))
  change R (upair R M (single R M x) (upair R M x y)) _
  exact history_successor_sub R M h (finiteStage_spec R M h (n+1))
    (finiteStage_spec R M h (n+2)) (fun u hu =>
      ((mem_upair R M _ _ u).1 hu).elim (fun e => e.symm ▸ hs) (fun e => e.symm ▸ hp))

theorem finiteStage_sub_history_omega {f H : A} (h : LiteralHistory R M (omega R M) f)
    (hH : Edge R M f (omega R M) H) (n : ℕ) :
    sub R (finiteStage R M h n) H :=
  history_mono R M h (finiteStage_spec R M h n) hH
    (fun i hi => omega_trans R M i _ hi (numeral_mem_omega R M n))

end KaragilaYuan.SyntacticForcingModel.InternalZF.NativeTarski
