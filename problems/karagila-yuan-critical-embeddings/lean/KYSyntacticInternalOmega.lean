import KYSyntacticInternalZF
import KYGroundOrbitReplacement

set_option Elab.async false

/-! The actual internally least inductive set of an arbitrary membership
model of ZF. Induction below is for every standard formula with parameters;
the represented naturals are not assumed externally standard. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalOmega
open InternalLos
open KYGroundModel ZFSyntax
open KYGroundModel.GroundOrbit (relabel realize_relabel)
open InternalZF

universe u
variable {A : Type u} (R : A → A → Prop) (Z : WModelOfZF R)

noncomputable def zero : A := ((Axioms.realize_axEmpty _).1 (Z _ .empty)).choose
theorem not_mem_zero (a : A) : ¬ R a (zero R Z) :=
  ((Axioms.realize_axEmpty _).1 (Z _ .empty)).choose_spec a

noncomputable def succ (a : A) : A := union R Z a (single R Z a)
theorem mem_succ (a x : A) : R x (succ R Z a) ↔ x=a ∨ R x a := by
  rw [succ,mem_union R Z,mem_single R Z,or_comm]

include Z in
theorem not_self (a : A) : ¬ R a a := by
  intro h
  obtain ⟨b,hb,hm⟩ := (Axioms.realize_axFoundation _).1 (Z _ .foundation)
    (single R Z a) ⟨a,(mem_single R Z a a).2 rfl⟩
  have e : b=a := (mem_single R Z a b).1 hb
  exact hm b (e.symm ▸ h) hb

def successorAt {n : ℕ} (a b : Fin n) : Formula n :=
  Axioms.all (Axioms.equiv (.mem 0 b.succ)
    (Axioms.disj (.eq 0 a.succ) (.mem 0 a.succ)))

theorem realize_successorAt {n : ℕ} (a b : Fin n) (ρ : Fin n → A) :
    realize R (successorAt a b) ρ ↔ ρ b = succ R Z (ρ a) := by
  simp only [successorAt,Axioms.realize_all,Axioms.realize_equiv,Axioms.realize_disj,realize]
  change (∀ x, R x (ρ b) ↔ x=ρ a ∨ R x (ρ a)) ↔ _
  exact ⟨fun h => InternalZF.ext R Z _ _ (fun x => (h x).trans (mem_succ R Z _ _).symm),
    fun h x => h.symm ▸ mem_succ R Z _ x⟩

def Inductive (t : A) : Prop :=
  R (zero R Z) t ∧ ∀ a, R a t → R (succ R Z a) t

def inductiveAt {n : ℕ} (t z : Fin n) : Formula n :=
  .and (.mem z t) (Axioms.all (Axioms.imp (.mem 0 t.succ)
    (.ex (.and (.mem 0 t.succ.succ) (successorAt 1 0)))))

theorem realize_inductiveAt {n : ℕ} (t z : Fin n) (ρ : Fin n → A)
    (zeroAt : ρ z=zero R Z) :
    realize R (inductiveAt t z) ρ ↔ Inductive R Z (ρ t) := by
  simp only [inductiveAt,realize,Axioms.realize_all,Axioms.realize_imp,realize_successorAt R Z]
  rw [zeroAt]
  refine Iff.rfl.and ⟨?_,?_⟩
  · intro h x hx
    obtain ⟨y,hy,e⟩ := h x hx
    have eq : y=succ R Z x := e
    exact eq ▸ hy
  · intro h x hx
    exact ⟨_,h x hx,rfl⟩

theorem exists_inductive : ∃ t, Inductive R Z t := by
  obtain ⟨t,⟨e,he,he0⟩,h⟩ := (PowerNames.Pure.realize_axInfinity R).1 (Z _ .infinity)
  have he' : e=zero R Z := InternalZF.ext R Z _ _ (fun x =>
    ⟨fun hx => (he0 x hx).elim,fun hx => (not_mem_zero R Z x hx).elim⟩)
  refine ⟨t,he' ▸ he,fun x hx => ?_⟩
  obtain ⟨y,hy,hyE⟩ := h x hx
  have eq : y=succ R Z x := InternalZF.ext R Z _ _ (fun z => (hyE z).trans (mem_succ R Z x z).symm)
  exact eq ▸ hy

noncomputable def container : A := (exists_inductive R Z).choose
theorem container_inductive : Inductive R Z (container R Z) := (exists_inductive R Z).choose_spec

noncomputable def omegaPredicate : InternalZF.Def R (fun a => ∀ t, Inductive R Z t → R a t) where
  n := 1
  formula := Axioms.all (Axioms.imp (inductiveAt 0 2) (.mem 1 0))
  env := fun _ => zero R Z
  exact := by
    intro a
    simp only [Axioms.realize_all,Axioms.realize_imp,realize]
    exact forall_congr' (fun t => imp_congr (realize_inductiveAt R Z 0 2
      (extend t (extend a (fun _ => zero R Z))) rfl) Iff.rfl)

noncomputable def omega : A := InternalZF.sep R Z (container R Z) (omegaPredicate R Z)

theorem mem_omega (a : A) : R a (omega R Z) ↔ ∀ t, Inductive R Z t → R a t := by
  rw [omega,InternalZF.mem_sep R Z]
  exact ⟨And.right,fun h => ⟨h _ (container_inductive R Z),h⟩⟩

theorem omega_inductive : Inductive R Z (omega R Z) := by
  refine ⟨(mem_omega R Z _).2 (fun _ h => h.1),fun a ha => ?_⟩
  exact (mem_omega R Z _).2 (fun t ht => ht.2 a ((mem_omega R Z a).1 ha t ht))

theorem induction_def {f : A → Prop} (definition : InternalZF.Def R f)
    (base : f (zero R Z)) (step : ∀ a, R a (omega R Z) → f a → f (succ R Z a)) :
    ∀ a, R a (omega R Z) → f a := by
  let T := InternalZF.sep R Z (omega R Z) definition
  have hT : Inductive R Z T := by
    refine ⟨(mem_sep R Z _ definition _).2 ⟨(omega_inductive R Z).1,base⟩,?_⟩
    intro a ha
    obtain ⟨hma,hfa⟩ := (mem_sep R Z _ definition a).1 ha
    exact (mem_sep R Z _ definition _).2 ⟨(omega_inductive R Z).2 a hma,step a hma hfa⟩
  intro a ha
  exact ((mem_sep R Z _ definition a).1 ((mem_omega R Z a).1 ha T hT)).2

theorem induction_formula {n : ℕ} (φ : Formula (n+1)) (ρ : Fin n → A)
    (base : realize R φ (extend (zero R Z) ρ))
    (step : ∀ a, R a (omega R Z) → realize R φ (extend a ρ) →
      realize R φ (extend (succ R Z a) ρ)) :
    ∀ a, R a (omega R Z) → realize R φ (extend a ρ) :=
  induction_def R Z ⟨n,φ,ρ,fun _ => Iff.rfl⟩ base step

theorem omega_trans (a n : A) (ha : R a n) (hn : R n (omega R Z)) :
    R a (omega R Z) := by
  let φ : Formula 2 := Axioms.all (Axioms.imp (.mem 0 1) (.mem 0 2))
  have defn (x : A) : realize R φ (extend x (fun _ => omega R Z)) ↔
      ∀ y, R y x → R y (omega R Z) := by simp only [φ,Axioms.realize_all,Axioms.realize_imp,realize]; rfl
  exact ((defn n).1 (induction_formula R Z φ (fun _ => omega R Z)
    ((defn _).2 (fun y hy => (not_mem_zero R Z y hy).elim)) (fun x hx ih => (defn _).2 (by
      intro y hy
      rcases (mem_succ R Z _ _).1 hy with rfl | hy
      · exact hx
      · exact (defn _).1 ih y hy)) n hn)) a ha

theorem zero_in_succ_of_omega (n : A) (hn : R n (omega R Z)) :
    R (zero R Z) (succ R Z n) := by
  let φ : Formula 2 := .ex (.and (successorAt 1 0) (.mem 2 0))
  have defn (x : A) : realize R φ (extend x (fun _ => zero R Z)) ↔ R (zero R Z) (succ R Z x) := by
    simp only [φ,realize,realize_successorAt R Z]
    exact ⟨fun ⟨a,e,ha⟩ => e ▸ ha,fun h => ⟨_,rfl,h⟩⟩
  exact (defn n).1 (induction_formula R Z φ (fun _ => zero R Z)
    ((defn _).2 ((mem_succ R Z _ _).2 (.inl rfl))) (fun x _ ih =>
      (defn _).2 ((mem_succ R Z _ _).2 (.inr ((defn x).1 ih)))) n hn)

theorem succ_mem_succ_of_omega (i n : A) (hi : R i n) (hn : R n (omega R Z)) :
    R (succ R Z i) (succ R Z n) := by
  let inner : Formula 2 := .ex (.ex (.and (successorAt 2 1)
    (.and (successorAt 3 0) (.mem 1 0))))
  let φ : Formula 1 := Axioms.all (Axioms.imp (.mem 0 1) inner)
  have defn (x : A) : realize R φ (extend x Fin.elim0) ↔
      ∀ y, R y x → R (succ R Z y) (succ R Z x) := by
    simp only [φ,Axioms.realize_all,Axioms.realize_imp,inner,realize,realize_successorAt R Z]
    exact forall_congr' (fun y => imp_congr_right (fun _ =>
      ⟨fun ⟨a,b,e₁,e₂,h⟩ => e₁ ▸ e₂ ▸ h,fun h => ⟨_,_,rfl,rfl,h⟩⟩))
  have all := induction_formula R Z φ Fin.elim0
    ((defn _).2 (fun y hy => (not_mem_zero R Z y hy).elim)) (fun x _ ih =>
      (defn _).2 (by
        intro y hy
        rcases (mem_succ R Z _ _).1 hy with rfl | hy
        · exact (mem_succ R Z _ _).2 (.inl rfl)
        · exact (mem_succ R Z _ _).2 (.inr ((defn x).1 ih y hy)))) n hn
  exact (defn n).1 all i hi

#print axioms omega_inductive
#print axioms induction_formula
#print axioms omega_trans
#print axioms succ_mem_succ_of_omega
end KaragilaYuan.SyntacticForcingModel.InternalOmega
