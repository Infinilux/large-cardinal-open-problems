import YesMetaZFC.Model.Forcing.Truth.Truth

/-! Adapted from YesMetaZFC, Model/Forcing/Truth/Truth.lean at fdf328e5
(Apache-2.0, see NOTICE and LICENSE-YesMetaZFC). Changes: restrict all
quantifiers to a definable class of names. Both the universal test and
the counterexample test are actual ground formulas. The guard can
inspect the name and the three parameters z, R, B. -/
namespace KY.Guarded
open YesMetaZFC YesMetaZFC.SetTheory
open Definitional.Project Model.Forcing Model.Forcing.Internal
universe u v w

structure Guard where
  body : Formula 1 4
  closed : body.FreeClosed

variable (K : Guard)
noncomputable def Admit (M : Structure.{u}) (B R z t : M.Domain) : Prop :=
  Name_d M B t ∧ Formula.satisfies (fenv_l (⟨Fin.elim0, fun _ => t⟩ : Env M 0) B R z t) K.body

noncomputable def slot {n} : Fin 4 → Fin (n+5) :=
  Fin.cases 0 (Fin.cases 2 (Fin.cases 3 (fun _ => 4)))

noncomputable def test {n} : Formula 1 (n+5) :=
  .conj (name_m (.bound 4) .newest) (K.body.rename slot)

theorem testClosed {n} : (test K (n := n)).FreeClosed :=
  ⟨by simp -implicitDefEqProofs, by simp -implicitDefEqProofs [K.closed]⟩

noncomputable def every {n} (φ : Formula 1 (n+5)) : Formula 1 (n+4) :=
  .forallE (.imp (test K) (φ.rename name_shift_l))
noncomputable def someGuard {n} (φ : Formula 1 (n+5)) : Formula 1 (n+4) :=
  .existsE (.conj (test K) (φ.rename name_shift_l))

theorem allClosed {n} (φ : Formula 1 (n+5)) (h : φ.FreeClosed) :
    (every K φ).FreeClosed := ⟨testClosed K,by simp -implicitDefEqProofs [h]⟩
theorem someClosed {n} (φ : Formula 1 (n+5)) (h : φ.FreeClosed) :
    (someGuard K φ).FreeClosed := ⟨testClosed K,by simp -implicitDefEqProofs [h]⟩
section
local notation "AllK" => every K
noncomputable def translate {a} : {n : Nat} → Formula a n → Formula 1 (n + 4)
  | _, .falsum => .falsum
  | _, .truth => .truth
  | _, .mem s t => mem_code_m s t
  | _, .atom .extensionalEq _ ts => eq_code_m (ts 0) (ts 1)
  | _, .atom .subset _ ts => AllK (imp_code_m
      (mem_code_m .newest (ts 0).weaken) (mem_code_m .newest (ts 1).weaken))
  | _, .neg φ => neg_code_m (translate φ)
  | _, .conj φ ψ => .conj (translate φ) (translate ψ)
  | _, .disj φ ψ => neg_code_m (.conj (neg_code_m (translate φ)) (neg_code_m (translate ψ)))
  | _, .imp φ ψ => imp_code_m (translate φ) (translate ψ)
  | _, .iff φ ψ => .conj (imp_code_m (translate φ) (translate ψ))
      (imp_code_m (translate ψ) (translate φ))
  | _, .forallE φ => AllK (translate φ)
  | _, .existsE φ => neg_code_m (AllK (neg_code_m (translate φ)))
termination_by structural _ φ => φ

theoremₛ closed {a n} (φ : Formula a n) (h : φ.FreeClosed) : (translate K φ).FreeClosed := by
  induction φ <;> simp only [translate, Definitional.Formula.FreeClosed] at *
  case mem s t => exact mem_code_m_freeClosed s t h.1 h.2
  case atom r _ ts =>
    cases r
    · balance [eq_code_m_freeClosed, h]
    · exact allClosed K _ (imp_code_m_freeClosed _ _
        (mem_code_m_freeClosed _ _ rfl (by simpa using h 0))
        (mem_code_m_freeClosed _ _ rfl (by simpa using h 1)))
  case neg φ ih => balance [neg_code_m_freeClosed, ih]
  case conj φ ψ ih jh => exact ⟨ih h.1, jh h.2⟩
  case disj φ ψ ih jh =>
    exact neg_code_m_freeClosed _ ⟨neg_code_m_freeClosed _ (ih h.1), neg_code_m_freeClosed _ (jh h.2)⟩
  case imp φ ψ ih jh => exact imp_code_m_freeClosed _ _ (ih h.1) (jh h.2)
  case iff φ ψ ih jh =>
    exact ⟨imp_code_m_freeClosed _ _ (ih h.1) (jh h.2), imp_code_m_freeClosed _ _ (jh h.2) (ih h.1)⟩
  case forallE φ ih => balance [(allClosed K), ih]
  case existsE φ ih => balance [neg_code_m_freeClosed, (allClosed K), ih]


end

section
variable (M : Structure.{u}) (ext : Extensional M) {n : Nat} (B R z : M.Domain)
include ext
theorem testRead (ρ : Env M n) (p x : M.Domain) :
    Formula.satisfies ((fenv_l ρ B R z p).push x) (test K) ↔ Admit K M B R z x := by
  simp only [test, Admit, Formula.satisfies_conj_iff, name_sat_l M ext, Formula.satisfies_rename]
  exact and_congr Iff.rfl (Formula.closed_env_l _ K.closed
    (funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => by
      have : i = 0 := Subsingleton.elim _ _
      subst i
      rfl))))))

theorem everyRead (φ : Formula 1 (n+5)) (ρ : Env M n) (p : M.Domain) :
    Code_d M B R z (every K φ) ρ p ↔
      ∀ x, Admit K M B R z x → Code_d M B R z φ (ρ.push x) p := by
  simp only [Code_d,every,Formula.satisfies_forall_iff,Formula.satisfies_imp_iff,
    testRead K M ext,Formula.satisfies_rename,fenv_name_l M]
theorem someRead (φ : Formula 1 (n+5)) (ρ : Env M n) (p : M.Domain) :
    Code_d M B R z (someGuard K φ) ρ p ↔
      ∃ x, Admit K M B R z x ∧ Code_d M B R z φ (ρ.push x) p := by
  simp only [Code_d,someGuard,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,
    testRead K M ext,Formula.satisfies_rename,fenv_name_l M]
end

variable {M : Structure.{u}} {B R z : M.Domain} {U : M.Domain → Prop}
section
variable (O : Cond_order_d M B R z) (ext : Extensional M) (sep : Sep_schema_d M)
  (hU : Generic_d M B R z U)
include O ext sep hU

private theoremₛ code_eval_neg_l {n} {C : Formula 1 (n + 4)} {ρ : Env M n} {Q : Prop}
    (hC : C.FreeClosed) (h : Eval_d M B R z U (Code_d M B R z C ρ) Q) :
    Eval_d M B R z U (Code_d M B R z (neg_code_m C) ρ) (¬ Q) := by
  have he := funext fun p => propext (code_neg_l M ext B R z C ρ p)
  rw [he]
  balance [eval_neg_sep_l, code_defined_l]

omit O ext sep in
private theoremₛ code_eval_conj_l {n} {C D : Formula 1 (n + 4)} {ρ : Env M n} {P Q : Prop}
    (h : Eval_d M B R z U (Code_d M B R z C ρ) P)
    (k : Eval_d M B R z U (Code_d M B R z D ρ) Q) :
    Eval_d M B R z U (Code_d M B R z (.conj C D) ρ) (P ∧ Q) := by
  have he : Code_d M B R z (.conj C D) ρ = (fun p => Code_d M B R z C ρ p ∧ Code_d M B R z D ρ p) :=
    funext fun _ => propext (Formula.satisfies_conj_iff _ C D)
  rw [he]
  balance [eval_conj_l]

private theoremₛ code_eval_imp_l ..
    (hC) (hD : D.FreeClosed)
    (h k) :
    Eval_d M B R z U (Code_d M B R z (imp_code_m C D) ρ) (P → Q) := by
  have hn := code_eval_neg_l O ext sep hU hD k
  have hc := code_eval_conj_l hU h hn
  have hCD : (Definitional.Formula.conj C (neg_code_m D)).FreeClosed := ⟨hC, neg_code_m_freeClosed _ hD⟩
  refine_balance [eval_congr_l, code_eval_neg_l]
  classical
  simp only [not_and, Classical.not_not]

end

/-- The quantifier domain consists of admitted names. -/
structure Reading {E : Structure.{v}} (V : M.Domain → E.Domain → Prop) : Prop where
  value : ∀ t, Admit K M B R z t → ∃ x, V t x
  cover : ∀ x, ∃ t, Admit K M B R z t ∧ V t x
  unique : ∀ {t x y}, V t x → V t y → x = y
  mem_truth : ∀ {s t x y}, V s x → V t y → ((∃ p, U p ∧ Mem_force_d M B R z p s t) ↔ E.mem x y)
  eq_eval : ∀ {s t x y}, V s x → V t y → Eval_d M B R z U (fun p => Eq_force_d M B R z p s t) (x = y)

noncomputable def Val_env_d {E : Structure.{v}} {n} (V : M.Domain → E.Domain → Prop) (ρ : Env M n) (η : Env E n) : Prop :=
  ∀ t : Term n, V (t.eval ρ) (t.eval η)

private theoremₛ val_env_push_l {E : Structure.{v}} {V : M.Domain → E.Domain → Prop}
    {n} {ρ : Env M n} {η : Env E n} (h : Val_env_d V ρ η)
    {t : M.Domain} {x : E.Domain} (hx : V t x) : Val_env_d V (ρ.push t) (η.push x)
  | .free i => h (.free i)
  | .bound i => Fin.cases hx (fun i => h (.bound i)) i

section
variable (O : Cond_order_d M B R z) (ext : Extensional M) (sep : Sep_schema_d M)
  (hU : Generic_d M B R z U)
  {E : Structure.{v}} {V : M.Domain → E.Domain → Prop}
  (rd : Reading K (B := B) (R := R) (z := z) (U := U) V)
include O ext sep hU rd

private theoremₛ code_eval_all_l {n} {C : Formula 1 (n + 5)} {ρ : Env M n} {Q : (E).Domain → Prop}
    (hC : C.FreeClosed)
    (h : ∀ t, Admit K M B R z t → ∀ x : (E).Domain, V t x →
      Eval_d M B R z U (Code_d M B R z C (ρ.push t)) (Q x)) :
    Eval_d M B R z U (Code_d M B R z (every K C) ρ) (∀ x, Q x) := by
  have he := funext fun p => propext (everyRead K M ext B R z C ρ p)
  rw [he]
  have hd := defined_congr_l (code_defined_l M B R z (every K C) (allClosed K _ hC) ρ)
    (everyRead K M ext B R z C ρ)
  have hc : Defined_d M (fun p => ∃ t, Admit K M B R z t ∧ Neg_d M B R z (Code_d M B R z C (ρ.push t)) p) :=
    defined_congr_l (code_defined_l M B R z (someGuard K (neg_code_m C))
      (someClosed K _ (neg_code_m_freeClosed _ hC)) ρ) (fun p => by
        rw [someRead K M ext]
        exact exists_congr fun t => and_congr_right fun _ => code_neg_l M ext B R z C (ρ.push t) p)
  have hall : Eval_d M B R z U (fun p => ∀ t, Admit K M B R z t → Code_d M B R z C (ρ.push t) p)
      (∀ t, Admit K M B R z t → ∃ x : (E).Domain, V t x ∧ Q x) := by
    refine_balance [eval_all_sep_l]
    intro t ht
    obtain_dep ⟨x, hx⟩ := rd.value t ht
    apply eval_congr_l (h t ht x hx)
    exact ⟨fun hQ => ⟨x, hx, hQ⟩, fun ⟨y, hy, hQ⟩ =>
      (show y = x from rd.unique hy hx) ▸ hQ⟩
  exact eval_congr_l hall ⟨fun h x => by
    obtain_dep ⟨t, ht, hx⟩ := rd.cover x
    obtain_dep ⟨y, hy, hQ⟩ := h t ht
    exact (rd.unique hy hx) ▸ hQ,
   fun h t ht => by obtain_dep ⟨x, hx⟩ := rd.value t ht; exact ⟨x, hx, h x⟩⟩

omit sep hU in
private theoremₛ code_eval_mem_l {n} (s t : Term n) {ρ} {η}
    (hρ : Val_env_d V ρ η) :
    Eval_d M B R z U (Code_d M B R z (mem_code_m s t) ρ) (E.mem (s.eval η) (t.eval η)) := by
  rw [funext fun p => propext (code_mem_l M ext B R z s t ρ p)]
  exact ⟨regular_mem_l O _ _, rd.mem_truth (hρ s) (hρ t)⟩

omit O sep hU in
private theoremₛ code_eval_eq_l .. (s t)
    (hρ) :
    Eval_d M B R z U (Code_d M B R z (eq_code_m s t) ρ) (s.eval η = t.eval η) := by
  rw [funext fun p => propext (code_eq_l M ext B R z s t ρ p)]
  balance [rd.eq_eval, hρ]

/-- Regularity and truth for every formula. -/
theoremₛ truthCore (eE : Extensional E) .. (φ : Formula 1 n) (hφ : φ.FreeClosed)
    (ρ : Env M n) (η : Env E n) (hρ) :
    Eval_d M B R z U (Code_d M B R z (translate K φ) ρ) (Formula.satisfies η φ) := by
  induction φ <;> simp only [Definitional.Formula.FreeClosed] at hφ
  case falsum =>
    simp only [translate, Formula.satisfies_falsum_iff]
    refine ⟨⟨fun _ _ _ _ h => h, fun p hp hn hd => ?_⟩, ?_⟩
    · balance via [hd p (below_refl_l O hp hn)]
    · exact ⟨fun ⟨_, _, h⟩ => h, False.elim⟩
  case truth =>
    simp only [translate, Formula.satisfies_truth_iff]
    exact ⟨⟨fun _ _ _ _ h => h, fun _ _ _ _ => trivial⟩,
      ⟨fun _ => trivial, fun _ => hU.inhabited.elim fun p hp => ⟨p, hp, trivial⟩⟩⟩
  case mem s t =>
    simp only [translate, Formula.satisfies_mem_iff]
    balance [code_eval_mem_l]
  case atom r _ ts =>
    cases r
    · apply eval_congr_l (code_eval_eq_l K ext rd (ts 0) (ts 1) hρ)
      simp only [Formula.satisfies_atom_extensionalEq_iff]
      change ((ts 0).eval η = (ts 1).eval η) ↔ _
      exact ⟨fun h x => congrArg (fun y => (E).mem x y) h |>.to_iff,
        fun h => eE.eq_of_same_members _ _ h⟩
    · simp only [translate, Formula.satisfies_atom_subset_iff]
      change Eval_d M B R z U (Code_d M B R z (every K _) ρ)
        (∀ x : (E).Domain, (E).mem x ((ts 0).eval η) → (E).mem x ((ts 1).eval η))
      have hm (i : Fin 2) : (mem_code_m .newest (ts i).weaken).FreeClosed :=
        mem_code_m_freeClosed _ _ rfl (by simpa using hφ i)
      have hev (i : Fin 2) {t} {x : (E).Domain} (hx : V t x) :
          Eval_d M B R z U (Code_d M B R z (mem_code_m .newest (ts i).weaken) (ρ.push t))
            ((E).mem x ((ts i).eval η)) := by
        simpa only [Definitional.Term.eval_newest, Definitional.Term.eval_weaken] using
          code_eval_mem_l K O ext rd .newest (ts i).weaken (val_env_push_l hρ hx)
      exact code_eval_all_l K O ext sep hU rd (imp_code_m_freeClosed _ _ (hm 0) (hm 1))
        (fun _ _ _ hx => code_eval_imp_l O ext sep hU (hm 0) (hm 1) (hev 0 hx) (hev 1 hx))
  case neg φ ih =>
    simp only [translate, Formula.satisfies_neg_iff]
    balance [code_eval_neg_l, (closed K φ hφ), (ih hφ ρ η hρ)]
  case conj φ ψ ih jh =>
    simp only [translate, Formula.satisfies_conj_iff]
    balance [code_eval_conj_l, ih, hφ.1, jh, hφ.2]
  case disj φ ψ ih jh =>
    have hφ' := closed K φ hφ.1
    have hψ' := closed K ψ hφ.2
    have h := code_eval_conj_l hU (code_eval_neg_l O ext sep hU hφ' (ih hφ.1 ρ η hρ))
      (code_eval_neg_l O ext sep hU hψ' (jh hφ.2 ρ η hρ))
    have hc : (Definitional.Formula.conj (neg_code_m (translate K φ)) (neg_code_m (translate K ψ))).FreeClosed :=
      ⟨neg_code_m_freeClosed _ hφ', neg_code_m_freeClosed _ hψ'⟩
    refine_balance [eval_congr_l, code_eval_neg_l]
    classical
    simp only [Formula.satisfies_disj_iff, not_and, Classical.not_not]
    exact Classical.or_iff_not_imp_left.symm
  case imp φ ψ ih jh =>
    simp only [translate, Formula.satisfies_imp_iff]
    balance [code_eval_imp_l, (closed K φ hφ.1), (closed K ψ hφ.2),
      (ih hφ.1 ρ η hρ), (jh hφ.2 ρ η hρ)]
  case iff φ ψ ih jh =>
    simp only [translate, Formula.satisfies_iff_iff]
    have h := code_eval_imp_l O ext sep hU (closed K φ hφ.1) (closed K ψ hφ.2)
      (ih hφ.1 ρ η hρ) (jh hφ.2 ρ η hρ)
    have k := code_eval_imp_l O ext sep hU (closed K ψ hφ.2) (closed K φ hφ.1)
      (jh hφ.2 ρ η hρ) (ih hφ.1 ρ η hρ)
    exact eval_congr_l (code_eval_conj_l hU h k) ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.mp, h.mpr⟩⟩
  case forallE φ ih =>
    simp only [translate, Formula.satisfies_forall_iff]
    exact code_eval_all_l K O ext sep hU rd (closed K φ hφ)
      (fun t _ x hx => ih hφ (ρ.push t) (η.push x) (val_env_push_l hρ hx))
  case existsE φ ih =>
    have hc := closed K φ hφ
    have h := code_eval_all_l K O ext sep hU rd (neg_code_m_freeClosed _ hc)
      (fun t _ x hx => code_eval_neg_l O ext sep hU hc
        (ih hφ (ρ.push t) (η.push x) (val_env_push_l hρ hx)))
    refine_balance [eval_congr_l, code_eval_neg_l, allClosed K, neg_code_m_freeClosed]
    classical
    simp only [Formula.satisfies_exists_iff, Classical.not_forall, Classical.not_not]

end


end KY.Guarded
