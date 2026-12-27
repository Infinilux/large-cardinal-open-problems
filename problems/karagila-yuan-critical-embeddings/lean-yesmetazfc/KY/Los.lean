import KY.Choice

/-!
Adapted from YesMetaZFC NormalUltrapowerTruth.lean and NormalUltrapowerLos.lean
at fdf328e5 (Apache-2.0, see NOTICE and LICENSE-YesMetaZFC).
Changes: ZF, local choice modulo the filter, shrink the large set in the
existential clause, and transfer ZF instead of ZFC. No external representatives
are added to the quotient. The input is a set of internal function graphs.
-/
namespace KY
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal LargeCardinal
universe u
variable {M : Structure.{u}} (hZF : M.Models ZF)
local_alias "hKP" => ZF.modelsKP hZF
local_alias "I" => kp_pair_l (ZF.modelsKP hZF)
section Witness
variable {κ : M.Domain} {U : M.Domain → Prop} (hU : Nu_filter_d κ U)
include hU
omit hU in
/-- 大集外补默认点，内部收集选择给整个 κ 上的真实代表图。 -/
theoremₛ ky_witness_function (mc : ModChoice hZF κ U) {n : Nat} (φ : Formula 0 (n+1)) (hφ : φ.FreeClosed)
    (r : Fin n → Nu_rep_m I κ) (o A : M.Domain)
    (truth : ∀ ξ, M.mem ξ A → Nu_point_d hKP (.existsE φ) r o ξ) :
    ∃ B, U B ∧ ∃ s : Nu_rep_m I κ, ∀ ξ x, M.mem ξ B → M.mem ξ A → Rd_entry_d ξ x s.graph →
      ∃ w : Fin n → M.Domain, (∀ i, Rd_entry_d ξ (w i) (r i).graph) ∧
        Definitional.Semantics.satisfies Semantics.interpretation (⟨Fin.cases x w, fun _ => o⟩ : Env M (n+1)) φ := by
  let ψ : BinarySchema (n+2) := {
    code := closedₛ[⟨⟨⟨rfl, rfl⟩, nu_witness_closed_l φ hφ _ _ _ (fun _ => rfl) rfl rfl⟩,
      ⟨⟨rfl, rfl⟩, by simp -implicitDefEqProofs⟩⟩] .disj
      (.conj (.mem (.bound 1) (.bound 2)) (nu_witness_m φ (fun i => .bound i.succ.succ.succ.succ) (.bound 1) .newest))
      (.conj (.neg (.mem (.bound 1) (.bound 2))) (Formula.extensionalEq .newest (.bound 3))) }
  let ρ : Env M (n+2) := ⟨Fin.cases A (Fin.cases o (fun i => (r i).graph)), fun _ => o⟩
  have read ξ x : ψ.denote ρ ξ x ↔ (M.mem ξ A ∧ ∃ w : Fin n → M.Domain,
      (∀ i, Rd_entry_d ξ (w i) (r i).graph) ∧
      Definitional.Semantics.satisfies Semantics.interpretation (⟨Fin.cases x w, fun _ => o⟩ : Env M (n+1)) φ) ∨
      (¬M.mem ξ A ∧ x = o) := by
    simp only [ψ, schema_eval, Formula.satisfies_disj_iff, Formula.satisfies_conj_iff,
      Formula.satisfies_mem_iff, nu_witness_sat_l hKP, Formula.satisfies_neg_iff,
      Formula.satisfies_extensionalEq_iff_eq hZF.1]
    rfl
  obtain_dep ⟨D, B, f, hd, hf, spec⟩ := mc ψ ρ (fun ξ _ => by
    by_cases hξ : M.mem ξ A
    · obtain_dep ⟨w, hw, x, hx⟩ := truth ξ hξ
      refine ⟨x, (read ξ x).mpr (.inl ⟨hξ, w, hw, ?_⟩)⟩
      have eq : (⟨w, fun _ => o⟩ : Env M n).push x = (⟨Fin.cases x w, fun _ => o⟩ : Env M (n+1)) := by
        apply congrArg (fun b => (⟨b, fun _ => o⟩ : Env M (n+1)))
        exact funext (Fin.cases rfl (fun _ => rfl))
      exact eq ▸ hx
    · exact ⟨o, (read ξ o).mpr (.inr ⟨hξ, rfl⟩)⟩)
  exact ⟨D, hd, ⟨f, hf.1, hf.2.1⟩, fun ξ x hD hξ h => ((read ξ x).mp (spec ξ x hD h)).elim And.right (fun h => (h.1 hξ).elim)⟩

theoremₛ ky_holds_exists (mc : ModChoice hZF κ U) {n : Nat} (φ : Formula 0 (n+1)) (hφ : φ.FreeClosed) (r : Fin n → Nu_rep_m I κ) (o : M.Domain) :
    Nu_holds_d hZF U (.existsE φ) r o ↔ ∃ s : Nu_rep_m I κ, Nu_holds_d hZF U φ (Fin.cases s r) o := by
  constructor
  · rintro ⟨A, hA, truth⟩
    obtain_dep ⟨B, hB, s, values⟩ := ky_witness_function hZF mc φ hφ r o A truth
    obtain ⟨C,hC,ca,cb⟩ := hU.directed A B hA hB
    refine ⟨s, C, hC, fun ξ hξ => ?_⟩
    obtain_dep ⟨x, hx⟩ := s.total_l I (hU.bounds C hC ξ hξ)
    obtain_dep ⟨w, hw, ht⟩ := values ξ x (cb ξ hξ) (ca ξ hξ) hx
    exact ⟨Fin.cases x w, Fin.cases hx hw, ht⟩
  · rintro ⟨s, A, hA, truth⟩
    refine ⟨A, hA, fun ξ hξ => ?_⟩
    obtain_dep ⟨w, hw, ht⟩ := truth ξ hξ
    refine ⟨fun i => w i.succ, fun i => hw i.succ, w 0, ?_⟩
    have eq : (⟨fun i => w i.succ, fun _ => o⟩ : Env M n).push (w 0) = (⟨w, fun _ => o⟩ : Env M (n+1)) := by
      apply congrArg (fun b => (⟨b, fun _ => o⟩ : Env M (n+1)))
      exact funext (Fin.cases rfl (fun _ => rfl))
    exact eq.symm ▸ ht
theoremₛ ky_holds_all (mc : ModChoice hZF κ U) {n : Nat} (φ : Formula 0 (n+1)) (hφ : φ.FreeClosed) (r : Fin n → Nu_rep_m I κ) (o : M.Domain) :
    Nu_holds_d hZF U (.forallE φ) r o ↔ ∀ s : Nu_rep_m I κ, Nu_holds_d hZF U φ (Fin.cases s r) o := by
  have same (w : Fin n → M.Domain) :
      Definitional.Semantics.satisfies Semantics.interpretation (⟨w, fun _ => o⟩ : Env M n) (.forallE φ) ↔
      Definitional.Semantics.satisfies Semantics.interpretation (⟨w, fun _ => o⟩ : Env M n) (.neg (.existsE (.neg φ))) := by
    change (∀ x, _) ↔ ¬ ∃ x, ¬ _
    exact ⟨fun h ⟨x, hx⟩ => hx (h x), fun h x => Classical.byContradiction (fun hx => h ⟨x, hx⟩)⟩
  rw [nu_holds_equiv_l hZF _ _ r o same,
    nu_holds_neg_l hZF hU (.existsE (.neg φ)) hφ,
    ky_holds_exists hZF hU mc (.neg φ) hφ]
  simp only [not_exists, nu_holds_neg_l hZF hU φ hφ, Classical.not_not]

end Witness
theoremₛ ky_los_representatives {κ : M.Domain} {U : M.Domain → Prop} (hU : Nu_filter_d κ U) (mc : ModChoice hZF κ U)
    {Q : Structure.{u}} (q : Nu_rep_m I κ → Q.Domain) (onto : Function.Surjective q)
    (mem : ∀ f g, Q.mem (q f) (q g) ↔ Nu_pred_atom_d I U M.mem f g)
    {n : Nat} (φ : Formula 0 n) (hφ : φ.FreeClosed)
    (r : Fin n → Nu_rep_m I κ) (ρ : Env Q n)
    (values : ∀ i, ρ.bound i = q (r i)) (o : M.Domain) :
    Definitional.Semantics.satisfies Semantics.interpretation ρ φ ↔ Nu_holds_d hZF U φ r o := by
  induction φ <;> simp only [Definitional.Formula.FreeClosed] at hφ
  case truth => exact ⟨fun _ => nu_holds_true_l hZF hU r o, fun _ => True.intro⟩
  case falsum => exact ⟨False.elim, fun h => nu_holds_false_l hZF hU r o h⟩
  case mem s t =>
    cases s with
    | free i => cases hφ.1
    | bound i =>
      cases t with
      | free j => cases hφ.2
      | bound j =>
        change Q.mem (ρ.bound i) (ρ.bound j) ↔ _
        rw [values i, values j]
        exact (mem (r i) (r j)).trans (nu_holds_mem_l hZF hU r o i j).symm
  case atom s h ts => exact (Nat.not_lt_zero _ h).elim
  case neg φ ih =>
    exact (not_congr (ih hφ r ρ values)).trans (nu_holds_neg_l hZF hU φ hφ r o).symm
  case conj φ ψ ih jh =>
    exact (and_congr (ih hφ.1 r ρ values) (jh hφ.2 r ρ values)).trans (nu_holds_and_l hZF hU φ ψ r o).symm
  case disj φ ψ ih jh =>
    exact (or_congr (ih hφ.1 r ρ values) (jh hφ.2 r ρ values)).trans
      (nu_holds_or_l hZF hU φ ψ hφ.1 hφ.2 r o).symm
  case imp φ ψ ih jh =>
    exact (imp_congr (ih hφ.1 r ρ values) (jh hφ.2 r ρ values)).trans
      (nu_holds_imp_l hZF hU φ ψ hφ.1 hφ.2 r o).symm
  case iff φ ψ ih jh =>
    exact (iff_congr (ih hφ.1 r ρ values) (jh hφ.2 r ρ values)).trans
      (nu_holds_iff_l hZF hU φ ψ hφ.1 hφ.2 r o).symm
  case existsE φ ih =>
    apply Iff.trans ?_ (ky_holds_exists hZF hU mc φ hφ r o).symm
    change (∃ a, Definitional.Semantics.satisfies Semantics.interpretation (ρ.push a) φ) ↔ _
    constructor
    · rintro ⟨a,ha⟩
      obtain ⟨s,rfl⟩ := onto a
      exact ⟨s,by balance [Iff.mp, ih, Fin.cases, ρ.push, q, Eq.refl]⟩
    · rintro ⟨s,hs⟩
      exact ⟨q s,by balance [Iff.mpr, ih, Fin.cases, ρ.push, q, Eq.refl]⟩
  case forallE φ ih =>
    apply Iff.trans ?_ (ky_holds_all hZF hU mc φ hφ r o).symm
    change (∀ a, Definitional.Semantics.satisfies Semantics.interpretation (ρ.push a) φ) ↔ _
    constructor
    · intro h s
      balance [Iff.mp, ih, Fin.cases, ρ.push, q, Eq.refl, h]
    · intro h a
      obtain ⟨s,rfl⟩ := onto a
      balance [Iff.mpr, ih, Fin.cases, ρ.push, q, Eq.refl, h]

variable {κ U : M.Domain} (hU : FilterZF.Maximal_d (ℳ := M) κ U)
  (mc : ModChoice hZF κ (fun A => M.mem A U))
local_alias "N" => nu_structure_l (kp_pair_l (ZF.modelsKP hZF)) (And.left hU) hZF
include hU mc

theoremₛ ky_los .. (φ hφ r) (ρ : Env (N) n)
    (values : ∀ i, ρ.bound i = nu_class_l I hU.1 (r i)) (o) :
    Definitional.Semantics.satisfies Semantics.interpretation ρ φ ↔ Nu_holds_d hZF (fun A => M.mem A U) φ r o :=
  ky_los_representatives hZF (nu_filter_l hZF hU) mc (nu_class_l I hU.1)
    (fun a => Quotient.exists_rep a) (fun _ _ => Iff.rfl) φ hφ r ρ values o

/-- 原始商真正外延：纯语言的同前驱公式经 Łoś 回到地面实际相等。 -/
theoremₛ ky_extensional : Extensional (N) := by
  refine ⟨fun q p same => ?_⟩
  induction q using Quotient.inductionOn with
  | h s =>
    induction p using Quotient.inductionOn with
    | h t =>
      obtain ⟨o⟩ := M.nonempty
      let r : Fin 2 → Nu_rep_m I κ := Fin.cases s (Fin.cases t Fin.elim0)
      let ρ : Env (N) 2 := ⟨fun i => nu_class_l I hU.1 (r i), fun _ => nu_class_l I hU.1 s⟩
      let φ : Formula 0 2 := st_eq_m (.bound 0) (.bound 1)
      have raw : Definitional.Semantics.satisfies Semantics.interpretation ρ φ :=
        (source_core_sat_l (Formula.extensionalEq (.bound 0) (.bound 1)) ρ).mpr same
      have holds := (ky_los hZF hU mc φ (st_eq_closed_l _ _ rfl rfl) r ρ
        (fun _ => rfl) o).mp raw
      obtain_dep ⟨a, ha, truth⟩ := holds
      refine_balance [Quotient.sound]
      refine ⟨a, ha, fun z hz => ?_⟩
      obtain_dep ⟨w, hw, h⟩ := truth z hz
      exact ⟨w 0, w 1, hw 0, hw 1, (st_eq_sat_l hZF.1 (⟨w, fun _ => o⟩ : Env M 2) (.bound 0) (.bound 1)).mp h⟩

/-- 普通超幂原始商实际满足地面 ZF；此结论不以任何 N 模型性为输入。 -/
theoremₛ ky_models_zf : (N).Models ZF := by
  refine ⟨ky_extensional hZF hU mc, ?_⟩
  intro sentence hs free
  obtain ⟨o⟩ := M.nonempty
  let r : Fin 0 → Nu_rep_m I κ := Fin.elim0
  let ρ : Env (N) 0 := ⟨Fin.elim0, free⟩
  let φ := source_core_l sentence.formula
  have hφ := source_core_closed_l sentence.formula sentence.freeClosed
  have ground : Definitional.Semantics.satisfies Semantics.interpretation
      (⟨Fin.elim0, fun _ => o⟩ : Env M 0) φ :=
    (source_core_sat_l sentence.formula _).mpr (hZF.2 sentence hs (fun _ => o))
  have holds : Nu_holds_d hZF (fun A => M.mem A U) φ r o :=
    ⟨κ, hU.1.2.1, fun _ _ => ⟨Fin.elim0, fun i => Fin.elim0 i, ground⟩⟩
  exact (source_core_sat_l sentence.formula ρ).mp
    ((ky_los hZF hU mc φ hφ r ρ (fun i => Fin.elim0 i) o).mpr holds)

/-- 常值关系式 J 对全部有限参数原公式初等，不选择一个宿主 J 函数。 -/
theoremₛ ky_elementary .. (φ hφ)
    (ρ : Env M n) (η : Env (N) n)
    (images : ∀ i, Nu_image_d I hU.1 (ρ.bound i) (η.bound i)) :
    Definitional.Semantics.satisfies Semantics.interpretation η φ ↔
      Definitional.Semantics.satisfies Semantics.interpretation ρ φ := by
  obtain_dep ⟨r, hr⟩ := wt_collect_l (α := Nu_rep_m I κ)
    (P := fun i r => Nu_const_d I (ρ.bound i) r ∧ nu_class_l I hU.1 r = η.bound i) images
  obtain ⟨o⟩ := M.nonempty
  apply (ky_los hZF hU mc φ hφ r η (fun i => (hr i).2.symm) o).trans
  constructor
  · rintro ⟨a, ha, truth⟩
    obtain_dep ⟨z, hz⟩ := hU.2.1 a ha
    obtain_dep ⟨w, hw, ht⟩ := truth z hz
    have same : w = ρ.bound := funext fun i =>
      (r i).function.2 z (w i) (ρ.bound i) (hw i) ((hr i).1 z (hU.1.1 a ha z hz))
    balance [Iff.mp, pure_closed_env_l]
  · intro ht
    exact ⟨κ, hU.1.2.1, fun z hz => ⟨ρ.bound,
      fun i => (hr i).1 z hz,
      (pure_closed_env_l φ hφ (ρ := (⟨ρ.bound, fun _ => o⟩ : Env M n)) (η := ρ) rfl).mpr ht⟩⟩

/-- 项目原公式先纯展开，再由同一真实 J 的初等性读取。 -/
theoremₛ ky_project_elementary {n} (φ : Formula 1 n) (hφ : φ.FreeClosed)
    (ρ η images) :
    Formula.satisfies η φ ↔ Formula.satisfies ρ φ :=
  (source_core_sat_l φ η).symm.trans
    ((ky_elementary hZF hU mc (source_core_l φ)
      (source_core_closed_l φ hφ) ρ η images).trans (source_core_sat_l φ ρ))
end KY
