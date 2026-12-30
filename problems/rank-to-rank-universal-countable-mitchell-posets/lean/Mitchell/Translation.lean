import Mitchell.Operations

/-! # Translating the full rank language to bounded membership formulas -/
namespace Mitchell.Ladder
open V
universe u

variable {A : Ladder.{u}}

def CTerm (A : Ladder.{u}) (t : A.Carrier → A.Carrier) :=
  ∃ R : V.{u} → V.{u} → V.{u} → Prop, Ternary R ∧
    ∀ x y, R A.D (A.inc x) (A.inc y) ↔ t x = y

def CForm (A : Ladder.{u}) (p : A.Carrier → Prop) :=
  ∃ R : V.{u} → V.{u} → Prop, Binary R ∧ ∀ x, R A.D (A.inc x) ↔ p x

variable {s t : A.Carrier → A.Carrier} {p q : A.Carrier → Prop}

theorem CTerm.unary (ht : CTerm A t) {R} (hr : Ternary R)
    {F : A.Carrier → A.Carrier}
    (he : ∀ x y, R A.D (A.inc x) (A.inc y) ↔ F x = y) :
    CTerm A (fun x => F (t x)) := by
  obtain ⟨T, hb, hc⟩ := ht
  refine ⟨fun D x y => ∃ z, z ∈ᵥ D ∧ T D x z ∧ R D z y, ?_, ?_⟩
  · intro _ _ _ _ hd hx hy
    apply BD.some hd
    exact (hb hd.old hx.old .new).and (hr hd.old .new hy.old)
  · intro x y
    constructor
    · rintro ⟨z, hz, h₁, h₂⟩
      obtain ⟨u, rfl⟩ := A.exists_inc hz
      dsimp only
      rw [(hc x u).mp h₁]
      exact (he u y).mp h₂
    · intro e
      exact ⟨_, A.inside _, (hc x _).mpr rfl, (he _ _).mpr e⟩

theorem CTerm.binary (hs : CTerm A s) (ht : CTerm A t) {R} (hr : Quaternary R)
    {F : A.Carrier → A.Carrier → A.Carrier}
    (he : ∀ x y z, R A.D (A.inc x) (A.inc y) (A.inc z) ↔ F x y = z) :
    CTerm A (fun x => F (s x) (t x)) := by
  obtain ⟨S, hb, hc⟩ := hs
  obtain ⟨T, hd, hf⟩ := ht
  refine ⟨fun D x y => ∃ z, z ∈ᵥ D ∧ ∃ w, w ∈ᵥ D ∧ S D x z ∧ T D x w ∧ R D z w y, ?_, ?_⟩
  · intro _ _ _ _ hD hx hy
    apply BD.some hD
    apply BD.some hD.old
    exact (hb hD.old.old hx.old.old Var.new.old).and ((hd hD.old.old hx.old.old .new).and
      (hr hD.old.old Var.new.old .new hy.old.old))
  · intro x y
    constructor
    · rintro ⟨z,hz,w,hw,h₁,h₂,h₃⟩
      obtain ⟨u, rfl⟩ := A.exists_inc hz
      obtain ⟨v, rfl⟩ := A.exists_inc hw
      dsimp only
      rw [(hc x u).mp h₁, (hf x v).mp h₂]
      exact (he _ _ _).mp h₃
    · intro e
      exact ⟨_, A.inside _, _, A.inside _, (hc x _).mpr rfl, (hf x _).mpr rfl, (he _ _ _).mpr e⟩

theorem code_term (ht : Term t) : CTerm A t := by
  induction ht with
  | var =>
    exact ⟨fun _ x y => x = y, fun _ hx hy => BD.eq hx hy,
      fun _ _ => ⟨fun e => A.inc_inj e, congrArg _⟩⟩
  | left _ ih => exact ih.unary bd_left A.code_left
  | right _ ih => exact ih.unary bd_right A.code_right
  | pair _ _ ih ik =>
    exact ih.binary ik (R := fun _ x y z => op x y = z)
      (fun _ hx hy hz => bd_op hx hy hz) A.op_eq
  | ev _ _ ih ik => exact ih.binary ik bd_eval A.code_eval

theorem CTerm.atom (hs : CTerm A s) (ht : CTerm A t) {R} (hr : Binary R) :
    CForm A (fun x => R (A.inc (s x)) (A.inc (t x))) := by
  obtain ⟨S, hb, hc⟩ := hs
  obtain ⟨T, hd, hf⟩ := ht
  refine ⟨fun D x => ∃ z, z ∈ᵥ D ∧ ∃ w, w ∈ᵥ D ∧ S D x z ∧ T D x w ∧ R z w, ?_, ?_⟩
  · intro _ _ _ hD hx
    apply BD.some hD
    apply BD.some hD.old
    exact (hb hD.old.old hx.old.old Var.new.old).and ((hd hD.old.old hx.old.old .new).and
      (hr Var.new.old .new))
  · intro x
    constructor
    · rintro ⟨z,hz,w,hw,h₁,h₂,h₃⟩
      obtain ⟨u, rfl⟩ := A.exists_inc hz
      obtain ⟨v, rfl⟩ := A.exists_inc hw
      rw [(hc x u).mp h₁, (hf x v).mp h₂]
      exact h₃
    · intro e
      exact ⟨_, A.inside _, _, A.inside _, (hc x _).mpr rfl, (hf x _).mpr rfl, e⟩

theorem CForm.subst (hp : CForm A p) (ht : CTerm A t) : CForm A (fun x => p (t x)) := by
  obtain ⟨P, hb, hc⟩ := hp
  obtain ⟨T, hd, hf⟩ := ht
  refine ⟨fun D x => ∃ z, z ∈ᵥ D ∧ T D x z ∧ P D z, ?_, ?_⟩
  · intro _ _ _ hD hx
    apply BD.some hD
    exact (hd hD.old hx.old .new).and (hb hD.old .new)
  · intro x
    constructor
    · rintro ⟨z,hz,h₁,h₂⟩
      obtain ⟨u,rfl⟩ := A.exists_inc hz
      rw [(hf x u).mp h₁]
      exact (hc _).mp h₂
    · intro h
      exact ⟨_, A.inside _, (hf x _).mpr rfl, (hc _).mpr h⟩

theorem CForm.neg (hp : CForm A p) : CForm A (fun x => ¬ p x) := by
  obtain ⟨P, h, e⟩ := hp
  exact ⟨fun D x => ¬ P D x, fun hd hx => (h hd hx).neg, fun x => not_congr (e x)⟩

theorem CForm.existsPair (hp : CForm A p) : CForm A (fun x => ∃ y, p ⟪x, y⟫) := by
  obtain ⟨P, h, e⟩ := hp
  refine ⟨fun D x => ∃ y, y ∈ᵥ D ∧ ∃ z, z ∈ᵥ D ∧ op x y = z ∧ P D z, ?_, ?_⟩
  · intro _ _ _ hd hx
    apply BD.some hd
    apply BD.some hd.old
    exact (bd_op hx.old.old Var.new.old .new).and (h hd.old.old .new)
  · intro x
    constructor
    · rintro ⟨y,hy,_,_,rfl,he⟩
      obtain ⟨u,rfl⟩ := A.exists_inc hy
      rw [← pair_inc] at he
      exact ⟨u, (e _).mp he⟩
    · rintro ⟨y,hy⟩
      exact ⟨_, A.inside y, _, A.inside (A.pair x y), (A.pair_inc x y).symm, (e _).mpr hy⟩

theorem code_formula (h : FO p) : CForm A p := by
  induction h with
  | mem ht hu =>
    exact (code_term ht).atom (code_term hu) (R := V.el) (fun a b => BD.mem a b)
  | @eq s t hs ht =>
    have he : (fun x => s x = t x) = (fun x => A.inc (s x) = A.inc (t x)) :=
      funext fun x => propext ⟨congrArg _, fun e => A.inc_inj e⟩
    rw [he]
    exact (code_term hs).atom (code_term ht) (R := Eq) (fun a b => BD.eq a b)
  | and _ _ ih ik =>
    obtain ⟨P, h, e⟩ := ih
    obtain ⟨Q, k, d⟩ := ik
    exact ⟨fun D x => P D x ∧ Q D x, fun a b => (h a b).and (k a b),
      fun x => and_congr (e x) (d x)⟩
  | imp _ _ ih ik =>
    obtain ⟨P, h, e⟩ := ih
    obtain ⟨Q, k, d⟩ := ik
    exact ⟨fun D x => P D x → Q D x, fun a b => (h a b).imp (k a b),
      fun x => imp_congr (e x) (d x)⟩
  | iff _ _ ih ik =>
    obtain ⟨P, h, e⟩ := ih
    obtain ⟨Q, k, d⟩ := ik
    exact ⟨fun D x => P D x ↔ Q D x, fun a b => (h a b).iff (k a b),
      fun x => iff_congr (e x) (d x)⟩
  | ex _ ih => simpa only [Rank.left_pair, Rank.right_pair] using ih.existsPair
  | all _ ih => simpa only [Rank.left_pair, Rank.right_pair, not_exists, Classical.not_not]
      using ih.neg.existsPair.neg
  | subst _ ht ih => exact ih.subst (code_term ht)

end Mitchell.Ladder
