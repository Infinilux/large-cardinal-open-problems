import KYSyntacticForcingModel

set_option quotPrecheck false

/-! Standard forcing reflection for arbitrary countable syntactic term models.
Only atomic density regularity is required. -/
namespace KaragilaYuan.SyntacticForcingModel
open Set InternalLos
open KYGroundModel KYGroundModel.Axioms
open KYForcingNames.Atomic (DenseBelow GenericOver)

universe u v
variable {P : Type u} {A : Type v} [Preorder P] (B : Frame P A)

/-- Regularity is only an atomic condition. All compound standard forcing
formulas inherit it, independently of generic existence. -/
structure AtomicRegular : Prop where
  eq : ∀ (p : P) (a b : A), DenseBelow {q | B.eqF q a b} p → B.eqF p a b
  mem : ∀ (p : P) (a b : A), DenseBelow {q | B.memF q a b} p → B.memF p a b

theorem force_regular (hReg : AtomicRegular B) {n : ℕ} (φ : Formula n)
    (p : P) (ρ : Fin n → A) :
    DenseBelow {q | Force B φ q ρ} p → Force B φ p ρ := by
  induction φ generalizing p with
  | eq i j => exact hReg.eq p (ρ i) (ρ j)
  | mem i j => exact hReg.mem p (ρ i) (ρ j)
  | and a b ia ib =>
    intro h
    have hd a₀ (ha : ∀ s : P, Force B (.and a b) s ρ → Force B a₀ s ρ) :
        DenseBelow {q | Force B a₀ q ρ} p := by
      intro s hs
      obtain ⟨t,ht,h⟩ := h s hs
      exact ⟨t,ht,ha t h⟩
    exact ⟨ia p ρ (hd a (fun _ h => h.1)),ib p ρ (hd b (fun _ h => h.2))⟩
  | not a _ =>
    intro h q hqp hq
    obtain ⟨r,hr,h⟩ := h q hqp
    exact h r le_rfl (force_mono B a ρ hr hq)
  | ex a _ =>
    intro h q hqp
    obtain ⟨r,hr,he⟩ := h q hqp
    obtain ⟨s,hs,a,ha⟩ := he r le_rfl
    exact ⟨s,hs.trans hr,a,ha⟩

/-- Over countable condition and name carriers, a fixed standard formula
is forced exactly when it holds in every generic term model through p.
The reverse implication is not a separate forcing-truth assumption. -/
theorem force_iff_all_generic_realize [Countable P] [Countable A] (reg : AtomicRegular B)
    {n : ℕ} (φ : Formula n) (p : P) (ρ : Fin n → A) :
    Force B φ p ρ ↔ ∀ F : Set P, ∀ hF : GenericOver (obligations B) F,
      p∈F → realize (genericMem B F hF) φ (classOf B F hF ∘ ρ) := by
  constructor
  · intro hp F hF h
    exact (truth B F hF φ ρ).1 ⟨p,h,hp⟩
  · intro hall
    apply force_regular B reg φ p ρ
    intro q hqp
    by_contra! hb
    obtain ⟨F,hq,hF⟩ := generic_countable B q
    obtain ⟨r,hr,ha⟩ := (truth B F hF φ ρ).2 (hall F hF (hF.up hq hqp))
    obtain ⟨s,_,hsq,hsr⟩ := hF.directed hq hr
    exact hb s hsq (force_mono B φ ρ hsr ha)


#print axioms force_iff_all_generic_realize
end KaragilaYuan.SyntacticForcingModel
