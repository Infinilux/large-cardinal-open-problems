import KYCanonicalDecoder
import KYGroundHSFormula

/-! Actual successful decoding is internally expressible over the coded
ground without quantifying over ambient names. The formula checks that
all reachable root codes consist of correctly labelled pairs. -/

namespace KYGroundModel.CanonicalDecoder

open KYForcingNames
open GroundDischarge GroundHS
open KaragilaYuan.InternalLos
open scoped Classical

universe u
variable {P : Type u}

def RootLabelled (C : CodedGround P) (a : ZFSet.{u}) : Prop :=
  ∀ z ∈ a, ∃ p : P, ∃ b : ZFSet.{u}, z = ZFSet.pair (C.condCode p) b

/-- Success of the actual recursive decoder equals a syntax-only
well-formedness test on all code descendants. -/
theorem decode_success_iff_labels (enc : P → ZFSet.{u}) (inj : Function.Injective enc)
    (M : Set ZFSet.{u}) (hM : ∀ {a b}, a ∈ b → b ∈ M → a ∈ M) (a : ZFSet.{u}) :
    (∃ x, decode enc inj a = some x) ↔
      ∀ b, CodeReach (codedGround enc inj M hM) a b → RootLabelled (codedGround enc inj M hM) b := by
  let C := codedGround enc inj M hM
  have hC : PowerNames.NoJunk C := codedGround_noJunk enc inj M hM
  constructor
  · rintro ⟨x, hx⟩ b hr z hz
    obtain ⟨y, hy, _⟩ := reach_decode C hC hx hr
    obtain ⟨p, c, w, he, _⟩ := hC hy z hz
    exact ⟨p, c, he⟩
  · have hWF : WellFounded (fun b a : ZFSet.{u} ↦ b.rank < a.rank) :=
      InvImage.wf ZFSet.rank wellFounded_lt
    induction a using hWF.induction with
    | h a ih =>
      intro h
      apply (decode_complete_iff enc inj a).mpr
      intro z hz
      obtain ⟨p, b, he⟩ := h a .refl z hz
      have hp : ZFSet.pair (enc p) b ∈ a := he ▸ hz
      have edge : CodeChild C a b := ⟨p, hp⟩
      have h' (c : ZFSet.{u}) (hc : CodeReach C b c) : RootLabelled C c :=
        h c ((Relation.ReflTransGen.single edge).trans hc)
      obtain ⟨y, hy⟩ := ih b (child_rank_lt hp) h'
      exact ⟨p, b, y, he, hy⟩

/-- All elements of a root code are pairs with a label in the condition
code set. The mate of the pair is an ordinary ground object. -/
def rootLabelledAt {n : ℕ} (a conditions : Fin n) : Formula n :=
  Axioms.all (Axioms.imp (.mem 0 a.succ)
    (.ex (.and (.mem 0 conditions.succ.succ) (.ex (pairAt 2 1 0)))))

theorem realize_rootLabelledAt (C : CodedGround P) (M : GroundModelZF C) {n : ℕ}
    (a conditions : Fin n) (ρ : Fin n → GroundType C)
    (complete : ∀ p, C.condCode p ∈ (ρ conditions).1)
    (sound : ∀ c ∈ (ρ conditions).1, ∃ p, C.condCode p = c) :
    realize GroundMem (rootLabelledAt a conditions) ρ ↔ RootLabelled C (ρ a).1 := by
  simp only [rootLabelledAt, Axioms.realize_all, Axioms.realize_imp, realize, ground_realize_pairAt C M]
  change (∀ z : GroundType C, GroundMem z (ρ a) → ∃ c : GroundType C,
    GroundMem c (ρ conditions) ∧ ∃ b : GroundType C, z.1 = ZFSet.pair c.1 b.1) ↔ _
  constructor
  · intro h z hz
    let zg : GroundType C := ⟨z, C.transitive hz (ρ a).2⟩
    obtain ⟨c, hc, b, he⟩ := h zg hz
    obtain ⟨p, hp⟩ := sound c.1 hc
    exact ⟨p, b.1, hp.symm ▸ he⟩
  · intro h z hz
    obtain ⟨p, b, he⟩ := h z.1 hz
    let c : GroundType C := ⟨C.condCode p, C.transitive (complete p) (ρ conditions).2⟩
    change z.1 ∈ (ρ a).1 at hz
    have hb : b ∈ C.ground := (pair_components_ground C (ρ a).2 (he ▸ hz)).2
    exact ⟨c, complete p, ⟨b, hb⟩, he⟩

/-- Ground formula for the domain of the canonical decoder. -/
def decodesAt {n : ℕ} (a conditions : Fin n) : Formula n :=
  Axioms.all (Axioms.imp (reachAt a.succ 0 conditions.succ) (rootLabelledAt 0 conditions.succ))

/-- Exact internal decoder guard. Quantifiers range only over actual
ground sets, and the formula does not mention the ambient type Name. -/
theorem realize_decodesAt (enc : P → ZFSet.{u}) (inj : Function.Injective enc)
    (M : Set ZFSet.{u}) (hM : ∀ {a b}, a ∈ b → b ∈ M → a ∈ M)
    (G : GroundModelZF (codedGround enc inj M hM))
    {n : ℕ} (a conditions : Fin n) (ρ : Fin n → GroundType (codedGround enc inj M hM))
    (complete : ∀ p, enc p ∈ (ρ conditions).1)
    (sound : ∀ c ∈ (ρ conditions).1, ∃ p, enc p = c) :
    realize GroundMem (decodesAt a conditions) ρ ↔ ∃ x, decode enc inj (ρ a).1 = some x := by
  let C := codedGround enc inj M hM
  rw [decode_success_iff_labels enc inj M hM]
  simp only [decodesAt, Axioms.realize_all, Axioms.realize_imp]
  have hReach (b : GroundType C) :
      realize GroundMem (reachAt a.succ 0 conditions.succ) (extend b ρ) ↔ CodeReach C (ρ a).1 b.1 :=
    realize_reachAt C G _ _ _ (extend b ρ) complete sound
  have hLabel (b : GroundType C) :
      realize GroundMem (rootLabelledAt 0 conditions.succ) (extend b ρ) ↔ RootLabelled C b.1 :=
    realize_rootLabelledAt C G _ _ (extend b ρ) complete sound
  constructor
  · intro h b hb
    let b' : GroundType C := ⟨b, reach_ground C (ρ a).2 hb⟩
    exact (hLabel b').mp (h b' ((hReach b').mpr hb))
  · intro h b hb
    exact (hLabel b).mpr (h b.1 ((hReach b).mp hb))

#print axioms decode_success_iff_labels
#print axioms realize_decodesAt

end KYGroundModel.CanonicalDecoder
