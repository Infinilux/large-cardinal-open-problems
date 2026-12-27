import KYAtomicForcing
import KYHeadGeneric
import KYZFSchemas
import Mathlib.Data.Nat.Pairing

/-! Generic syntactic term models for externally countable, possibly
ill-founded ground structures. No evaluation into ambient ZFSet occurs. -/

namespace KaragilaYuan.SyntacticForcingModel

open InternalLos Set
open KYForcingNames.Atomic (DenseBelow GenericOver globalize globalize_dense)
open scoped Classical

universe u v
variable {P : Type u} {A : Type v} [Preorder P]

/-- Atomic forcing laws on a type of name codes. The names are abstract
ground objects, not assumed externally well-founded. -/
structure Frame (P : Type u) (A : Type v) [Preorder P] where
  eqF : P → A → A → Prop
  memF : P → A → A → Prop
  eqMono : ∀ {p q a b}, p≤q → eqF q a b → eqF p a b
  memMono : ∀ {p q a b}, p≤q → memF q a b → memF p a b
  eqRefl : ∀ p a, eqF p a a
  eqSymm : ∀ {p a b}, eqF p a b → eqF p b a
  eqTrans : ∀ {p a b c}, eqF p a b → eqF p b c → eqF p a c
  memRespect : ∀ {p a a' b b'}, eqF p a a' → eqF p b b' →
    memF p a b → memF p a' b'

def Force (B : Frame P A) : {n : ℕ} → Formula n → P → (Fin n → A) → Prop
  | _, .eq i j, p, ρ => B.eqF p (ρ i) (ρ j)
  | _, .mem i j, p, ρ => B.memF p (ρ i) (ρ j)
  | _, .not φ, p, ρ => ∀ q ≤ p, ¬ Force B φ q ρ
  | _, .and φ ψ, p, ρ => Force B φ p ρ ∧ Force B ψ p ρ
  | _, .ex φ, p, ρ => DenseBelow {q | ∃ a : A, Force B φ q (extend a ρ)} p

theorem force_mono (B : Frame P A) {n} (φ : Formula n) (ρ : Fin n → A)
    {p q : P} (hpq : p≤q) (h : Force B φ q ρ) : Force B φ p ρ := by
  induction φ generalizing p q with
  | eq => exact B.eqMono hpq h
  | mem => exact B.memMono hpq h
  | not φ ih => exact fun r hr => h r (hr.trans hpq)
  | and φ ψ ih₁ ih₂ => exact ⟨ih₁ ρ hpq h.1,ih₂ ρ hpq h.2⟩
  | ex φ ih => exact fun r hr => h r (hr.trans hpq)

def decision (B : Frame P A) {n} (φ : Formula n) (ρ : Fin n → A) : Set P :=
  {p | Force B φ p ρ ∨ Force B (.not φ) p ρ}

theorem decision_dense (B : Frame P A) {n} (φ : Formula n) (ρ : Fin n → A) (p : P) :
    DenseBelow (decision B φ ρ) p := by
  intro q hq
  by_cases h : ∃ r≤q, Force B φ r ρ
  · obtain ⟨r,hr,hf⟩ := h
    exact ⟨r,hr,.inl hf⟩
  · exact ⟨q,le_rfl,.inr (fun r hr hf => h ⟨r,hr,hf⟩)⟩

def witness (B : Frame P A) {n} (φ : Formula (n+1)) (ρ : Fin n → A) : Set P :=
  {p | ∃ a : A, Force B φ p (extend a ρ)}

def obligations (B : Frame P A) : Set (Set P) :=
  {D | (∃ (n : ℕ) (φ : Formula n) (ρ : Fin n → A), D = decision B φ ρ) ∨
       (∃ (n : ℕ) (φ : Formula (n+1)) (ρ : Fin n → A), D = witness B φ ρ)}

section Quotient

variable (B : Frame P A) (F : Set P) (hF : GenericOver (obligations B) F)

def eventualEq (a b : A) : Prop := ∃ p∈F, B.eqF p a b

def eventualMem (a b : A) : Prop := ∃ p∈F, B.memF p a b

def genericSetoid : Setoid A where
  r := eventualEq B F
  iseqv := by
    constructor
    · intro a
      obtain ⟨p,hp⟩ := hF.nonempty
      exact ⟨p,hp,B.eqRefl p a⟩
    · rintro a b ⟨p,hp,he⟩
      exact ⟨p,hp,B.eqSymm he⟩
    · rintro a b c ⟨p,hp,hab⟩ ⟨q,hq,hbc⟩
      obtain ⟨r,hr,hrp,hrq⟩ := hF.directed hp hq
      exact ⟨r,hr,B.eqTrans (B.eqMono hrp hab) (B.eqMono hrq hbc)⟩

abbrev GenericModel := Quotient (genericSetoid B F hF)

def classOf (a : A) : GenericModel B F hF := Quotient.mk (genericSetoid B F hF) a

theorem classOf_eq (a b : A) : classOf B F hF a = classOf B F hF b ↔ eventualEq B F a b :=
  ⟨@Quotient.exact A (genericSetoid B F hF) a b,
    @Quotient.sound A (genericSetoid B F hF) a b⟩

include hF in
private theorem eventualMem_respect {a a' b b' : A}
    (ha : eventualEq B F a a') (hb : eventualEq B F b b') :
    eventualMem B F a b ↔ eventualMem B F a' b' := by
  obtain ⟨p,hp,ha⟩ := ha
  obtain ⟨q,hq,hb⟩ := hb
  obtain ⟨r,hr,hrp,hrq⟩ := hF.directed hp hq
  have hea := B.eqMono hrp ha
  have heb := B.eqMono hrq hb
  constructor
  · rintro ⟨s,hs,hm⟩
    obtain ⟨t,ht,htr,hts⟩ := hF.directed hr hs
    exact ⟨t,ht,B.memRespect (B.eqMono htr hea) (B.eqMono htr heb) (B.memMono hts hm)⟩
  · rintro ⟨s,hs,hm⟩
    obtain ⟨t,ht,htr,hts⟩ := hF.directed hr hs
    exact ⟨t,ht,B.memRespect (B.eqSymm (B.eqMono htr hea))
      (B.eqSymm (B.eqMono htr heb)) (B.memMono hts hm)⟩

/-- Membership of the generic term model, quotiented by forced equality. -/
def genericMem (a b : GenericModel B F hF) : Prop :=
  Quotient.liftOn₂ a b (eventualMem B F)
    (fun _ _ _ _ ha hb => propext (eventualMem_respect B F hF ha hb))

@[simp] theorem class_mem (a b : A) :
    genericMem B F hF (classOf B F hF a) (classOf B F hF b) ↔ eventualMem B F a b := Iff.rfl

private theorem class_extend {n} (ρ : Fin n → A) (a : A) :
    classOf B F hF ∘ extend a ρ = extend (classOf B F hF a) (classOf B F hF ∘ ρ) := by
  funext i
  exact Fin.cases rfl (fun _ => rfl) i

/-- Truth lemma in the quotient with actual first-order quantifiers over
all equivalence classes, not over ambient well-founded values. -/
theorem truth {n} (φ : Formula n) (ρ : Fin n → A) :
    (∃ p∈F, Force B φ p ρ) ↔ realize (genericMem B F hF) φ (classOf B F hF ∘ ρ) := by
  induction φ with
  | eq i j => exact (classOf_eq B F hF _ _).symm
  | mem i j => exact Iff.rfl
  | and φ ψ ih₁ ih₂ =>
    simp only [realize]
    rw [← ih₁ ρ,← ih₂ ρ]
    constructor
    · rintro ⟨p,hp,hφ,hψ⟩
      exact ⟨⟨p,hp,hφ⟩,⟨p,hp,hψ⟩⟩
    · rintro ⟨⟨p,hp,hφ⟩,⟨q,hq,hψ⟩⟩
      obtain ⟨r,hr,hrp,hrq⟩ := hF.directed hp hq
      exact ⟨r,hr,force_mono B φ ρ hrp hφ,force_mono B ψ ρ hrq hψ⟩
  | not φ ih =>
    simp only [realize]
    rw [← ih ρ]
    constructor
    · rintro ⟨p,hp,hn⟩ ⟨q,hq,hpφ⟩
      obtain ⟨r,_,hrp,hrq⟩ := hF.directed hp hq
      exact hn r hrp (force_mono B φ ρ hrq hpφ)
    · intro hn
      obtain ⟨p,hp⟩ := hF.nonempty
      obtain ⟨q,hq,_,hqD⟩ := hF.meet p hp (decision B φ ρ) (.inl ⟨_,φ,ρ,rfl⟩)
        (decision_dense B φ ρ p)
      rcases hqD with h | h
      · exact (hn ⟨q,hq,h⟩).elim
      · exact ⟨q,hq,h⟩
  | ex φ ih =>
    simp only [realize]
    constructor
    · rintro ⟨p,hp,hex⟩
      obtain ⟨q,hq,_,a,ha⟩ := hF.meet p hp (witness B φ ρ) (.inr ⟨_,φ,ρ,rfl⟩) hex
      refine ⟨classOf B F hF a,?_⟩
      rw [← class_extend B F hF]
      exact (ih (extend a ρ)).mp ⟨q,hq,ha⟩
    · rintro ⟨x,hx⟩
      revert hx
      refine Quotient.inductionOn x (fun a hx => ?_)
      change realize (genericMem B F hF) φ
        (extend (classOf B F hF a) (classOf B F hF ∘ ρ)) at hx
      rw [← class_extend B F hF] at hx
      obtain ⟨p,hp,ha⟩ := (ih (extend a ρ)).mpr hx
      exact ⟨p,hp,fun q hqp => ⟨q,le_rfl,a,force_mono B φ (extend a ρ) hqp ha⟩⟩

end Quotient


section GroundCodes

variable {C : Type*} [Countable C]

/-- A countable carrier of internal set/dense codes suffices to obtain a
generic term model. The condition on decoding explicitly says which sets
the internal coding must supply; it is not a ground transitivity
assumption. -/
theorem generic_over_countable_codes (B : Frame P A) (p₀ : P)
    (decode : C → Set P)
    (cover : ∀ E∈obligations B, ∀ p : P, globalize E p ∈ range decode) :
    ∃ F : Set P, p₀∈F ∧ GenericOver (obligations B) F := by
  let eligible : Set C := {c | ∀ p : P, ∃ q≤p, q∈decode c}
  obtain ⟨F,hF,hp₀,hmeet⟩ := HeadGeneric.head_generic_for_countable_codes p₀ eligible decode (by
    intro c hc p _
    obtain ⟨q,hqp,hq⟩ := hc p
    exact ⟨q,hq,hqp⟩)
  refine ⟨F,hp₀,GenericOver.of_globalMeeting hF.nonempty (fun {_ _} hp hle => hF.upward hp hle)
    (fun {_ _} hp hq => hF.directed hp hq) cover ?_⟩
  intro E hE hD
  obtain ⟨c,rfl⟩ := hE
  obtain ⟨p,hpF,hpD⟩ := hmeet c hD
  exact ⟨p,hpF,hpD⟩

/-- A forced standard ZF schema and a forced additional sentence yield
an actual first-order model of them, regardless of external well-foundedness.
The hypotheses are forcing at a condition, not model satisfaction. -/
theorem model_of_forcing_ZF (B : Frame P A) (p₀ : P)
    (decode : C → Set P)
    (cover : ∀ E∈obligations B, ∀ p : P, globalize E p ∈ range decode)
    (special : Formula 0)
    (hZF : ∀ φ : Formula 0, KYGroundModel.ZFSyntax.IsZFAxiom φ → Force B φ p₀ Fin.elim0)
    (hSpecial : Force B special p₀ Fin.elim0) :
    ∃ (F : Set P) (hF : GenericOver (obligations B) F),
      KYGroundModel.ZFSyntax.WModelOfZF (genericMem B F hF) ∧
      realize (genericMem B F hF) special Fin.elim0 := by
  obtain ⟨F,hp,hF⟩ := generic_over_countable_codes B p₀ decode cover
  refine ⟨F,hF,?_,?_⟩
  · intro φ hφ
    have hm := (truth B F hF φ Fin.elim0).mp ⟨p₀,hp,hZF φ hφ⟩
    change realize (genericMem B F hF) φ Fin.elim0
    simpa only [show classOf B F hF ∘ Fin.elim0 = Fin.elim0 from funext (fun i => i.elim0)] using hm
  · have hm := (truth B F hF special Fin.elim0).mp ⟨p₀,hp,hSpecial⟩
    simpa only [show classOf B F hF ∘ Fin.elim0 = Fin.elim0 from funext (fun i => i.elim0)] using hm

end GroundCodes

/-- A direct coding of standard finite formulas proves countability of the
logical obligations without a countability premise on the model's formula
codes, which can be nonstandard. -/
private def formulaCode : {n : ℕ} → Formula n → ℕ
  | _, .eq i j => Nat.pair 0 (Nat.pair i.val j.val)
  | _, .mem i j => Nat.pair 1 (Nat.pair i.val j.val)
  | _, .not φ => Nat.pair 2 (formulaCode φ)
  | _, .and φ ψ => Nat.pair 3 (Nat.pair (formulaCode φ) (formulaCode ψ))
  | _, .ex φ => Nat.pair 4 (formulaCode φ)

private theorem formulaCode_injective {n : ℕ} : Function.Injective (@formulaCode n) := by
  intro φ
  induction φ with
  | eq i j =>
    rintro (⟨i',j'⟩|_|_|_|_) <;>
      simp [formulaCode,Nat.pair_eq_pair,Fin.val_inj]
  | mem i j =>
    intro ψ
    cases ψ <;> simp [formulaCode,Nat.pair_eq_pair,Fin.val_inj]
  | not φ ih =>
    intro ψ
    cases ψ <;> simp [formulaCode,Nat.pair_eq_pair]
    exact fun h => ih h
  | and φ ψ ih₁ ih₂ =>
    intro χ
    cases χ <;> simp [formulaCode,Nat.pair_eq_pair]
    exact fun h₁ h₂ => ⟨ih₁ h₁,ih₂ h₂⟩
  | ex φ ih =>
    intro ψ
    cases ψ <;> simp [formulaCode,Nat.pair_eq_pair]
    exact fun h => ih h

private instance formulaCountable (n : ℕ) : Countable (Formula n) :=
  formulaCode_injective.countable

/-- Countable forcing and countable name codes automatically admit a
filter through p₀ meeting *all* the standard-formula obligations above.
They do not have to be assumed as an external sequence of ground sets. -/
theorem generic_countable [Countable P] [Countable A] (B : Frame P A) (p₀ : P) :
    ∃ F : Set P, p₀∈F ∧ GenericOver (obligations B) F := by
  let I := (Σ n : ℕ, Formula n × (Fin n → A)) ⊕ (Σ n : ℕ, Formula (n+1) × (Fin n → A))
  let d : I → Set P := fun
    | .inl x => decision B x.2.1 x.2.2
    | .inr x => witness B x.2.1 x.2.2
  let dc : I × P → Set P := fun ip => globalize (d ip.1) ip.2
  apply generic_over_countable_codes B p₀ dc
  intro E hE p
  rcases hE with ⟨n,φ,ρ,rfl⟩|⟨n,φ,ρ,rfl⟩
  · exact ⟨(.inl ⟨n,φ,ρ⟩,p),rfl⟩
  · exact ⟨(.inr ⟨n,φ,ρ⟩,p),rfl⟩



/-- Specialize the truth lemma directly to countable forcing and name
carriers. A formalization of the hybrid must still prove the forcing
premises for the chosen frame; this does not postulate a model of the
conclusion. -/
theorem countable_frame_model_of_forcing_ZF [Countable P] [Countable A]
    (B : Frame P A) (p₀ : P) (special : Formula 0)
    (hZF : ∀ φ : Formula 0, KYGroundModel.ZFSyntax.IsZFAxiom φ → Force B φ p₀ Fin.elim0)
    (hSpecial : Force B special p₀ Fin.elim0) :
    ∃ (F : Set P) (hF : GenericOver (obligations B) F),
      KYGroundModel.ZFSyntax.WModelOfZF (genericMem B F hF) ∧
      realize (genericMem B F hF) special Fin.elim0 := by
  obtain ⟨F,hp,hF⟩ := generic_countable B p₀
  have hl : classOf B F hF ∘ Fin.elim0 = Fin.elim0 := funext (fun i => i.elim0)
  refine ⟨F,hF,?_,?_⟩
  · intro φ hφ
    change realize (genericMem B F hF) φ Fin.elim0
    simpa only [hl] using (truth B F hF φ Fin.elim0).mp ⟨p₀,hp,hZF φ hφ⟩
  · simpa only [hl] using (truth B F hF special Fin.elim0).mp ⟨p₀,hp,hSpecial⟩

#print axioms KaragilaYuan.SyntacticForcingModel.countable_frame_model_of_forcing_ZF
#print axioms KaragilaYuan.SyntacticForcingModel.truth
#print axioms KaragilaYuan.SyntacticForcingModel.generic_over_countable_codes
#print axioms KaragilaYuan.SyntacticForcingModel.model_of_forcing_ZF
#print axioms KaragilaYuan.SyntacticForcingModel.generic_countable

end KaragilaYuan.SyntacticForcingModel

