import Foundation.FirstOrder.Incompleteness.FGH
import Foundation.FirstOrder.Incompleteness.Definability
import Foundation.FirstOrder.Arithmetic.R0.Representation

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
namespace FFL.FirstOrder.Arithmetic.HamkinsStonestrom
open Bootstrapping
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
variable {T U : ArithmeticTheory} [T.Δ₁] [U.Δ₁]

private lemma ins_swap (a b s : V) : insert a (insert b s) = insert b (insert a s) :=
  mem_ext fun _ ↦ by simp only [mem_bitInsert_iff]; tauto

private lemma deduce {r : V} (hr : IsFormula ℒₒᵣ r) (hshift : shift ℒₒᵣ r = r)
    (hax : ∀ p ∈ U.Δ₁Class (V := V), p ∈ T.Δ₁Class ∨ p = neg ℒₒᵣ r)
    {s : V} (h : Derivable U s) : Derivable T (insert r s) := by
  obtain ⟨d, hds, hd⟩ := h
  rw [←hds]
  apply Derivation.induction1 (P := fun d ↦ Derivable T (insert r (fstIdx d))) 𝚺 ?_ hd
  · intro s hs p hp hn
    simp only [fstIdx_axL]
    exact Derivable.em (by simp [hr, hs]) p (by simp [hp]) (by simp [hn])
  · intro s hs hv
    simp only [fstIdx_verumIntro]
    exact Derivable.verum (by simp [hr, hs]) (by simp [hv])
  · intro s hs p q dp dq hpq hdp hdq ihp ihq
    simp only [fstIdx_andIntro]
    apply Derivable.and_m (p := p) (q := q) (by simp [hpq])
    · simpa only [hdp.1, ins_swap r p s] using ihp
    · simpa only [hdq.1, ins_swap r q s] using ihq
  · intro s hs p q d hpq hd ih
    simp only [fstIdx_orIntro]
    apply Derivable.or_m (p := p) (q := q) (by simp [hpq])
    simpa only [hd.1, ins_swap r p (insert q s), ins_swap r q s] using ih
  · intro s hs p d hp hd ih
    simp only [fstIdx_allIntro]
    apply Derivable.all_m (p := p) (by simp [hp])
    simpa only [hd.1, ins_swap r (free ℒₒᵣ p) (setShift ℒₒᵣ s), mem_setShift_insert, hshift] using ih
  · intro s hs p t d hp ht hd ih
    simp only [fstIdx_exsIntro]
    apply Derivable.ex_m (p := p) (t := t) (by simp [hp]) ht
    simpa only [hd.1, ins_swap r (substs1 ℒₒᵣ t p) s] using ih
  · intro s hs d h _ ih
    simp only [fstIdx_wkRule]
    exact Derivable.wk (by simp [hr, hs]) (insert_subset_insert_of_subset r h) ih
  · rintro _ _ d rfl hd ih
    simp only [fstIdx_shiftRule]
    simpa only [mem_setShift_insert, hshift] using ih.shift
  · intro s hs p d₁ d₂ hd₁ hd₂ ih₁ ih₂
    simp only [fstIdx_cutRule]
    apply Derivable.cut p
    · simpa only [hd₁.1, ins_swap r p s] using ih₁
    · simpa only [hd₂.1, ins_swap r (neg ℒₒᵣ p) s] using ih₂
  · intro s hs p hp hpU
    simp only [fstIdx_axm]
    rcases hax p hpU with hpT | rfl
    · exact Derivable.by_axm (by simp [hr, hs]) p (by simp [hp]) hpT
    · exact Derivable.em (by simp [hr, hs]) r (by simp) (by simp [hp])
  · definability

/-- The coded axiom recognizer for this canonical one-sentence extension. -/
private theorem new_ax (π : ArithmeticSentence) (p : V) :
    p ∈ (T ∪ {∼π}).Δ₁Class ↔ p ∈ T.Δ₁Class ∨ p = neg ℒₒᵣ (⌜π⌝ : V) := by
  rw [Theory.Δ₁Class.mem_union]
  apply or_congr_right
  change (V ⊧/![p] ({∼π} : ArithmeticTheory).Δ₁ch.val) ↔ _
  simp only [Theory.Δ₁.singleton_toTDef_ch_val]
  have hq : (⌜∼π⌝ : V) = neg ℒₒᵣ (⌜π⌝ : V) := by
    change (⌜∼π⌝ : Bootstrapping.Formula V ℒₒᵣ).val = (∼(⌜π⌝ : Bootstrapping.Formula V ℒₒᵣ)).val
    simp
  rw [←hq, Sentence.quote_eq_encode]
  simp [numeral_eq_natCast]

private theorem new_bot (π : ArithmeticSentence) :
    Provable (T ∪ {∼π}) (⌜(⊥ : ArithmeticSentence)⌝ : V) ↔ Provable T (⌜π⌝ : V) := by
  change Derivable (T ∪ {∼π}) ({^⊥} : V) ↔ Derivable T ({⌜π⌝} : V)
  let r : V := ⌜π⌝
  have hr : IsFormula ℒₒᵣ r := Sentence.quote_isSemiformula₀ _
  have hshift : shift ℒₒᵣ r = r := Sentence.shift_quote _
  change _ ↔ Derivable T ({r} : V)
  constructor
  · intro hd
    have he := deduce hr hshift (fun p hp ↦ (new_ax (T := T) π p).mp hp) hd
    apply Derivable.cut (^⊥ : V)
    · exact he.ofSetEq (fun x ↦ by simp only [mem_bitInsert_iff, mem_singleton_iff]; tauto)
    · exact Derivable.verum (by simp [hr]) (by simp)
  · intro hd
    have hs : T.Δ₁Class (V := V) ⊆ (T ∪ {∼π}).Δ₁Class := fun p hp ↦
      (new_ax (T := T) π p).mpr (.inl hp)
    apply Derivable.cut r
    · apply Derivable.wk (by simp [hr]) _ (hd.of_ss hs)
      intro p hp
      simp only [mem_singleton_iff] at hp
      simp [hp]
    · apply Derivable.by_axm (by simp [hr]) (neg ℒₒᵣ r) (by simp)
      exact (new_ax (T := T) π _).mpr (.inr rfl)

/-- PA proves the *internal* deduction equivalence, also for nonstandard proof
codes. No external Hilbert deduction equivalence is smuggled under a box. -/
theorem adjoin_neg_consistency (π : ArithmeticSentence) :
    𝗣𝗔 ⊢ (T ∪ {∼π}).consistent.val 🡘 ∼provabilityPred T π := by
  apply complete.{0} _ _
  intro V v hV
  have : V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁ := inferInstance
  simpa [models_iff, Theory.Consistent] using (new_bot (T := T) (V := V) π).not

end FFL.FirstOrder.Arithmetic.HamkinsStonestrom

/-!
This file proves the pointwise arithmetical comparison used in the candidate
argument for Hamkins–Stonestrom Q9 and Q13. It uses actual sentences and the
arithmetized proof predicate of first-order Peano arithmetic. No claim is made
that the choices assemble into a computable reduction or membership formula.
-/
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
namespace FFL.FirstOrder.Arithmetic.HamkinsStonestrom
open Bootstrapping FFL.Entailment

/-- A concrete FGH witness turns a Σ₁ assertion into a negative PA-provability
sentence, retaining exactly the consistency shift in the base theory. -/
theorem negative_code (σ : ArithmeticSentence) (hσ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 σ) :
    ∃ π : 𝚺ᴬ₁.Sentence, 𝗣𝗔 ⊢
      (∼provabilityPred 𝗣𝗔 π.val) 🡘 (𝗣𝗔.consistent.val ⋏ ∼σ) := by
  obtain ⟨π, he⟩ := fgh_theorem 𝗣𝗔 hσ
  have hp : 𝗣𝗔 ⊢ provabilityPred 𝗣𝗔 π.val 🡘 (σ ⋎ provabilityPred 𝗣𝗔 ⊥) :=
    WeakerThan.pbl he
  refine ⟨π, ?_⟩
  change 𝗣𝗔 ⊢ (∼provabilityPred 𝗣𝗔 π.val) 🡘 ((∼provabilityPred 𝗣𝗔 ⊥) ⋏ ∼σ)
  cl_prover [hp]

private theorem compare_shifted (C X Y A B : ArithmeticSentence)
    (hA : 𝗣𝗔 ⊢ A 🡘 (C ⋏ ∼X)) (hB : 𝗣𝗔 ⊢ B 🡘 (C ⋏ ∼Y)) :
    (𝗣𝗔 ⊢ B 🡒 A) ↔ (𝗣𝗔 ⊢ C 🡒 (X 🡒 Y)) := by
  constructor
  · intro h
    apply complete.{0} _ _
    intro V v hV
    have ha := models_of_provable hV hA
    have hb := models_of_provable hV hB
    have hh := models_of_provable hV h
    simp [models_iff] at ha hb hh ⊢
    tauto
  · intro h
    apply complete.{0} _ _
    intro V v hV
    have ha := models_of_provable hV hA
    have hb := models_of_provable hV hB
    have hh := models_of_provable hV h
    simp [models_iff] at ha hb hh ⊢
    tauto

/-- One choice of witnesses works for all pairs simultaneously at the level
of sentences. This theorem asserts no computability of that choice. -/
theorem comparison_for_family (σ : ℕ → ArithmeticSentence)
    (hσ : ∀ n, ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 (σ n)) :
    ∃ π : ℕ → 𝚺ᴬ₁.Sentence, ∀ m n,
      (𝗣𝗔 ⊢ (∼provabilityPred 𝗣𝗔 (π n).val) 🡒 (∼provabilityPred 𝗣𝗔 (π m).val)) ↔
      (𝗣𝗔 ∪ 𝗣𝗔.Con ⊢ (σ m) 🡒 (σ n)) := by
  choose π hπ using fun n ↦ negative_code (σ n) (hσ n)
  refine ⟨π, ?_⟩
  intro m n
  have hₘ := hπ m
  have hₙ := hπ n
  change _ ↔ (𝗣𝗔 ∪ {𝗣𝗔.consistent.val} ⊢ (σ m) 🡒 (σ n))
  rw [Set.union_singleton]
  have hd : (insert 𝗣𝗔.consistent.val 𝗣𝗔 ⊢ (σ m) 🡒 (σ n)) ↔
      (𝗣𝗔 ⊢ 𝗣𝗔.consistent.val 🡒 ((σ m) 🡒 (σ n))) := deduction_iff
  rw [hd]
  exact compare_shifted _ _ _ _ _ hₘ hₙ


/-- Exact PA-provable consistency comparisons for the genuine extensions
PA + ¬πₙ, not only external consistency or a relation between code numbers.
The family obtained here is not asserted to be effectively enumerable. -/
theorem consistency_comparison_for_family (σ : ℕ → ArithmeticSentence)
    (hσ : ∀ n, ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 (σ n)) :
    ∃ π : ℕ → 𝚺ᴬ₁.Sentence, ∀ m n,
      (𝗣𝗔 ⊢ (𝗣𝗔 ∪ {∼(π n).val}).consistent.val 🡒
            (𝗣𝗔 ∪ {∼(π m).val}).consistent.val) ↔
      (𝗣𝗔 ∪ 𝗣𝗔.Con ⊢ (σ m) 🡒 (σ n)) := by
  obtain ⟨π, hπ⟩ := comparison_for_family σ hσ
  refine ⟨π, ?_⟩
  intro m n
  rw [←hπ m n]
  have hm := adjoin_neg_consistency (T := 𝗣𝗔) (π m).val
  have hn := adjoin_neg_consistency (T := 𝗣𝗔) (π n).val
  constructor
  · intro h
    exact C_trans (K_right hn) (C_trans h (K_left hm))
  · intro h
    exact C_trans (K_left hn) (C_trans h (K_right hm))


/-- One fixed Σ₁ presentation of a c.e. subset of ℕ. Consistency depends on
the presentation, not on its extensional set alone. -/
abbrev CECode := 𝚺ᴬ₁.Semisentence 1

def CECode.Holds (A : CECode) (n : ℕ) : Prop := ℕ ⊧/![n] A.val

theorem ce_code_iff (P : ℕ → Prop) :
    REPred P ↔ ∃ A : CECode, ∀ n, A.Holds n ↔ P n := by
  constructor
  · intro hp
    exact ⟨.mkSigma (codeOfREPred P) (by simp [codeOfREPred, codeOfPartrec']), fun n ↦ by simpa [CECode.Holds] using (codeOfREPred_spec hp (x := n))⟩
  · rintro ⟨A, hA⟩
    have he : REPred fun v : List.Vector ℕ 1 ↦ A.val.Eval v.get (Empty.elim : Empty → ℕ) :=
      sigma1_re Empty.elim A.sigma_prop
    have hr : REPred fun n ↦ A.val.Eval (n ::ᵥ List.Vector.nil).get (Empty.elim : Empty → ℕ) :=
      he.comp (Primrec.to_comp (by primrec))
    apply hr.of_eq
    intro n
    simpa [CECode.Holds, Semiformula.Evalb, List.Vector.cons_get, Matrix.empty_eq] using hA n

/-- The individual sentence is obtained by inserting a standard numeral into
the *same formula* at all indices; arbitrary nonuniform choices are not codes. -/
noncomputable def CECode.At (A : CECode) (n : ℕ) : ArithmeticSentence := A.val/[↑n]

def CEPreorder (P : ℕ → ℕ → Prop) : Prop :=
  (∀ n, P n n) ∧ (∀ i j k, P i j → P j k → P i k) ∧ REPred (fun p : ℕ × ℕ ↦ P p.1 p.2)

def MembershipQuestion : Prop :=
  Consistent (𝗣𝗔 ∪ 𝗣𝗔.Con) → ∀ P, CEPreorder P → ∃ A : CECode, ∀ m n, P m n ↔
    𝗣𝗔 ⊢ (𝗣𝗔 ∪ {A.At n}).consistent.val 🡒 (𝗣𝗔 ∪ {A.At m}).consistent.val

def NonmembershipQuestion : Prop :=
  Consistent (𝗣𝗔 ∪ 𝗣𝗔.Con) → ∀ P, CEPreorder P → ∃ B : CECode, ∀ m n, P m n ↔
    𝗣𝗔 ⊢ (𝗣𝗔 ∪ {∼B.At n}).consistent.val 🡒 (𝗣𝗔 ∪ {∼B.At m}).consistent.val

#print axioms ce_code_iff

#print axioms adjoin_neg_consistency
#print axioms negative_code
#print axioms comparison_for_family
#print axioms consistency_comparison_for_family
end FFL.FirstOrder.Arithmetic.HamkinsStonestrom
