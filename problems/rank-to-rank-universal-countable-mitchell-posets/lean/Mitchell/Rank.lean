import Init

/-!
# A cofinal ladder in a rank segment

In the intended interpretation X = V_λ, L n = V_{κₙ}, where the κₙ
are the critical sequence of the starting embedding. Only the closure
properties used in the argument are listed below. The language has
definable pairing, projections and partial-function evaluation (totalized).
The ladder is external to the first-order language.
-/

namespace Mitchell

universe u

class Rank (X : Type u) where
  mem : X → X → Prop
  pair : X → X → X
  left : X → X
  right : X → X
  ev : X → X → X
  level : Nat → X
  left_pair (x y) : left (pair x y) = x
  right_pair (x y) : right (pair x y) = y
  eval_of_graph {z x y} : (∀ w, mem (pair x w) z ↔ w = y) → ev z x = y
  ext {a b} : (∀ x, mem x a ↔ mem x b) → a = b
  irr (x) : ¬ mem x x
  covers (x) : ∃ n, mem x (level n)
  trans {n a b} : mem a (level n) → mem b a → mem b (level n)
  closed {n a b} : mem a (level n) → mem b (level n) → mem (pair a b) (level n)
  parts {n a b} : mem (pair a b) (level n) → mem a (level n) ∧ mem b (level n)
  subsets (n) (p : X → Prop) : (∀ x, p x → mem x (level n)) →
    ∃ z, mem z (level (n + 1)) ∧ ∀ x, mem x z ↔ p x

scoped infix:50 " ∈ᵣ " => Rank.mem
scoped notation "⟪" a ", " b "⟫" => Rank.pair a b
scoped notation "π₁" => Rank.left
scoped notation "π₂" => Rank.right
scoped infixl:75 " •ᵣ " => Rank.ev
scoped notation "L[" n "]" => Rank.level n

attribute [simp] Rank.left_pair Rank.right_pair

variable {X : Type u} [Rank X]

theorem pair_inj {a b c d : X} (h : ⟪a, b⟫ = ⟪c, d⟫) : a = c ∧ b = d :=
  ⟨by simpa using congrArg π₁ h, by simpa using congrArg π₂ h⟩

theorem step (n : Nat) : (L[n] : X) ∈ᵣ L[n+1] := by
  obtain ⟨z, hz, he⟩ := Rank.subsets n (fun x : X => x ∈ᵣ L[n]) (fun _ h => h)
  rwa [Rank.ext he] at hz

theorem grow {x : X} {i j : Nat} (h : i ≤ j) (hx : x ∈ᵣ L[i]) : x ∈ᵣ L[j] := by
  induction h with
  | refl => exact hx
  | step _ ih => exact Rank.trans (step _) ih

theorem below {i j : Nat} (h : i < j) : (L[i] : X) ∈ᵣ L[j] :=
  grow h (step i)

theorem level_eq {i j : Nat} : (L[i] : X) = L[j] ↔ i = j := by
  refine ⟨fun e => ?_, fun e => e ▸ rfl⟩
  rcases Nat.lt_trichotomy i j with h|h|h
  · exact False.elim (Rank.irr (L[j] : X) (by have h' := below (X := X) h; rwa [e] at h'))
  · exact h
  · exact False.elim (Rank.irr (L[j] : X) (by have h' := below (X := X) h; rwa [e] at h'))

theorem bound2 (x y : X) : ∃ n, x ∈ᵣ L[n] ∧ y ∈ᵣ L[n] := by
  obtain ⟨i, hi⟩ := Rank.covers x
  obtain ⟨j, hj⟩ := Rank.covers y
  exact ⟨max i j, grow (Nat.le_max_left ..) hi, grow (Nat.le_max_right ..) hj⟩

theorem bound3 (x y z : X) : ∃ n, x ∈ᵣ L[n] ∧ y ∈ᵣ L[n] ∧ z ∈ᵣ L[n] := by
  obtain ⟨i, hi, hi'⟩ := bound2 x y
  obtain ⟨j, hj⟩ := Rank.covers z
  exact ⟨max i j, grow (Nat.le_max_left ..) hi, grow (Nat.le_max_left ..) hi',
    grow (Nat.le_max_right ..) hj⟩

/-- Terms in one variable. Free tuples are coded by nested pairs. -/
inductive Term : (X → X) → Prop
  | var : Term id
  | left {t} : Term t → Term (fun x => π₁ (t x))
  | right {t} : Term t → Term (fun x => π₂ (t x))
  | pair {s t} : Term s → Term t → Term (fun x => ⟪s x, t x⟫)
  | ev {s t} : Term s → Term t → Term (fun x => s x •ᵣ t x)

/-- First order predicates, with substitution as a derived formation rule.
The quantifier binds the right coordinate and keeps the old tuple on the left. -/
inductive FO : (X → Prop) → Prop
  | mem {s t} : Term s → Term t → FO (fun x => s x ∈ᵣ t x)
  | eq {s t} : Term s → Term t → FO (fun x => s x = t x)
  | and {p q} : FO p → FO q → FO (fun x => p x ∧ q x)
  | imp {p q} : FO p → FO q → FO (fun x => p x → q x)
  | iff {p q} : FO p → FO q → FO (fun x => p x ↔ q x)
  | all {p : X → X → Prop} : FO (fun w : X => p (π₁ w) (π₂ w)) →
      FO (fun x => ∀ y, p x y)
  | ex {p : X → X → Prop} : FO (fun w : X => p (π₁ w) (π₂ w)) →
      FO (fun x => ∃ y, p x y)
  | subst {p t} : FO p → Term t → FO (fun x => p (t x))

/-- Elementary in the definitional expansion by pair, projections and evaluation.
The pair law lets us use just one (tuple-coded) free variable. -/
structure Elementary (f : X → X) : Prop where
  pair (x y) : f ⟪x, y⟫ = ⟪f x, f y⟫
  transfer {p : X → Prop} : FO p → ∀ x, p (f x) ↔ p x

/-- Parse first-order expressions. No search over theorems about embeddings. -/
macro "first_order" : tactic => `(tactic|
  repeat' first
    | apply FO.mem | apply FO.eq | apply FO.and | apply FO.iff | apply FO.imp
    | apply FO.all | apply FO.ex
    | apply Term.left | apply Term.right | apply Term.pair | apply Term.ev
    | exact Term.var)

namespace Elementary

variable {f g : X → X} (hf : Elementary f)

theorem identity : Elementary (@id X) := ⟨fun _ _ => rfl, fun _ _ => Iff.rfl⟩

theorem comp (hg : Elementary g) (he : Elementary f) : Elementary (g ∘ f) where
  pair x y := by simp only [Function.comp_apply, he.pair, hg.pair]
  transfer hp x := (hg.transfer hp (f x)).trans (he.transfer hp x)

include hf

theorem mem {x y : X} : f x ∈ᵣ f y ↔ x ∈ᵣ y := by
  have hp : FO (fun z : X => π₁ z ∈ᵣ π₂ z) := by first_order
  simpa only [hf.pair, Rank.left_pair, Rank.right_pair] using hf.transfer hp ⟪x, y⟫

theorem inj {x y : X} (h : f x = f y) : x = y := by
  have hp : FO (fun z : X => π₁ z = π₂ z) := by first_order
  have he := hf.transfer hp ⟪x, y⟫
  simp only [hf.pair, Rank.left_pair, Rank.right_pair] at he
  exact he.mp h

theorem ev (a x : X) : f (a •ᵣ x) = f a •ᵣ f x := by
  have hp : FO (fun z : X => π₂ z = π₁ (π₁ z) •ᵣ π₂ (π₁ z)) := by first_order
  simpa only [hf.pair, Rank.left_pair, Rank.right_pair] using
    (hf.transfer hp ⟪⟪a, x⟫, a •ᵣ x⟫).mpr (by simp)

theorem incl {a b : X} (h : ∀ x, x ∈ᵣ a → x ∈ᵣ b) :
    ∀ x, x ∈ᵣ f a → x ∈ᵣ f b := by
  have hp : FO (fun z : X => ∀ x, x ∈ᵣ π₁ z → x ∈ᵣ π₂ z) := by first_order
  simpa only [hf.pair, Rank.left_pair, Rank.right_pair] using
    (hf.transfer hp ⟪a, b⟫).mpr (by simpa using h)

end Elementary
end Mitchell
