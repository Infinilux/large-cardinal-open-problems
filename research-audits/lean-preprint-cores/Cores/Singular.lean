import Cores.Prediction

/-!
# Two checks at a singular limit of active stages

Work in the prefix extension. Each proper initial segment of τ has
length below an active cut. The index type I codes the old cf τ.
-/
namespace WSC
open Std
universe u
variable {O I : Type u} [LE O] [LT O] [IsLinearOrder O] [LawfulOrderLT O]

def BoundedBelow (r : O) (f : O → O) (τ : O) :=
  ∃ b, b < r ∧ ∀ i, i < τ → f i < b

/-- Only maps on a proper domain with values in r are relevant. -/
def Into (r : O) (f : O → O) (a : O) := ∀ i, i < a → f i < r

/-- For an ordinal map, all restrictions below τ land in r.
This form has the range restrictions needed at the successor r. -/
theorem successor_regular {τ r : O} (t : I → O)
    (below : ∀ i, t i < τ) (cof : ∀ a, a < τ → ∃ i, a < t i)
    (initial : ∀ a, a < τ → ∀ g, Into r g a → BoundedBelow r g a)
    (short : ∀ g : I → O, (∀ i, g i < r) → ∃ b, b < r ∧ ∀ i, g i < b)
    (f : O → O) (hf : Into r f τ) : BoundedBelow r f τ := by
  have bound (i) := initial (t i) (below i) f (fun a ha => hf a (lt_trans ha (below i)))
  let g := fun i => (bound i).choose
  obtain ⟨b,hb,h⟩ := short g (fun i => (bound i).choose_spec.1)
  refine ⟨b,hb,fun a ha => ?_⟩
  obtain ⟨i,hi⟩ := cof a ha
  exact lt_trans ((bound i).choose_spec.2 a hi) (h i)

/-- τ⁺ names for the *short tuple* at a fixed cut suffice, even if
there is no τ-sized presentation of the full prefix. -/
structure Traces (I O : Type u) [LT O] (τ r : O) where
  length : I → O
  cof : ∀ a, a < τ → ∃ i, a < length i
  eval : I → O → O → Prop
  fragment : I → (O → Prop) → Prop
  noNewSubset : ∀ A : O → Prop, ∀ i, fragment i (fun x => x < length i ∧ A x)
  nice : ∀ i X, fragment i X → ∃ n, n < τ ∧ eval i n = X
  inCut : (I → O) → Prop
  noNewTuple : ∀ c, (∀ i, c i < τ) → inCut c
  value : O → I → O
  names : ∀ c, inCut c → (∀ i, c i < τ) → ∃ n, n < r ∧ value n = c

def Sub (O : Type u) [LT O] (τ : O) := {A : O → Prop // ∀ a, A a → a < τ}

omit [LE O] [IsLinearOrder O] [LawfulOrderLT O] in
theorem trace_count {τ r : O} (T : Traces I O τ r) :
    ∃ code : Sub O τ → {n : O // n < r}, ∀ A B, code A = code B → A = B := by
  have dec (A : Sub O τ) :
      ∃ n : {n : O // n < r}, ∀ i a, T.eval i (T.value n.val i) a ↔
        a < T.length i ∧ A.val a := by
    have h (i) := T.nice i _ (T.noNewSubset A.val i)
    let c := fun i => (h i).choose
    have hc (i) : c i < τ := (h i).choose_spec.1
    obtain ⟨n,hn,eq⟩ := T.names _ (T.noNewTuple c hc) hc
    refine ⟨⟨n,hn⟩,?_⟩
    intro i a
    change T.eval i (T.value n i) a ↔ _
    rw [eq]
    exact iff_of_eq (congrFun (h i).choose_spec.2 a)
  refine ⟨fun A => (dec A).choose,?_⟩
  intro A B he
  apply Subtype.ext
  funext a
  apply propext
  have agree (i) : (a < T.length i ∧ A.val a) ↔ (a < T.length i ∧ B.val a) := by
    have h := (dec A).choose_spec i a
    change (dec A).choose = (dec B).choose at he
    rw [he] at h
    exact h.symm.trans ((dec B).choose_spec i a)
  constructor
  · intro ha
    obtain ⟨i,hi⟩ := T.cof a (A.property a ha)
    exact ((agree i).mp ⟨hi,ha⟩).2
  · intro hb
    obtain ⟨i,hi⟩ := T.cof a (B.property a hb)
    exact ((agree i).mpr ⟨hi,hb⟩).2

end WSC
