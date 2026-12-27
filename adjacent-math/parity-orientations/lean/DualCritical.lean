import Lean

set_option autoImplicit false
namespace ParityOrientation

variable {V : Type}

/-- Constraint on the parity of incoming edges in the displayed ordering. -/
def Legal (adj : V → V → Bool) (p : V → Bool) (earlier : List V) : List V → Prop
  | [] => True
  | v :: l => (earlier.countP (adj v) % 2 == 1) = p v ∧ Legal adj p (v :: earlier) l

/-- Along a dual-critical order, every vertex after the first has an odd
number of previous neighbors. This inductive definition makes deletion
of the last vertex available without choosing an order again. -/
inductive Dual (adj : V → V → Bool) : List V → Prop
  | nil : Dual adj []
  | singleton (v : V) : Dual adj [v]
  | append {l : List V} {v : V} : Dual adj l → l ≠ [] →
      l.countP (adj v) % 2 = 1 → Dual adj (l ++ [v])

def total (adj : V → V → Bool) (earlier : List V) : List V → Nat
  | [] => 0
  | v :: l => earlier.countP (adj v) + total adj (v :: earlier) l

theorem total_snoc (adj : V → V → Bool) (earlier l : List V) (v : V) :
    total adj earlier (l ++ [v]) =
      total adj earlier l + (l.reverse ++ earlier).countP (adj v) := by
  induction l generalizing earlier with
  | nil => simp [total]
  | cons a l ih => simp [total, ih, List.reverse_cons, List.append_assoc, Nat.add_assoc]

theorem legal_snoc {adj : V → V → Bool} {p : V → Bool} {earlier l : List V} {v : V} :
    Legal adj p earlier (l ++ [v]) ↔
      Legal adj p earlier l ∧
        ((l.reverse ++ earlier).countP (adj v) % 2 == 1) = p v := by
  induction l generalizing earlier with
  | nil => simp [Legal]
  | cons a l ih =>
    simp [Legal, ih, List.reverse_cons, List.append_assoc, and_assoc]

def toggled (adj : V → V → Bool) (v : V) (p : V → Bool) (x : V) : Bool :=
  xor (p x) (adj x v)

theorem count_toggle (adj : V → V → Bool) (v : V) (p : V → Bool) (l : List V) :
    (l.countP (toggled adj v p) + l.countP p) % 2 =
      (l.countP (fun x => adj x v)) % 2 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases ha : adj a v <;> cases hp : p a <;>
      simp [toggled, ha, hp] <;> omega

/-- When v is put first, every remaining neighbor needs the opposite
parity in the residual order. -/
theorem legal_prepend_adjust {adj : V → V → Bool} {p : V → Bool} {v : V}
    {earlier l : List V} (h : Legal adj (toggled adj v p) earlier l) :
    Legal adj p (earlier ++ [v]) l := by
  induction l generalizing earlier with
  | nil => trivial
  | cons a l ih =>
    have h₁ := h.1
    have h₂ := ih h.2
    refine ⟨?_, h₂⟩
    rw [List.countP_append]
    unfold toggled at h₁
    cases ha : adj a v <;> cases hp : p a
    all_goals
      simp [ha, hp] at h₁ ⊢
      omega

/-- Dual-critical flexibility, from first principles on finite orders.
The prescribed target must match the parity of the sum of indegrees.
There is no assumed graph-orientation theorem. -/
theorem Dual.flexible {adj : V → V → Bool} {l : List V}
    (h : Dual adj l) (hs : ∀ a b, adj a b = adj b a)
    (p : V → Bool) (hp : l.countP p % 2 = total adj [] l % 2) :
    ∃ o, o.Perm l ∧ Legal adj p [] o := by
  induction h generalizing p with
  | nil => exact ⟨[], .refl _, trivial⟩
  | singleton v =>
    have hv : p v = false := by
      cases h : p v
      · rfl
      · simp [h, total] at hp
    exact ⟨[v], .refl _, by simp [Legal, hv]⟩
  | @append l v h _ hdeg ih =>
    have ht : total adj [] (l ++ [v]) = total adj [] l + l.countP (adj v) := by
      simp [total_snoc]
    rw [ht, List.countP_append] at hp
    cases hv : p v with
    | true =>
      simp [hv] at hp
      obtain ⟨o, ho, hl⟩ := ih p (by omega)
      refine ⟨o ++ [v], ho.append_right _, legal_snoc.mpr ⟨hl, ?_⟩⟩
      simp only [List.append_nil, List.countP_reverse, ho.countP_eq, hdeg, hv]
      rfl
    | false =>
      simp [hv] at hp
      have hcount := count_toggle adj v p l
      have he : l.countP (fun x => adj x v) = l.countP (adj v) := by
        exact congrArg (fun f => l.countP f) (funext (fun x => hs x v))
      rw [he, hdeg] at hcount
      obtain ⟨o, ho, hl⟩ := ih (toggled adj v p) (by omega)
      refine ⟨v :: o, (ho.cons v).trans ?_, ?_⟩
      · simpa using (List.perm_middle (a := v) (l₁ := l) (l₂ := [])).symm
      · exact ⟨by simp [hv], legal_prepend_adjust hl⟩

#print axioms Dual.flexible
end ParityOrientation
