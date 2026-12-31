section S
variable {α : Type*} {s : Set α}
variable (h : ∀ x ∈ s, x = x)
lemma foo {y : α} (hy : y ∈ s) : y = y := h y hy
lemma bar {y : α} (hy : y ∈ s) : y = y := by
  exact h y hy
end S
#check @foo
#check @bar
