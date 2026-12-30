import Mitchell.Extraction
import Mitchell.Seed

/-! # Forced edges and forbidden markers -/

namespace Mitchell
universe u
open Classical
variable {X : Type u} [Rank X] {j e : X → X}
variable {S T B : Mask} {a d i : Nat}

namespace Start
variable (hj : Start j)
include hj

/-- A whole anchored block inside the larger product produces an actual
application factor, even for covers separated by infinitely many nodes. -/
theorem literal (hd : B d) (ht : ∀ i, T i ↔ B i ∧ i ≠ d)
    (hb : ∀ i, B i → S i) (a : Nat) :
    ∃ k, Good k ∧ anchor j S a = anchor j T d ⋆ k := by
  obtain ⟨R, hR, e⟩ := hj.extract hb
  let U := prod j T ∘ R
  have hU : Good U := (hj.prodGood T).comp hR
  have ef : prod j S = anchor j T d ∘ U := by
    rw [e, hj.anchorEq hd ht]
    rfl
  refine ⟨_, hU.application (hj.power (index S a)), ?_⟩
  change prod j S ⋆ pow j (index S a) = anchor j T d ⋆ _
  rw [ef]
  exact comp_app (hj.anchorGood T d).toMap hU.toMap (hj.power _).toElementary

/-- The singleton extraction suffices. All four items used in the
evaluation are fixed by p or lie in its range. The output cannot be
the one level omitted by p. -/
theorem forbidden (hi : T i) (d : Nat) {b Z x : X}
    (hb : b ∈ᵣ L[mark i]) (hz : Z ∈ᵣ L[mark i]) (hx : x ∈ᵣ L[mark i])
    (hy : anchor j T d Z •ᵣ ⟪b, x⟫ ∈ᵣ L[mark i + 1]) :
    anchor j T d Z •ᵣ ⟪b, x⟫ ∈ᵣ L[mark i] := by
  obtain ⟨R, hR, eq⟩ := hj.singleFactor hi
  let p := pow j (mark i)
  let u := R ⋆ pow j (index T d)
  have hp : Good p := hj.power _
  have hu : Good u := hR.application (hj.power _)
  have ha : anchor j T d = p ⋆ u := by
    unfold anchor
    rw [eq, comp_app hp.toMap hR.toMap (hj.power _).toElementary]
  have fixed : Fixed p (mark i) := hj.powerFix _
  have out : p (u Z •ᵣ ⟪b, x⟫) = anchor j T d Z •ᵣ ⟪b, x⟫ := by
    rw [hp.ev, hp.pair, fixed b hb, fixed x hx, ha, ← braid hp.toMap hu.toElementary,
      fixed Z hz]
  rw [← out] at hy ⊢
  have shift : p L[mark i] = L[mark i + 1] := hj.powerShift (Nat.le_refl _)
  rw [← shift] at hy
  have h := hp.mem.mp hy
  rwa [fixed _ h]

/-- (16) in the form used here. Every single-valued relation in the
target, on a fixed bounded set of inputs, avoids *the entire layer*
at every sufficiently late active slot. No cofinality premise is needed. -/
theorem permanent {D : X → X} (T : Mask) (d k : Nat)
    (hd : InUlt (anchor j T d) (Graph D)) :
    ∃ N, ∀ i, N < i → T i → ∀ x, x ∈ᵣ L[k] →
      D x ∈ᵣ L[mark i + 1] → D x ∈ᵣ L[mark i] := by
  obtain ⟨b, h⟩ := read_graph (hj.anchorGood T d).toElementary hd
  obtain ⟨n, hn⟩ := Rank.covers b
  refine ⟨n+k+d, fun i hi ht x hx hy => ?_⟩
  have hm := mark_lb i
  have he := hj.jump T (show d < i by omega)
  rw [ite_eq_left ht] at he
  have hb := grow (show n ≤ mark i by omega) hn
  have hs := grow (show k ≤ mark i by omega) hx
  have hb' : b ∈ᵣ anchor j T d L[mark i - 1] := by
    rw [he]; exact grow (Nat.le_succ _) hb
  have hx' : x ∈ᵣ anchor j T d L[mark i - 1] := by
    rw [he]; exact grow (Nat.le_succ _) hs
  have hy' : D x ∈ᵣ anchor j T d L[mark i - 1] := by rwa [he]
  obtain ⟨Z, hz, eval⟩ := h (mark i - 1) hb'
  rw [mark_pred (by omega : 0 < i)] at hz
  rw [← eval x hx' hy'] at hy ⊢
  exact hj.forbidden ht d hb hz hs hy

/-- One private slot beyond the anchor and seed bounds refutes
readability. Neither the transitivity of the ambient relation nor a
general propagation lemma about arbitrary descents is required. -/
theorem exclude (T : Mask) (d : Nat)
    (many : ∀ n, ∃ i, n < i ∧ T i ∧ e L[mark i - 1] = L[mark i]) :
    ¬ Readable (anchor j T d) e := by
  rintro ⟨b, hb⟩
  obtain ⟨k, hk⟩ := Rank.covers b
  obtain ⟨i, h, hi, he⟩ := many (k+d)
  have hdi : d < i := by omega
  have hjump := hj.jump T hdi
  rw [ite_eq_left hi] at hjump
  have hm := mark_lb i
  have hb' := grow (by omega : k ≤ mark i) hk
  have hb'' : b ∈ᵣ anchor j T d L[mark i - 1] := by
    rw [hjump]; exact grow (Nat.le_add_right _ 1) hb'
  obtain ⟨Z, hz, read⟩ := hb (mark i - 1) hb''
  have hx : L[mark i - 1] ∈ᵣ anchor j T d L[mark i - 1] := by
    rw [hjump]; exact below (by omega)
  have hy : e L[mark i - 1] ∈ᵣ anchor j T d L[mark i - 1] := by rw [hjump, he]; exact step _
  rw [mark_pred (by omega : 0 < i)] at hz
  have eq := (read _ hx hy).trans he
  have out := hj.forbidden hi d hb' hz (below (by omega : mark i - 1 < mark i))
    (by rw [eq]; exact step _)
  rw [eq] at out
  exact Rank.irr _ out

/-- The source has ordinary jumps on a cofinal set of the target's
double jumps. This statement includes reversed comparable pairs. -/
theorem separated (a d : Nat)
    (many : ∀ n, ∃ i, n < i ∧ T i ∧ ¬ S i) :
    ¬ Readable (anchor j T d) (anchor j S a) := by
  apply hj.exclude
  intro n
  obtain ⟨i, hi, ht, hs⟩ := many (n+a)
  refine ⟨i, by omega, ht, ?_⟩
  rw [hj.jump S (show a < i by omega), ite_eq_right hs]

theorem diagonal (d : Nat) (many : ∀ n, ∃ i, n < i ∧ T i) :
    ¬ Readable (anchor j T d) (anchor j T d) := by
  intro h
  have h' := h.universal (hj.anchorGood T d).toMap hj.toElementary
  apply hj.exclude T d _ h'
  intro n
  obtain ⟨i, hi, ht⟩ := many n
  exact ⟨i, hi, ht, by rw [hj.shift, mark_pred (by omega : 0 < i)]⟩

end Start
end Mitchell
