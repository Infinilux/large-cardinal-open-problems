import Mitchell.Application

/-!
# Countable completeness without second-order syntax

CC asks that any thread through a sequence of image relations can be
pulled back to a thread through the original relations. The vertices of
the given thread need not be in the range. For extender ultrapowers,
an ill-founded sequence of representatives would violate precisely this
test. The application proof uses simultaneous pullback of local maps.
-/

namespace Mitchell
universe u
variable {X : Type u} [Rank X] {f g : X → X}

def Thread (R : Nat → X) (v : Nat → X) : Prop :=
  ∀ n, ⟪v n, v (n+1)⟫ ∈ᵣ R n

def CC (f : X → X) : Prop :=
  ∀ R : Nat → X, (∃ v, Thread (f ∘ R) v) → ∃ u, Thread R u

structure Good (f : X → X) : Prop extends Map f where
  cc : CC f

theorem Good.identity : Good (@id X) := ⟨Map.identity, fun _ h => h⟩

theorem Good.comp (hg : Good g) (hf : Good f) : Good (g ∘ f) :=
  ⟨hg.toMap.comp hf.toMap, fun R h => hf.cc R (hg.cc (f ∘ R) h)⟩

theorem Thread.map {R v : Nat → X} (hf : Elementary f) (h : Thread R v) :
    Thread (f ∘ R) (f ∘ v) := by
  intro n
  simpa only [Function.comp_apply, hf.pair] using hf.mem.mpr (h n)

/-- A first-order constraint on two successive vertices with a bundled
parameter. It can vary with n via that parameter. -/
def EdgeFormula (P : X → X → X → Prop) : Prop :=
  FO (fun z : X => P (π₁ z) (π₁ (π₂ z)) (π₂ (π₂ z)))

theorem code_edge (P : X → X → X → Prop) (a : X) (i j : Nat) :
    ∃ R : X, ∀ x y, ⟪x, y⟫ ∈ᵣ R ↔ x ∈ᵣ L[i] ∧ y ∈ᵣ L[j] ∧ P a x y := by
  obtain ⟨R, _, he⟩ := Rank.subsets (max i j) (fun z : X =>
    ∃ x y, z = ⟪x, y⟫ ∧ x ∈ᵣ L[i] ∧ y ∈ᵣ L[j] ∧ P a x y) (by
      rintro _ ⟨x, y, rfl, hx, hy, _⟩
      exact Rank.closed (grow (Nat.le_max_left ..) hx) (grow (Nat.le_max_right ..) hy))
  refine ⟨R, fun x y => ?_⟩
  rw [he]
  constructor
  · rintro ⟨a, b, h, hs⟩
    obtain ⟨rfl, rfl⟩ := pair_inj h
    exact hs
  · exact fun h => ⟨_, _, rfl, h⟩

theorem image_edge {P : X → X → X → Prop} (hf : Elementary f) (hp : EdgeFormula P)
    {R a b c : X}
    (h : ∀ x y, ⟪x, y⟫ ∈ᵣ R ↔ x ∈ᵣ b ∧ y ∈ᵣ c ∧ P a x y) :
    ∀ x y, ⟪x, y⟫ ∈ᵣ f R ↔ x ∈ᵣ f b ∧ y ∈ᵣ f c ∧ P (f a) x y := by
  have hq : FO (fun z : X => ∀ x y, ⟪x, y⟫ ∈ᵣ π₁ (π₁ z) ↔
      x ∈ᵣ π₁ (π₂ z) ∧ y ∈ᵣ π₂ (π₂ z) ∧ P (π₂ (π₁ z)) x y) := by
    apply FO.all
    apply FO.all
    apply FO.iff
    · first_order
    apply FO.and
    · first_order
    apply FO.and
    · first_order
    have ht : Term (fun z : X =>
        ⟪π₂ (π₁ (π₁ (π₁ z))), ⟪π₂ (π₁ z), π₂ z⟫⟫) := by first_order
    unfold EdgeFormula at hp
    simpa only [Rank.left_pair, Rank.right_pair] using hp.subst ht
  have q := hf.transfer hq ⟪⟪R, a⟫, ⟪b, c⟫⟫
  simp only [hf.pair, Rank.left_pair, Rank.right_pair] at q
  exact q.mpr h

/-- Pull back a countable system of first-order local constraints. -/
theorem Good.pull (hf : Good f) {P : X → X → X → Prop} (hp : EdgeFormula P)
    (a : Nat → X) {v : Nat → X} (h : ∀ n, P (f (a n)) (v n) (v (n+1))) :
    ∃ u : Nat → X, ∀ n, P (a n) (u n) (u (n+1)) := by
  let i := fun n => (hf.cover (v n)).choose
  have hi (n) : v n ∈ᵣ f L[i n] := (hf.cover (v n)).choose_spec
  let R := fun n => (code_edge P (a n) (i n) (i (n+1))).choose
  have hr (n) : ∀ x y, ⟪x, y⟫ ∈ᵣ R n ↔
      x ∈ᵣ L[i n] ∧ y ∈ᵣ L[i (n+1)] ∧ P (a n) x y :=
    (code_edge P (a n) (i n) (i (n+1))).choose_spec
  obtain ⟨u, hu⟩ := hf.cc R ⟨v, fun n =>
    (image_edge hf.toElementary hp (hr n) _ _).mpr ⟨hi _, hi _, h n⟩⟩
  exact ⟨u, fun n => ((hr n _ _).mp (hu n)).2.2⟩

/-- Each σₙ agrees with f on the endpoints at step n, both incoming
and outgoing. This is bounded information even for unbounded sequences. -/
theorem edge_maps (hf : Elementary f) (R : Nat → X) :
    ∃ σ : Nat → X, ∀ n x y, ⟪x, y⟫ ∈ᵣ R n →
      ⟪σ n •ᵣ x, σ (n+1) •ᵣ y⟫ ∈ᵣ f (R n) := by
  let i := fun n => (bound2 (R n) (R (n-1))).choose
  have hi (n) : R n ∈ᵣ L[i n] ∧ R (n-1) ∈ᵣ L[i n] :=
    (bound2 (R n) (R (n-1))).choose_spec
  let σ := fun n => (graph_on hf L[i n]).choose
  have hs (n) : On (σ n) L[i n] f := (graph_on hf L[i n]).choose_spec
  refine ⟨σ, fun n x y h => ?_⟩
  have hx := (Rank.parts (Rank.trans (hi n).1 h)).1
  have hy := (Rank.parts (Rank.trans (hi (n+1)).2 h)).2
  rw [hs n x hx, hs (n+1) y hy, ← hf.pair]
  exact hf.mem.mpr h

/- A vertex is (r, (t, σ)).  The r's are auxiliary relations, the t's
thread their g-images and the σ's send all r-edges to R-edges. -/
private def link (a v w : X) : Prop :=
  π₁ v ∈ᵣ π₁ a ∧
  ⟪π₁ (π₂ v), π₁ (π₂ w)⟫ ∈ᵣ (π₁ (π₂ a) •ᵣ π₁ v) ∧
  ∀ x y, ⟪x, y⟫ ∈ᵣ π₁ v → ⟪π₂ (π₂ v) •ᵣ x, π₂ (π₂ w) •ᵣ y⟫ ∈ᵣ π₂ (π₂ a)

private theorem link_fo : EdgeFormula (@link X _) := by
  unfold EdgeFormula link
  first_order

/-- Countable completeness is closed under application. -/
theorem Good.application (hf : Good f) (hg : Good g) : Good (f ⋆ g) := by
  refine ⟨hf.toMap.application hg.toMap, ?_⟩
  rintro R ⟨t, ht⟩
  let i := fun n => (hf.cover (R n)).choose
  have hi (n) : R n ∈ᵣ f L[i n] := (hf.cover (R n)).choose_spec
  let G := fun n => (graph_on hg.toElementary L[i n]).choose
  have hG (n) : On (G n) L[i n] g := (graph_on hg.toElementary L[i n]).choose_spec
  obtain ⟨σ, hs⟩ := edge_maps hf.toElementary R
  let a := fun n => ⟪L[i n], ⟪G n, R n⟫⟫
  let v := fun n => ⟪R n, ⟪t n, σ n⟫⟫
  have hv (n) : link (f (a n)) (v n) (v (n+1)) := by
    simp only [link, a, v, hf.pair, Rank.left_pair, Rank.right_pair]
    rw [← applies hf.toMap hg.toElementary (hG n) _ (hi n)]
    exact ⟨hi n, ht n, hs n⟩
  obtain ⟨u, hu⟩ := hf.pull link_fo a hv
  simp only [link, a, Rank.left_pair, Rank.right_pair] at hu
  let r := fun n => π₁ (u n)
  have hthr : Thread (g ∘ r) (fun n => π₁ (π₂ (u n))) := by
    intro n
    have e := (hu n).2.1
    rw [hG n _ (hu n).1] at e
    exact e
  obtain ⟨b, hb⟩ := hg.cc r ⟨_, hthr⟩
  exact ⟨fun n => π₂ (π₂ (u n)) •ᵣ b n, fun n => (hu n).2.2 _ _ (hb n)⟩

end Mitchell
