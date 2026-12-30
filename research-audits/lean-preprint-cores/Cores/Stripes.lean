import Cores.Reaping

/-!
# The almost-refinement upper map, specialized to the coin space

This is the direction of Brendle–Hrušák–Parente, Theorem 4.4.
Intersect the label cell with the n-th disjoint cylinder. Its positive
subcell suffices as a right-hand coordinate and simplifies the proof.
-/

namespace RandomPart.Coin
open Classical
variable {μ : Probability X} {x : X} {i j : Nat}

def start (n : Nat) : X := fun i => decide (i = n)
def Stripe (n : Nat) : Event X := Cylinder (n+1) (start n)

theorem stripe_open (i : Nat) : Open (Stripe i) :=
  fun _ h => ⟨i+1,fun _ e => trans h e⟩

theorem stripe_unique (h : Stripe i x) (g : Stripe j x) : i = j := by
  rcases Nat.lt_trichotomy i j with lt|eq|gt
  · have a := (h i (by omega)).trans (g i (by omega)).symm
    simp [start, Nat.ne_of_lt lt] at a
  · exact eq
  · have a := (g j (by omega)).trans (h j (by omega)).symm
    simp [start, Nat.ne_of_lt gt] at a

theorem stripe_positive (L : Laws μ) (i : Nat) : ¬ Null μ (Stripe i) := by
  intro h
  exact L.mass (i+1) (start i)
    (μ.mono _ _ _ _ _ (null_small L h (i+1)) (by decide) (fun _ => id))

def piece (B : Label μ) (n i : Nat) : Event X :=
  fun x => Stripe n x ∧ B.f x = i

theorem piece_exists (L : Laws μ) (B : Label μ) (n : Nat) :
    ∃ i, ¬ Null μ (piece B n i) := by
  apply Classical.byContradiction
  intro h
  apply stripe_positive L n
  have a : ∀ i, Null μ (piece B n i) :=
    fun i => Classical.byContradiction (fun g => h ⟨i,g⟩)
  exact μ.ae_mono (L.countable _ a) (fun x e hx => e ⟨B.f x,hx,rfl⟩)

noncomputable def cell (L : Laws μ) (B : Label μ) (n : Nat) : Positive μ :=
  let i := (piece_exists L B n).choose
  ⟨⟨piece B n i, μ.inter _ _ (L.measurable _ (stripe_open n)) (B.meas i)⟩,
    (piece_exists L B n).choose_spec⟩

noncomputable def number (n : Nat) (p : Prop) := if p then 2*n+1 else 2*n+2
theorem number_large (n : Nat) (p : Prop) : n < number n p := by
  unfold number; split <;> omega

theorem number_eq (n : Nat) (p q : Prop) (e : number n p = number n q) :
    p ↔ q := by
  unfold number at e
  split at e <;> split at e <;> first | omega | grind

noncomputable def digits (g : Seq μ) (x : X) : Nat :=
  if h : ∃ n, Stripe n x then number h.choose ((g h.choose).val x) else 0

theorem digit (g : Seq μ) (h : Stripe i x) :
    digits g x = number i ((g i).val x) := by
  have ex : ∃ n, Stripe n x := ⟨i,h⟩
  unfold digits
  rw [dite_eq_left ex,stripe_unique ex.choose_spec h]

theorem digits_meas (L : Laws μ) (g : Seq μ) (i : Nat) :
    μ.borel (fun x => digits g x = i) := by
  have stripes (n) := L.measurable _ (stripe_open n)
  have separate (P Q : Event X) (a : μ.borel P) (b : μ.borel Q) :
      μ.borel (fun x => P x ∨ Q x) := by
    have e : (fun x => P x ∨ Q x) = fun x => ¬ (¬ P x ∧ ¬ Q x) := by
      funext x; apply propext; grind
    rw [e]
    exact μ.neg _ (μ.inter _ _ (μ.neg _ a) (μ.neg _ b))
  have e : (fun x => digits g x = i) =
      fun x => ((¬ ∃ n, Stripe n x) ∧ 0 = i) ∨
        ∃ n, Stripe n x ∧ number n ((g n).val x) = i := by
    funext x; apply propext
    by_cases h : ∃ n, Stripe n x
    · constructor
      · intro he
        exact .inr ⟨_,h.choose_spec,(digit g h.choose_spec).symm.trans he⟩
      · rintro (p|⟨n,t,hv⟩)
        · exact False.elim (p.1 h)
        · exact (digit g t).trans hv
    · simp [digits,h]
      exact fun n hx => False.elim (h ⟨n,hx⟩)
  rw [e]
  refine separate _ _ (μ.inter _ _ (μ.neg _ (μ.count _ stripes)) (μ.all _)) ?_
  apply μ.count
  intro n
  apply μ.inter _ _ (stripes n)
  have eq : (fun x => number n ((g n).val x) = i) =
      fun x => ((g n).val x ∧ 2*n+1 = i) ∨ (¬(g n).val x ∧ 2*n+2 = i) := by
    funext x; by_cases h : (g n).val x <;> simp [number,h]
  rw [eq]
  exact separate _ _ (μ.inter _ _ (g n).property (μ.all _))
    (μ.inter _ _ (μ.neg _ (g n).property) (μ.all _))

noncomputable def partition (L : Laws μ) (g : Seq μ) : Label μ :=
  ⟨digits g,digits_meas L g⟩

theorem a_point {A P : Event X} (a : ¬ Null μ A) (p : μ.ae P) :
    ∃ x, A x ∧ P x := by
  apply Classical.byContradiction
  intro h
  exact a (μ.ae_mono p (fun x hp ha => h ⟨x,ha,hp⟩))

theorem decides (L : Laws μ) (B : Label μ) (g : Seq μ)
    (h : Almost μ (partition L g) B) :
    ∃ k, ∀ n, k ≤ n → ∃ b, BelowSide μ (cell L B n).val.val (g n).val b := by
  obtain ⟨k,f,hf⟩ := h
  refine ⟨k,fun n hn => ?_⟩
  obtain ⟨x,hx,ex⟩ := a_point (cell L B n).property hf
  refine ⟨decide ((g n).val x),μ.ae_mono hf ?_⟩
  intro y ey hy
  rw [decide_eq_true_iff]
  have same : B.f y = B.f x := hy.2.trans hx.2.symm
  have e : merge k (digits g y) = merge k (digits g x) :=
    ey.trans ((congrArg f same).trans ex.symm)
  rw [digit g hy.1,digit g hx.1] at e
  have above (p) : ¬ number n p < k := by have := number_large n p; omega
  simp only [merge,above,ite_false] at e
  exact number_eq _ _ _ (Nat.succ.inj e)

noncomputable def test (L : Laws μ) (g : Seq μ) (B : Label μ) (n : Nat) :=
  BelowSide μ (cell L B n).val.val (g n).val true

theorem side_test (L : Laws μ) (g : Seq μ) (B : Label μ) (n : Nat) (b : Bool)
    (h : ∃ v, BelowSide μ (cell L B n).val.val (g n).val v)
    (side : test L g B n ↔ b = true) :
    BelowSide μ (cell L B n).val.val (g n).val b := by
  cases b with
  | true => exact side.mpr rfl
  | false =>
    obtain ⟨v,hv⟩ := h
    cases v with
    | true => exact False.elim (Bool.false_ne_true (side.mp hv))
    | false => exact hv

noncomputable def output (L : Laws μ) (B : Label μ) (S : InfiniteSet) : Supported μ := by
  let zero : Borel μ := ⟨fun _ => False,μ.all _⟩
  refine ⟨fun n => if S.val n then (cell L B n).val else zero, fun k => ?_⟩
  obtain ⟨n,hn,e⟩ := S.property k
  exact ⟨n,hn,by simpa only [positive,e,ite_true] using (cell L B n).property⟩

def Join {A B C D : Type} (R : A → B → Prop) (S : C → D → Prop)
    (x : A × (B → C)) (y : B × D) :=
  R x.1 y.1 ∧ S (x.2 y.1) y.2

theorem upper (L : Laws μ) : Tukey (Reduced μ) (Join (Almost μ) Classic) := by
  refine ⟨fun g => (partition L g,test L g),fun y => output L y.1 y.2,?_⟩
  rintro g ⟨B,S⟩ ⟨ha,b,m,h⟩
  obtain ⟨k,hk⟩ := decides L B g ha
  refine ⟨b,max m k,fun n hn => ?_⟩
  by_cases e : S.val n
  · simp only [output,e,ite_true]
    exact side_test L g B n b (hk n (by omega)) (h n (by omega) e)
  · simp only [output,e,ite_false]
    exact L.conull _ (fun _ a => False.elim a)

end RandomPart.Coin
