import Std

/-!
# Hamkins–Yao Q18 (first clause and ZF follow-up) and Q19

Only the deductions in the consolidated proof. Worlds denote classes.
The first-prong theorem, collapse facts, ground coding, downward set
directedness and Grigorieff §10.1 are inputs. An actual ordinary history
has to follow its defining clauses only until a first failed ground test.
-/
namespace HODGrounds
open Std
universe u v
abbrev World (U : Type u) := U → Prop
variable {U : Type u} {O : Type v} [LT O] [LE O] [IsLinearOrder O] [LawfulOrderLT O]
def Sub (M N : World U) := ∀ x, M x → N x

structure Stages (O : Type v) [LT O] [LE O] where
  wf : WellFounded (α := O) (· < ·)
  zero : O
  succ : O → O
  limit : O → Prop
  lt : ∀ i, i < succ i
  next : ∀ i j, i < j → succ i ≤ j
  cases : ∀ i, i = zero ∨ (∃ j, i = succ j) ∨ limit i
  bottom : ∀ i, zero ≤ i
  below : ∀ i j, limit j → i < j → succ i < j
  succ_le : ∀ i j, i ≤ j → succ i ≤ succ j

/-- First W holds for worlds in the first prong. G M W is the ZFC
ground relation. Z M W allows M to be choiceless. -/
structure Geology (U : Type u) where
  hod : World U → World U
  First : World U → Prop
  AC : World U → Prop
  G : World U → World U → Prop
  Z : World U → World U → Prop
  weaker : ∀ {M W}, G M W → Z M W
  self : ∀ W, First W → G W W
  sub : ∀ {M W}, G M W → Sub M W
  subZF : ∀ {M W}, Z M W → Sub M W
  compose : ∀ {N M W}, G N M → G M W → G N W
  middle : ∀ {N M W}, G N W → Sub N M → Sub M W → AC M → G N M ∧ G M W
  ac : ∀ {M W}, G M W → AC M
  hodAC : ∀ {M W}, Z M W → AC (hod M)
  inner : ∀ {M W}, Z M W → Sub (hod M) M
  invariant : ∀ {M W}, G M W → (First M ↔ First W)
  first_ground : ∀ W, First W → G (hod W) W
  /-- SVC collapse, product interchange and weak homogeneity.
  M = N[K], E = W[K]. No ground assertion for HOD of N here. -/
  collapse : ∀ {N W}, First W → Z N W →
    ∃ M E, G W E ∧ G M E ∧ Sub (hod M) (hod N) ∧ Sub N M

variable (A : Geology U) {N V : World U}

theorem successor (h : A.First V) (z : A.Z N V) : A.G (A.hod N) V := by
  obtain ⟨M,E,v,m,lower,upper⟩ := A.collapse h z
  have firstM := (A.invariant m).mpr ((A.invariant v).mp h)
  have mid := (A.middle (A.first_ground M firstM) lower
    (fun x e => upper x (A.inner z x e)) (A.hodAC z)).2
  have inV : Sub (A.hod N) V := by
    -- The choiceless ground lies inside V.
    exact fun x e => A.subZF z x (A.inner z x e)
  exact (A.middle (A.compose mid m) inV (A.sub v) (A.ac v)).1

variable (S : Stages O)

def Meet (K : O → World U) (l : O) : World U := fun x => ∀ i, i < l → K i x

structure Tower (V : World U) (K : O → World U) : Prop where
  start : K S.zero = V
  next : ∀ i, (∀ j, j ≤ i → A.Z (K j) V) → K (S.succ i) = A.hod (K i)
  lim : ∀ l, S.limit l → (∀ i, i < l → A.Z (K i) V) → K l = Meet K l

/-- The fixed W is a common ordinary ground of the earlier successors.
The parameter removal law substitutes ordinal definitions for the
finitely many allowed W parameters. -/
structure Relative (V : World U) (K : O → World U) where
  rel : World U → World U → World U
  remove : ∀ W M, A.Z M V → Sub W (A.hod M) → rel W M = A.hod M
  directed : ∀ l, S.limit l → (∀ i, S.succ i < l → A.G (K (S.succ i)) V) →
    ∃ W, A.G W V ∧ ∀ i, S.succ i < l → Sub W (K (S.succ i))
  grigorieff : ∀ W, A.G W V → ∀ l, ∃ X : O → World U,
    X S.zero = V ∧ (∀ i, S.succ i ≤ l → X (S.succ i) = rel W (X i)) ∧
    (∀ i, S.limit i → i ≤ l → X i = Meet X i) ∧ A.Z (X l) V

variable {K : O → World U} (T : Tower A S V K) (R : Relative A S V K)

include T R in
theorem limit_ground (h : A.First V) (l : O) (hl : S.limit l)
    (prev : ∀ i, i < l → A.Z (K i) V) : A.Z (K l) V := by
  have sn (i) (e : S.succ i < l) : K (S.succ i) = A.hod (K i) :=
    T.next i fun j g => prev j (lt_of_le_of_lt g (lt_trans (S.lt i) e))
  have sg (i) (e : S.succ i < l) : A.G (K (S.succ i)) V := by
    rw [sn i e]
    exact successor A h (prev i (lt_trans (S.lt i) e))
  obtain ⟨W, hw, sub⟩ := R.directed l hl sg
  obtain ⟨X, x0, xs, xl, g⟩ := R.grigorieff W hw l
  -- Compare through l, without any ground hypothesis on K l.
  have eq (i) (hi : i ≤ l) : K i = X i := by
    induction i using S.wf.induction with
    | h i ih =>
      rcases S.cases i with rfl | ⟨j, rfl⟩ | lim
      · exact T.start.trans x0.symm
      · have jlt := lt_of_lt_of_le (S.lt j) hi
        have e := S.below j l hl jlt
        have w := sub j e
        rw [sn j e] at w
        rw [sn j e, xs j hi, ← ih j (S.lt j) (le_of_lt jlt), R.remove W _ (prev j jlt) w]
      · rw [T.lim i lim (fun k hk => prev k (lt_of_lt_of_le hk hi)), xl i lim hi]
        funext x
        apply propext
        constructor
        · intro f j hj
          rw [← ih j hj (le_trans (le_of_lt hj) hi)]
          exact f j hj
        · intro f j hj
          rw [ih j hj (le_trans (le_of_lt hj) hi)]
          exact f j hj
  rw [eq l (le_refl l)]
  exact g

include T R in
theorem q18 (h : A.First V) :
    (∀ i, A.Z (K i) V) ∧ ∀ i, A.G (K (S.succ i)) V := by
  have allZ (i) : A.Z (K i) V := by
    induction i using S.wf.induction with
    | h i ih =>
      rcases S.cases i with rfl | ⟨j, rfl⟩ | lim
      · rw [T.start]
        exact A.weaker (A.self V h)
      · rw [T.next j (fun k hk => ih k (lt_of_le_of_lt hk (S.lt j)))]
        exact A.weaker (successor A h (ih j (S.lt j)))
      · exact limit_ground A S T R h i lim ih
  refine ⟨allZ, fun i => ?_⟩
  rw [T.next i (fun j _ => allZ j)]
  exact successor A h (allZ i)


/-- Along any finite path of grounds and extensions. -/
inductive Reach (V : World U) : World U → Prop
  | here : Reach V V
  | up {M W} : Reach V M → A.G M W → Reach V W
  | down {M W} : Reach V W → A.G M W → Reach V M

universe w
/-- Ordinary downward directedness and the complete-subalgebra bound.
The available stages must be long enough for Hartogs for the chosen
set of codes I. No repetition of iterates is assumed. -/
structure GroundFacts : Prop where
  common : ∀ {B M W}, A.G B W → A.G M W → ∃ C, A.G C B ∧ A.G C M
  codes : ∀ B W, A.G B W → ∃ (I : Type w) (c : World U → I),
    (¬ ∃ f : O → I, Function.Injective f) ∧
    ∀ X Y, A.G B X → A.G X W → A.G B Y → A.G Y W → c X = c Y → X = Y

private theorem pred_le {i j : O} (lt : i < S.succ j) : i ≤ j := by
  have := S.next j i
  grind

include T in
private theorem earlier (z : ∀ i, A.Z (K i) V) (j i : O) (ij : i ≤ j) : Sub (K j) (K i) := by
  induction j using S.wf.induction generalizing i with
  | h j ih =>
    by_cases eq : i = j
    · subst i
      exact fun _ e => e
    have lt : i < j := by grind
    rcases S.cases j with rfl | ⟨k, rfl⟩ | lim
    · have := S.bottom i
      grind
    · rw [T.next k (fun a _ => z a)]
      exact fun x e => ih k (S.lt k) i (pred_le S lt) x (A.inner (z k) x e)
    · rw [T.lim j lim (fun a _ => z a)]
      exact fun _ e => e i lt

include T in
/-- An equal pair of successors forces a fixed point, and intersections
at later limits keep the fixed model. -/
private theorem stabilize (z : ∀ i, A.Z (K i) V)
    (i j : O) (lt : i < j) (eq : K (S.succ i) = K (S.succ j)) :
    ∃ a, ∀ b, a ≤ b → K b = K a := by
  let a := S.succ i
  have desc := earlier A S T z
  have fixed : K (S.succ a) = K a := by
    funext x
    apply propext
    refine ⟨desc _ _ (le_of_lt (S.lt a)) x, ?_⟩
    intro hx
    exact desc _ _ (S.succ_le _ _ (S.next i j lt)) x (eq ▸ hx : K (S.succ j) x)
  have low (b) : Sub (K a) (K b) := by
    induction b using S.wf.induction with
    | h b ih =>
      by_cases le : b ≤ a
      · exact desc _ _ le
      have ab : a < b := by grind
      rcases S.cases b with rfl | ⟨k, rfl⟩ | lim
      · have := S.bottom a
        grind
      · have ka : K k = K a := by
          funext x
          exact propext ⟨desc k a (pred_le S ab) x, ih k (S.lt k) x⟩
        have next (d) := T.next d fun m _ => z m
        rw [next k, ka, ← next a, fixed]
        exact fun _ e => e
      · rw [T.lim b lim (fun m _ => z m)]
        exact fun x e k hk => ih k hk x e
  exact ⟨a, fun b ab => funext fun x => propext ⟨desc b a ab x, low b x⟩⟩


include T R in
/-- Q19 for an arbitrary world V reached from the original universe D. -/
theorem q19 (F : GroundFacts.{u,v,w} (O := O) A) {D B : World U}
    (h : A.First D) (bed : A.G B D) (minimal : ∀ C, A.G C B → C = B)
    (path : Reach A D V) : ∃ a, ∀ b, a ≤ b → K b = K a := by
  have below {M W} (base : A.G B W) (gm : A.G M W) : A.G B M := by
    obtain ⟨C, cb, cm⟩ := F.common base gm
    rw [minimal C cb] at cm
    exact cm
  have transport {Y} (p : Reach A D Y) : A.First Y ∧ A.G B Y := by
    induction p with
    | here => exact ⟨h, bed⟩
    | up _ g ih => exact ⟨(A.invariant g).mp ih.1, A.compose ih.2 g⟩
    | down _ g ih => exact ⟨(A.invariant g).mpr ih.1, below ih.2 g⟩
  obtain ⟨first, bv⟩ := transport path
  obtain ⟨z, sg⟩ := q18 A S T R first
  obtain ⟨I, code, bound, separate⟩ := F.codes B V bv
  let f (i) := K (S.succ i)
  have rep : ∃ i j, i < j ∧ f i = f j := by
    apply Classical.byContradiction
    intro no
    apply bound
    refine ⟨fun i => code (f i), ?_⟩
    intro i j eq
    have same := separate (f i) (f j) (below bv (sg i)) (sg i) (below bv (sg j)) (sg j) eq
    by_cases left : i < j
    · exact (no ⟨i, j, left, same⟩).elim
    by_cases right : j < i
    · exact (no ⟨j, i, right, same.symm⟩).elim
    grind
  obtain ⟨i, j, lt, eq⟩ := rep
  exact stabilize A S T z i j lt eq

#print axioms successor
#print axioms limit_ground
#print axioms q18
#print axioms q19
end HODGrounds
