import Chromatic

namespace Chromatic
abbrev Marker := Nat → Option Nat

def Unbounded (S : Nat → Prop) : Prop := ∀ n, ∃ m, n ≤ m ∧ S m

theorem not_unbounded_bound {S : Nat → Prop} (h : ¬ Unbounded S) :
    ∃ N, ∀ m ≥ N, ¬S m := by
  classical
  apply Classical.byContradiction
  intro hn
  apply h
  intro n
  apply Classical.byContradiction
  intro hh
  exact hn ⟨n, fun m hm hs => hh ⟨m,hm,hs⟩⟩

def Eventually (S : Nat → Prop) : Prop := ∃ N, ∀ m ≥ N, S m

def Above (v : Option Nat) (k : Nat) : Prop :=
  match v with
  | none => True
  | some n => k < n

def CoordConverges (s : Nat → Option Nat) (p : Option Nat) : Prop :=
  match p with
  | some n => Eventually (fun i => s i = some n)
  | none => ∀ k, Eventually (fun i => Above (s i) k)

def Converges (s : Nat → Marker) (p : Marker) : Prop :=
  ∀ k, CoordConverges (fun n => s n k) (p k)

theorem increasing_ge {f : Nat → Nat} (hf : Increasing f) (n : Nat) : n ≤ f n := by
  induction n with
  | zero => omega
  | succ n ih => have h := hf n (n+1) (by omega); omega

theorem eventually_subseq {P : Nat → Prop} (h : Eventually P) {f : Nat → Nat}
    (hf : Increasing f) : Eventually (fun n => P (f n)) := by
  obtain ⟨N,hN⟩ := h
  exact ⟨N,fun n hn => hN (f n) (Nat.le_trans hn (increasing_ge hf n))⟩

theorem coord_subseq {s : Nat → Option Nat} {p : Option Nat}
    (h : CoordConverges s p) {f : Nat → Nat} (hf : Increasing f) :
    CoordConverges (fun n => s (f n)) p := by
  cases p with
  | none => exact fun k => eventually_subseq (h k) hf
  | some k => exact eventually_subseq h hf

theorem coord_compact (s : Nat → Option Nat) :
    ∃ p : Option Nat, ∃ f, Increasing f ∧ CoordConverges (fun n => s (f n)) p := by
  classical
  by_cases h : ∃ k, Unbounded (fun n => s n = some k)
  · obtain ⟨k,hk⟩ := h
    obtain ⟨f,hf,hc⟩ : ∃ t, Increasing t ∧ ∀ i, s (t i) = some k := by
      let f : Nat → Nat := fun n => Classical.choose (hk n)
      have hf : ∀ n, n ≤ f n ∧ s (f n) = some k := fun n => Classical.choose_spec (hk n)
      let seq : Nat → Nat := Nat.rec (f 0) (fun _ x => f (x+1))
      have hs : ∀ n, seq n < seq (n+1) := fun n => Nat.lt_of_succ_le (hf (seq n+1)).1
      have hm : ∀ b a, a ≤ b → seq a ≤ seq b := by
        intro b
        induction b with
        | zero =>
          intro a ha
          have he : a = 0 := by omega
          rw [he]; exact Nat.le_refl _
        | succ b ih =>
          intro a ha
          by_cases he : a = b+1
          · rw [he]; exact Nat.le_refl _
          · exact Nat.le_trans (ih a (by omega)) (Nat.le_of_lt (hs b))
      exact ⟨seq,fun i j hij => Nat.lt_of_lt_of_le (hs i) (hm j (i+1) (by omega)),
        fun i => by cases i with
        | zero => exact (hf 0).2
        | succ n => exact (hf (seq n+1)).2⟩
    exact ⟨some k,f,hf,⟨0,fun n _ => hc n⟩⟩
  · have hb : ∀ k, ∃ N, ∀ m ≥ N, Above (s m) k := by
      intro k
      induction k with
      | zero =>
        obtain ⟨N,hN⟩ := not_unbounded_bound (fun hh => h ⟨0,hh⟩)
        refine ⟨N,fun m hm => ?_⟩
        cases he : s m with
        | none => trivial
        | some j =>
          have hj : j ≠ 0 := fun h' => hN m hm (by simpa [h'] using he)
          exact Nat.pos_of_ne_zero hj
      | succ k ih =>
        obtain ⟨N,hN⟩ := ih
        obtain ⟨M,hM⟩ := not_unbounded_bound (fun hh => h ⟨k+1,hh⟩)
        refine ⟨max N M,fun m hm => ?_⟩
        have hp := hN m (by omega)
        cases he : s m with
        | none => trivial
        | some j =>
          have hj : j ≠ k+1 := fun h' => hM m (by omega) (by simpa [h'] using he)
          rw [he] at hp
          change k < j at hp
          change k+1 < j
          omega
    exact ⟨none,id,fun i j h => h,hb⟩


theorem increasing_of_steps {f : Nat → Nat} (h : ∀ n, f n < f (n+1)) :
    Increasing f := by
  have hm : ∀ b a, a ≤ b → f a ≤ f b := by
    intro b
    induction b with
    | zero =>
      intro a ha
      have he : a = 0 := by omega
      rw [he]; exact Nat.le_refl _
    | succ b ih =>
      intro a ha
      by_cases he : a = b+1
      · rw [he]; exact Nat.le_refl _
      · exact Nat.le_trans (ih a (by omega)) (Nat.le_of_lt (h b))
  exact fun i j hij => Nat.lt_of_lt_of_le (h i) (hm j (i+1) (by omega))

theorem unbounded_enumeration {S : Nat → Prop} (h : Unbounded S) :
    ∃ f, Increasing f ∧ ∀ i, S (f i) := by
  let next := fun n => Classical.choose (h n)
  have hn : ∀ n, n ≤ next n ∧ S (next n) := fun n => Classical.choose_spec (h n)
  let f : Nat → Nat := Nat.rec (next 0) (fun _ i => next (i+1))
  exact ⟨f,increasing_of_steps (fun n => Nat.lt_of_succ_le (hn (f n+1)).1),
    fun i => by cases i with
    | zero => exact (hn 0).2
    | succ n => exact (hn (f n+1)).2⟩

noncomputable def coordLimit (s : Nat → Option Nat) : Option Nat :=
  Classical.choose (coord_compact s)

noncomputable def coordThin (s : Nat → Option Nat) : Nat → Nat :=
  Classical.choose (Classical.choose_spec (coord_compact s))

theorem coordThin_spec (s : Nat → Option Nat) :
    Increasing (coordThin s) ∧ CoordConverges (fun i => s (coordThin s i)) (coordLimit s) :=
  Classical.choose_spec (Classical.choose_spec (coord_compact s))

noncomputable def thinStage (s : Nat → Marker) : Nat → Nat → Nat
  | 0 => id
  | n+1 => fun i => thinStage s n (coordThin (fun j => s (thinStage s n j) n) i)

noncomputable def markerLimit (s : Nat → Marker) : Marker :=
  fun n => coordLimit (fun j => s (thinStage s n j) n)

theorem thinStage_increasing (s : Nat → Marker) (n : Nat) :
    Increasing (thinStage s n) := by
  induction n with
  | zero => exact fun i j h => h
  | succ n ih =>
    intro i j hij
    exact ih _ _ ((coordThin_spec _).1 i j hij)

theorem thinStage_nested (s : Nat → Marker) {a b : Nat} (hab : a ≤ b) (i : Nat) :
    ∃ j ≥ i, thinStage s b i = thinStage s a j := by
  induction b generalizing i with
  | zero =>
    have he : a = 0 := by omega
    subst a
    exact ⟨i,Nat.le_refl _,rfl⟩
  | succ b ih =>
    by_cases he : a = b+1
    · subst a; exact ⟨i,Nat.le_refl _,rfl⟩
    · let t := coordThin (fun j => s (thinStage s b j) b)
      obtain ⟨j,hj,heq⟩ := ih (by omega) (t i)
      exact ⟨j,Nat.le_trans (increasing_ge (coordThin_spec _).1 i) hj,heq⟩

noncomputable def diagonalThin (s : Nat → Marker) (i : Nat) : Nat :=
  thinStage s (i+1) i

theorem diagonal_increasing (s : Nat → Marker) : Increasing (diagonalThin s) := by
  apply increasing_of_steps
  intro n
  obtain ⟨j,hj,heq⟩ := thinStage_nested s (a := n+1) (b := n+2) (by omega) (n+1)
  change thinStage s (n+1) n < thinStage s (n+2) (n+1)
  rw [heq]
  exact thinStage_increasing s (n+1) n j (by omega)

theorem diagonal_eventual (s : Nat → Marker) (k : Nat) {P : Marker → Prop}
    (h : Eventually (fun j => P (s (thinStage s (k+1) j)))) :
    Eventually (fun i => P (s (diagonalThin s i))) := by
  obtain ⟨N,hN⟩ := h
  refine ⟨max k N,fun i hi => ?_⟩
  obtain ⟨j,hj,heq⟩ := thinStage_nested s (a := k+1) (b := i+1) (by omega) i
  change P (s (thinStage s (i+1) i))
  rw [heq]
  exact hN j (by omega)

-- Sequential compactness of the countable product of one-point compactifications.
theorem marker_compact (s : Nat → Marker) :
    ∃ p : Marker, ∃ f, Increasing f ∧ Converges (fun i => s (f i)) p := by
  refine ⟨markerLimit s, diagonalThin s, diagonal_increasing s, fun k => ?_⟩
  have h : CoordConverges (fun i => s (thinStage s (k+1) i) k) (markerLimit s k) :=
    (coordThin_spec (fun j => s (thinStage s k j) k)).2
  cases hp : markerLimit s k with
  | none =>
    rw [hp] at h
    exact fun m => diagonal_eventual s k (P := fun p => Above (p k) m) (h m)
  | some n =>
    rw [hp] at h
    exact diagonal_eventual s k (P := fun p => p k = some n) h


def pairTag : Nat → Nat → Nat
  | 0, j => 2*j+1
  | i+1, j => 2*pairTag i j

theorem pairTag_inj {i j k l : Nat} (h : pairTag i j = pairTag k l) :
    i = k ∧ j = l := by
  induction i generalizing j k l with
  | zero =>
    cases k with
    | zero =>
      simp only [pairTag] at h
      exact ⟨rfl,by omega⟩
    | succ k =>
      simp only [pairTag] at h
      omega
  | succ i ih =>
    cases k with
    | zero =>
      simp only [pairTag] at h
      omega
    | succ k =>
      simp only [pairTag] at h
      obtain ⟨hi,hj⟩ := ih (by omega : pairTag i j = pairTag k l)
      exact ⟨congrArg Nat.succ hi,hj⟩

theorem pairTag_inc (i : Nat) : Increasing (pairTag i) := by
  induction i with
  | zero => intro j k h; simp only [pairTag]; omega
  | succ i ih => intro j k h; simp only [pairTag]; have := ih j k h; omega

theorem diagonal_select {S : Nat → Nat → Prop} (h : ∀ i, Unbounded (S i)) :
    ∃ f : Nat → Nat → Nat,
      (∀ i j, S i (f i j)) ∧ (∀ i, Increasing (f i)) ∧
      (∀ i j k l, f i j = f k l → i = k ∧ j = l) := by
  classical
  let rowAt : Nat → Nat := fun n =>
    if hh : ∃ i, ∃ j, pairTag i j = n then Classical.choose hh else 0
  have hrow : ∀ i j, rowAt (pairTag i j) = i := by
    intro i j
    have he : ∃ k, ∃ l, pairTag k l = pairTag i j := ⟨i,j,rfl⟩
    simp only [rowAt,dite_eq_left he]
    obtain ⟨l,hl⟩ := Classical.choose_spec he
    exact (pairTag_inj hl).1
  let next := fun n lo => Classical.choose (h (rowAt n) lo)
  have hnext : ∀ n lo, lo ≤ next n lo ∧ S (rowAt n) (next n lo) :=
    fun n lo => Classical.choose_spec (h (rowAt n) lo)
  let seq : Nat → Nat := Nat.rec (next 0 0) (fun n prev => next (n+1) (prev+1))
  have hseq : ∀ n, seq n < seq (n+1) := fun n => Nat.lt_of_succ_le (hnext (n+1) (seq n+1)).1
  have hmem : ∀ n, S (rowAt n) (seq n) := by
    intro n
    cases n with
    | zero => exact (hnext 0 0).2
    | succ n => exact (hnext (n+1) (seq n+1)).2
  have hinc := increasing_of_steps hseq
  let f := fun i j => seq (pairTag i j)
  refine ⟨f,?_,fun i j k hjk => hinc _ _ (pairTag_inc i j k hjk),?_⟩
  · intro i j
    change S i (seq (pairTag i j))
    simpa only [hrow] using hmem (pairTag i j)
  · intro i j k l hh
    apply pairTag_inj
    rcases Nat.lt_trichotomy (pairTag i j) (pairTag k l) with he | he | he
    · have := hinc _ _ he; exact False.elim (Nat.ne_of_lt this hh)
    · exact he
    · have := hinc _ _ he; exact False.elim (Nat.ne_of_lt this hh.symm)

theorem disjoint_refinement (a : Nat → Nat → Nat) (ha : ∀ i, Increasing (a i)) :
    ∃ f : Nat → Nat → Nat, (∀ i, Increasing (f i)) ∧
      (∀ i j k l, a i (f i j) = a k (f k l) → i = k ∧ j = l) := by
  have hub : ∀ i, Unbounded (fun n => ∃ j, a i j = n) :=
    fun i n => ⟨a i n,increasing_ge (ha i) n,n,rfl⟩
  obtain ⟨b,hb,hinc,hdisj⟩ := diagonal_select hub
  let f := fun i j => Classical.choose (hb i j)
  have hf : ∀ i j, a i (f i j) = b i j := fun i j => Classical.choose_spec (hb i j)
  refine ⟨f,?_,fun i j k l hh => hdisj i j k l ((hf i j).symm.trans (hh.trans (hf k l)))⟩
  intro i j k hjk
  have hh := hinc i j k hjk
  rw [← hf,← hf] at hh
  apply Classical.byContradiction
  intro hn
  rcases Nat.lt_or_eq_of_le (Nat.le_of_not_gt hn) with h | h
  · have := ha i _ _ h
    omega
  · rw [h] at hh
    exact Nat.lt_irrefl _ hh

theorem unbounded_finite_color {n : Nat} (f : Nat → Fin n) :
    ∃ c : Fin n, Unbounded (fun i => f i = c) := by
  classical
  apply Classical.byContradiction
  intro hn
  have h : ∀ c : Fin n, ∃ N, ∀ i ≥ N, f i ≠ c :=
    fun c => not_unbounded_bound (fun h => hn ⟨c,h⟩)
  let bound := fun c => Classical.choose (h c)
  have hb : ∀ c : Fin n, ∀ i ≥ bound c, f i ≠ c := fun c => Classical.choose_spec (h c)
  obtain ⟨N,hN⟩ := finite_bound (fun i => if hi : i < n then bound ⟨i,hi⟩ else 0) n
  have hN' : bound (f N) < N := by
    simpa using hN (f N).val (f N).isLt
  exact hb (f N) N (by omega) rfl

#print axioms coord_compact
#print axioms marker_compact
#print axioms disjoint_refinement
#print axioms unbounded_finite_color
end Chromatic
