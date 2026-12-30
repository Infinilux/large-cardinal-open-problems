import Chromatic

namespace Chromatic

def FinFirstDiff {d : Nat} (x y : Fin d → Nat) (i : Fin d) : Prop :=
  x i ≠ y i ∧ ∀ j : Fin d, j < i → x j = y j

def FinGrid {d : Nat} (r : Fin d → Nat) (g : (Fin d → Nat) → Branch) : Prop :=
  ∀ x y i, FinFirstDiff x y i → FirstDiff (g x) (g y) (r i)

theorem finGrid_exists {B : Branch → Prop} (hd : Dense B)
    {d : Nat} (r : Fin d → Nat) (hr : ∀ i j, i < j → r i < r j) :
    ∃ g, FinGrid r g ∧ ∀ x, B (g x) := by
  classical
  obtain ⟨N,hN⟩ := finite_bound (fun n => if h : n < d then r ⟨n,h⟩ else 0) d
  have hN' : ∀ i : Fin d, r i < N := by
    intro i
    simpa using hN i.val i.isLt
  let code : (Fin d → Nat) → Branch := fun x n =>
    if h : ∃ i, r i = n then x (Classical.choose h) else 0
  have hcode : ∀ x i, code x (r i) = x i := by
    intro x i
    have he : ∃ j, r j = r i := ⟨i,rfl⟩
    have heq : Classical.choose he = i := by
      apply Classical.byContradiction
      intro hn
      have h := Classical.choose_spec he
      have hn' : (Classical.choose he).val ≠ i.val := fun h' => hn (Fin.ext h')
      rcases Nat.lt_or_gt_of_ne hn' with ht | ht
      · have := hr (Classical.choose he) i ht
        omega
      · have := hr i (Classical.choose he) ht
        omega
    simp only [code,dite_eq_left he,heq]
  let g : (Fin d → Nat) → Branch := fun x => Classical.choose (hd (code x) N)
  have hg : ∀ x, B (g x) ∧ ∀ n < N, g x n = code x n :=
    fun x => Classical.choose_spec (hd (code x) N)
  refine ⟨g, ?_, fun x => (hg x).1⟩
  intro x y i hi
  refine ⟨?_, ?_⟩
  · rw [(hg x).2 _ (hN' i), (hg y).2 _ (hN' i), hcode, hcode]
    exact hi.1
  · intro n hn
    rw [(hg x).2 n (by have := hN' i; omega), (hg y).2 n (by have := hN' i; omega)]
    by_cases hex : ∃ j, r j = n
    · obtain ⟨j,hj⟩ := hex
      have hji : j < i := by
        apply Classical.byContradiction
        intro hh
        have hle : i.val ≤ j.val := by omega
        rcases Nat.lt_or_eq_of_le hle with hlt | he
        · have := hr i j hlt
          omega
        · have he' : i = j := Fin.ext he
          subst j; omega
      rw [← hj,hcode,hcode]
      exact hi.2 j hji
    · simp [code,hex]

-- Fix all but two grid coordinates. This gives the two-level obstruction
-- on any pair of selected levels of a finite-height grid.
def twoCoords {d : Nat} (i j : Fin d) (a b : Nat) : Fin d → Nat :=
  fun k => if k = i then a else if k = j then b else 0

theorem twoCoords_outer {d : Nat} {i j : Fin d} (hij : i < j)
    {a b c e : Nat} (h : a ≠ c) :
    FinFirstDiff (twoCoords i j a b) (twoCoords i j c e) i := by
  refine ⟨by simpa [twoCoords] using h, ?_⟩
  intro k hk
  have hki : k ≠ i := fun he => by subst k; omega
  have hkj : k ≠ j := fun he => by subst k; omega
  simp [twoCoords,hki,hkj]

theorem twoCoords_inner {d : Nat} {i j : Fin d} (hij : i < j)
    {a b e : Nat} (h : b ≠ e) :
    FinFirstDiff (twoCoords i j a b) (twoCoords i j a e) j := by
  have hji : j ≠ i := fun he => by subst j; omega
  refine ⟨by simpa [twoCoords,hji] using h, ?_⟩
  intro k hk
  have hkj : k ≠ j := fun he => by subst k; omega
  simp [twoCoords,hkj]

theorem grid_lattice {d : Nat} {r : Fin d → Nat} {g : (Fin d → Nat) → Branch}
    (hg : FinGrid r g) {i j : Fin d} (hij : i < j) :
    Lattice (fun a b => g (twoCoords i j a b)) (r i) (r j) :=
  ⟨fun _a _c _b _e h => hg _ _ i (twoCoords_outer hij h),
    fun _a _b _e h => hg _ _ j (twoCoords_inner hij h)⟩

-- Arbitrary (possibly noninjective) Katetov map, without restricting it
-- to radial maps.  The canonization output is a separate property.
def Reduction {C D : Type} (u : Nat → C) (v : Nat → D)
    (B : Branch → Prop) (F : Branch → Branch) : Prop :=
  ∀ S, Small u S → Small v (PreimageOn B F S)

def Canonized {C : Type} (u : Nat → C) {d : Nat}
    (F : Branch → Branch) (g : (Fin d → Nat) → Branch) (colors : Fin d → C) :
    Prop :=
  ∀ x y i, FinFirstDiff x y i →
    ∃ n, FirstDiff (F (g x)) (F (g y)) n ∧ u n = colors i

theorem canonical_color_consistency {C D : Type} {u : Nat → C} {v : Nat → D}
    {B : Branch → Prop} {F : Branch → Branch} (hF : Reduction u v B F)
    {d : Nat} {r : Fin d → Nat} {g : (Fin d → Nat) → Branch}
    (hg : FinGrid r g) (hB : ∀ x, B (g x))
    {colors : Fin d → C} (hc : Canonized u F g colors) :
    ∀ i j, colors i = colors j → v (r i) = v (r j) := by
  classical
  have aux : ∀ i j, i < j → colors i = colors j → v (r i) = v (r j) := by
    intro i j hij he
    apply Classical.byContradiction
    intro hn
    let grid : Nat → Nat → Branch := fun a b => g (twoCoords i j a b)
    let S : Branch → Prop := fun x => ∃ a b, F (grid a b) = x
    have hsmall : Small u S := by
      apply mono_small (c := colors i)
      intro x y hx hy n hd
      obtain ⟨a,b,rfl⟩ := hx
      obtain ⟨c,e,rfl⟩ := hy
      by_cases hac : a = c
      · subst c
        by_cases hbe : b = e
        · subst e; exact False.elim (hd.1 rfl)
        · obtain ⟨m,hm,hmc⟩ := hc _ _ j (twoCoords_inner hij hbe)
          rw [firstDiff_unique hd hm,hmc,he]
      · obtain ⟨m,hm,hmc⟩ := hc _ _ i (twoCoords_outer hij hac)
        rw [firstDiff_unique hd hm,hmc]
    have hp := hF S hsmall
    exact lattice_positive (grid_lattice hg hij) hn
      (small_mono hp (fun x hx => by
        obtain ⟨a,b,rfl⟩ := hx
        exact ⟨hB _,a,b,rfl⟩))
  intro i j he
  rcases Nat.lt_trichotomy i.val j.val with h | h | h
  · exact aux i j h he
  · rw [show i = j from Fin.ext h]
  · exact (aux j i h he.symm).symm

-- A finite canonized grid with actual levels yields its partial recoloring.
theorem extend_recoloring {C D : Type} {d : Nat}
    (a : Fin d → C) (b : Fin d → D) (defaultColor : D)
    (h : ∀ i j, a i = a j → b i = b j) :
    ∃ pi : C → D, ∀ i, pi (a i) = b i := by
  classical
  let pi : C → D := fun c => if hh : ∃ j, a j = c then
    b (Classical.choose hh) else defaultColor
  refine ⟨pi, fun i => ?_⟩
  have hh : ∃ j, a j = a i := ⟨i,rfl⟩
  simp only [pi,dite_eq_left hh]
  exact h _ i (Classical.choose_spec hh)

theorem canonical_grid_recoloring {C D : Type} {u : Nat → C} {v : Nat → D}
    {B : Branch → Prop} {F : Branch → Branch} (hF : Reduction u v B F)
    {d : Nat} {r : Fin d → Nat} {g : (Fin d → Nat) → Branch}
    (hg : FinGrid r g) (hB : ∀ x, B (g x))
    {t : Fin d → Nat} (hc : Canonized u F g (fun i => u (t i))) :
    ∃ pi : C → D, ∀ i, pi (u (t i)) = v (r i) :=
  extend_recoloring _ _ (v 0) (canonical_color_consistency hF hg hB hc)


theorem runIndex_no_skip {D : Type} (v : Nat → D) (n i : Nat)
    (h : i ≤ runIndex v n) : ∃ j ≤ n, runIndex v j = i := by
  classical
  induction n with
  | zero =>
    have hh : runIndex v 0 = 0 := rfl
    exact ⟨0, Nat.le_refl _, by omega⟩
  | succ n ih =>
    by_cases hh : i = runIndex v (n+1)
    · exact ⟨n+1,Nat.le_refl _,hh.symm⟩
    · have hstep : runIndex v (n+1) ≤ runIndex v n + 1 := by
        rw [runIndex]; split <;> omega
      obtain ⟨j,hj,he⟩ := ih (by omega)
      exact ⟨j,by omega,he⟩

def Realized {D : Type} (v : Nat → D) (i : Nat) : Prop :=
  ∃ n, runIndex v n = i

theorem realized_down {D : Type} {v : Nat → D} {i j : Nat}
    (hij : i ≤ j) (hj : Realized v j) : Realized v i := by
  obtain ⟨n,hn⟩ := hj
  obtain ⟨m,_,hm⟩ := runIndex_no_skip v n i (by omega)
  exact ⟨m,hm⟩

theorem realized_prefix {D : Type} (v : Nat → D) (n : Nat) :
    ∃ d ≤ n, ∀ i < n, Realized v i ↔ i < d := by
  classical
  induction n with
  | zero => exact ⟨0,Nat.le_refl _,fun i hi => by omega⟩
  | succ n ih =>
    obtain ⟨d,hd,h⟩ := ih
    by_cases hn : Realized v n
    · refine ⟨n+1,Nat.le_refl _, fun i hi => ⟨fun _ => hi, fun _ => ?_⟩⟩
      exact realized_down (by omega) hn
    · refine ⟨d,by omega, fun i hi => ?_⟩
      by_cases he : i = n
      · subst i; exact ⟨fun hh => False.elim (hn hh), fun hh => by omega⟩
      · exact h i (by omega)

theorem increasing_extend {d : Nat} (t : Fin d → Nat)
    (ht : ∀ i j, i < j → t i < t j) :
    ∃ T : Nat → Nat, Increasing T ∧ ∀ i : Fin d, T i.val = t i := by
  classical
  by_cases hd : d = 0
  · subst d
    exact ⟨id,fun i j h => h,fun i => Fin.elim0 i⟩
  · let last : Fin d := ⟨d-1,by omega⟩
    let T := fun i : Nat => if hi : i < d then t ⟨i,hi⟩ else t last + (i-d+1)
    refine ⟨T, ?_, fun i => by simp [T,i.isLt]⟩
    intro i j hij
    by_cases hi : i < d
    · by_cases hj : j < d
      · simp only [T,dite_eq_left hi,dite_eq_left hj]
        exact ht _ _ hij
      · simp only [T,dite_eq_left hi,dite_eq_right hj]
        have he : i ≤ last.val := by change i ≤ d-1; omega
        have hle : t ⟨i,hi⟩ ≤ t last := by
          rcases Nat.lt_or_eq_of_le he with hh | he
          · exact Nat.le_of_lt (ht _ _ hh)
          · have he' : (⟨i,hi⟩ : Fin d) = last := Fin.ext he
            rw [he']; exact Nat.le_refl _
        omega
    · have hj : ¬ j < d := by omega
      simp only [T,dite_eq_right hi,dite_eq_right hj]
      omega

-- Exact remaining mathematical input: for grids indexed by the first
-- d realized runs (d >= 2), an actual reduction yields a canonized grid
-- with actual increasing target levels.  The proof of the compactification/
-- localization lemma furnishing this input is not part of this module.
def RunCanonization {k l : Nat} (u : Nat → Fin k) (v : Nat → Fin l)
    (B : Branch → Prop) (F : Branch → Branch) : Prop :=
  ∀ d ≥ 2, ∀ r : Fin d → Nat,
    (∀ i : Fin d, runIndex v (r i) = i.val) →
    ∃ g : (Fin d → Nat) → Branch, ∃ t : Fin d → Nat,
      FinGrid r g ∧ (∀ x, B (g x)) ∧
      (∀ i j, i < j → t i < t j) ∧ Canonized u F g (fun i => u (t i))

theorem necessary_from_canonization {k l : Nat} (u : Nat → Fin k) (v : Nat → Fin l)
    {B : Branch → Prop} {F : Branch → Branch} (hF : Reduction u v B F)
    (hcanon : RunCanonization u v B F) :
    ∃ pi : Fin k → Fin l, ∃ t, Increasing t ∧
      ∀ i, Realized v i → pi (u (t i)) = runLabel v i := by
  classical
  apply finite_to_global_run_word
  intro n
  obtain ⟨d,hd,hreal⟩ := realized_prefix v n
  by_cases hsmall : d < 2
  · refine ⟨fun _ => v 0,id,fun i j h => h,fun i hi hri => ?_⟩
    have := (hreal i hi).mp hri
    have hzero : i = 0 := by omega
    subst i
    exact (runLabel_spec v 0).symm
  · have hR : ∀ i : Fin d, Realized v i.val :=
      fun i => (hreal i.val (by have := i.isLt; omega)).mpr i.isLt
    let r : Fin d → Nat := fun i => Classical.choose (hR i)
    have hr : ∀ i : Fin d, runIndex v (r i) = i.val :=
      fun i => Classical.choose_spec (hR i)
    obtain ⟨g,t,hg,hB,ht,hc⟩ := hcanon d (by omega) r hr
    obtain ⟨pi,hpi⟩ := canonical_grid_recoloring hF hg hB hc
    obtain ⟨T,hT,hagree⟩ := increasing_extend t ht
    refine ⟨pi,T,hT, fun i hi hri => ?_⟩
    have hid := (hreal i hi).mp hri
    let j : Fin d := ⟨i,hid⟩
    change pi (u (T j.val)) = runLabel v j.val
    rw [hagree j, hpi j, ← hr j, runLabel_spec]

-- If the canonization input is proved for arbitrary reductions, these
-- endpoints give the entire arbitrary finite-word Katetov criterion.
theorem classification_from_canonization {k l : Nat} (u : Nat → Fin k)
    (v : Nat → Fin l) {B : Branch → Prop} {e : Nat → Branch}
    (hd : Dense B) (he : Enumerates e B)
    (hcanon : ∀ F, Reduction u v B F → RunCanonization u v B F) :
    KatetovBlass u v B B ↔
      ∃ pi : Fin k → Fin l, ∃ t, Increasing t ∧
        ∀ i, Realized v i → pi (u (t i)) = runLabel v i := by
  constructor
  · rintro ⟨F,_,_,hF⟩
    exact necessary_from_canonization u v hF (hcanon F hF)
  · rintro ⟨pi,t,ht,hc⟩
    exact run_word_sufficiency hd he pi t ht hc

def Katetov {C D : Type} (u : Nat → C) (v : Nat → D)
    (A B : Branch → Prop) : Prop :=
  ∃ F : Branch → Branch, (∀ x, B x → A (F x)) ∧ Reduction u v B F

theorem kb_implies_k {C D : Type} {u : Nat → C} {v : Nat → D}
    {A B : Branch → Prop} (h : KatetovBlass u v A B) : Katetov u v A B := by
  obtain ⟨F,hmap,_,hF⟩ := h
  exact ⟨F,hmap,hF⟩

theorem arbitrary_classification_from_canonization {k l : Nat} (u : Nat → Fin k)
    (v : Nat → Fin l) {B : Branch → Prop} {e : Nat → Branch}
    (hd : Dense B) (he : Enumerates e B)
    (hcanon : ∀ F, (∀ x, B x → B (F x)) → Reduction u v B F →
      RunCanonization u v B F) :
    Katetov u v B B ↔
      ∃ pi : Fin k → Fin l, ∃ t, Increasing t ∧
        ∀ i, Realized v i → pi (u (t i)) = runLabel v i := by
  constructor
  · rintro ⟨F,hmap,hF⟩
    exact necessary_from_canonization u v hF (hcanon F hmap hF)
  · rintro ⟨pi,t,ht,hc⟩
    exact kb_implies_k (run_word_sufficiency hd he pi t ht hc)

#print axioms arbitrary_classification_from_canonization
#print axioms finGrid_exists
#print axioms grid_lattice
#print axioms canonical_color_consistency
#print axioms canonical_grid_recoloring
#print axioms necessary_from_canonization
#print axioms classification_from_canonization
end Chromatic
