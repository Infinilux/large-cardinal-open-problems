import Std

namespace Chromatic
abbrev Branch := Nat → Nat
def FirstDiff (x y : Branch) (n : Nat) : Prop :=
  x n ≠ y n ∧ ∀ m < n, x m = y m

theorem firstDiff_symm {x y : Branch} {n : Nat} (h : FirstDiff x y n) :
    FirstDiff y x n := ⟨Ne.symm h.1, fun m hm => (h.2 m hm).symm⟩

theorem firstDiff_unique {x y : Branch} {m n : Nat}
    (hm : FirstDiff x y m) (hn : FirstDiff x y n) : m = n := by
  apply Classical.byContradiction
  intro h
  rcases Nat.lt_or_gt_of_ne h with h | h
  · exact hm.1 (hn.2 m h)
  · exact hn.1 (hm.2 n h)

theorem firstDiff_of_ne {x y : Branch} (h : x ≠ y) :
    ∃ n, FirstDiff x y n := by
  classical
  have ex : ∃ n, x n ≠ y n := by
    apply Classical.byContradiction
    intro hn
    exact h (funext fun n => Classical.byContradiction fun he => hn ⟨n, he⟩)
  obtain ⟨n, hn⟩ := ex
  have aux : ∀ n, x n ≠ y n → ∃ k, FirstDiff x y k := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro hn
      by_cases hh : ∃ m < n, x m ≠ y m
      · obtain ⟨m, hm, he⟩ := hh
        exact ih m hm he
      · exact ⟨n, hn, fun m hm => Classical.byContradiction fun he => hh ⟨m, hm, he⟩⟩
  exact aux n hn

theorem firstDiff_min {x y z : Branch} {r s : Nat}
    (hr : FirstDiff x y r) (hs : FirstDiff x z s) (h : r < s) :
    FirstDiff y z r :=
  ⟨fun he => hr.1 ((hs.2 r h).trans he.symm),
    fun i hi => (hr.2 i hi).symm.trans (hs.2 i (Nat.lt_trans hi h))⟩

theorem firstDiff_ge {x y z : Branch} {r s t : Nat}
    (hr : FirstDiff x y r) (hs : FirstDiff x z s)
    (ht : FirstDiff y z t) : min r s ≤ t := by
  apply Classical.byContradiction
  intro h
  have h1 : t < r := by omega
  have h2 : t < s := by omega
  exact ht.1 ((hr.2 t h1).symm.trans (hs.2 t h2))

def Dense (B : Branch → Prop) : Prop :=
  ∀ (p : Branch) (n : Nat), ∃ b, B b ∧ ∀ i < n, b i = p i

def MonoColor {C : Type} (u : Nat → C) (A : Branch → Prop) (c : C) : Prop :=
  ∀ x y, A x → A y → ∀ n, FirstDiff x y n → u n = c

def Small {C : Type} (u : Nat → C) (A : Branch → Prop) : Prop :=
  ∃ L : List (Branch → Prop),
    (∀ S ∈ L, ∃ c, MonoColor u S c) ∧
    (∀ x, A x → ∃ S ∈ L, S x)

theorem small_mono {C : Type} {u : Nat → C} {A D : Branch → Prop}
    (h : Small u D) (he : ∀ x, A x → D x) : Small u A := by
  obtain ⟨L, hm, hc⟩ := h
  exact ⟨L, hm, fun x hx => hc x (he x hx)⟩

theorem mono_small {C : Type} {u : Nat → C} {A : Branch → Prop} {c : C}
    (h : MonoColor u A c) : Small u A :=
  ⟨[A], by intro S hS; simp only [List.mem_singleton] at hS; subst S; exact ⟨c,h⟩, fun x hx => ⟨A, by simp, hx⟩⟩

theorem small_empty {C : Type} (u : Nat → C) : Small u (fun _ => False) :=
  ⟨[], by simp, fun _ hx => False.elim hx⟩

theorem small_union {C : Type} {u : Nat → C} {A B : Branch → Prop}
    (ha : Small u A) (hb : Small u B) : Small u (fun x => A x ∨ B x) := by
  obtain ⟨L,hL,hAc⟩ := ha
  obtain ⟨M,hM,hBc⟩ := hb
  refine ⟨L ++ M, ?_, ?_⟩
  · intro S hS
    rcases List.mem_append.mp hS with h | h
    · exact hL S h
    · exact hM S h
  · intro x hx
    rcases hx with hx | hx
    · obtain ⟨S,hS,hxS⟩ := hAc x hx
      exact ⟨S,List.mem_append.mpr (Or.inl hS),hxS⟩
    · obtain ⟨S,hS,hxS⟩ := hBc x hx
      exact ⟨S,List.mem_append.mpr (Or.inr hS),hxS⟩

theorem small_finite {C : Type} (u : Nat → C) (L : List Branch) :
    Small u (fun x => x ∈ L) := by
  induction L with
  | nil => simpa using small_empty u
  | cons x L ih =>
    have hsing : Small u (fun y => y = x) :=
      mono_small (c := u 0) (by
        intro y z hy hz n hd
        exact False.elim (hd.1 (congrFun (hy.trans hz.symm) n)))
    exact small_mono (small_union hsing ih) (fun y hy => List.mem_cons.mp hy)

def Lattice (g : Nat → Nat → Branch) (r s : Nat) : Prop :=
  (∀ i k j l, i ≠ k → FirstDiff (g i j) (g k l) r) ∧
  (∀ i j l, j ≠ l → FirstDiff (g i j) (g i l) s)

def GridSet (g : Nat → Nat → Branch) : Branch → Prop :=
  fun x => ∃ i j, g i j = x

theorem lattice_exists {B : Branch → Prop} (hd : Dense B) {r s : Nat}
    (hrs : r < s) :
    ∃ g, Lattice g r s ∧ ∀ i j, B (g i j) := by
  classical
  let p : Nat → Nat → Branch := fun i j k => if k = r then i else if k = s then j else 0
  let g : Nat → Nat → Branch := fun i j => Classical.choose (hd (p i j) (s+1))
  have hg : ∀ i j, B (g i j) ∧ ∀ k < s+1, g i j k = p i j k :=
    fun i j => Classical.choose_spec (hd (p i j) (s+1))
  refine ⟨g, ⟨?_, ?_⟩, fun i j => (hg i j).1⟩
  · intro i k j l hik
    refine ⟨?_, ?_⟩
    · rw [(hg i j).2 r (by omega), (hg k l).2 r (by omega)]
      simpa [p] using hik
    · intro a ha
      rw [(hg i j).2 a (by omega), (hg k l).2 a (by omega)]
      simp [p, show a ≠ r by omega, show a ≠ s by omega]
  · intro i j l hjl
    refine ⟨?_, ?_⟩
    · rw [(hg i j).2 s (by omega), (hg i l).2 s (by omega)]
      simpa [p, show s ≠ r by omega] using hjl
    · intro a ha
      rw [(hg i j).2 a (by omega), (hg i l).2 a (by omega)]
      simp [p, show a ≠ s by omega]

theorem lattice_mono {C : Type} {u : Nat → C} {g : Nat → Nat → Branch}
    {r s : Nat} (hg : Lattice g r s) (he : u r = u s) :
    MonoColor u (GridSet g) (u r) := by
  classical
  intro x y hx hy n hn
  obtain ⟨i,j,rfl⟩ := hx
  obtain ⟨k,l,rfl⟩ := hy
  by_cases hik : i = k
  · subst k
    by_cases hjl : j = l
    · subst l
      exact False.elim (hn.1 rfl)
    · rw [firstDiff_unique hn (hg.2 i j l hjl), ← he]
  · rw [firstDiff_unique hn (hg.1 i k j l hik)]

-- A finite collection of sets concentrated in one row can be avoided.
theorem avoid_rows {L : List (Branch → Prop)} {g : Nat → Nat → Branch}
    (h : ∀ S ∈ L, (∃ i, ∀ k j, S (g k j) → k = i) ∨
      (∀ i j l, S (g i j) → S (g i l) → j = l)) :
    ∃ i, ∀ S ∈ L, ∀ j l, S (g i j) → S (g i l) → j = l := by
  classical
  have bound : ∀ L : List (Branch → Prop),
      (∀ S ∈ L, (∃ i, ∀ k j, S (g k j) → k = i) ∨
        (∀ i j l, S (g i j) → S (g i l) → j = l)) →
      ∃ N, ∀ i ≥ N, ∀ S ∈ L, ∀ j l, S (g i j) → S (g i l) → j = l := by
    intro L
    induction L with
    | nil => simp
    | cons S L ih =>
      intro hh
      obtain ⟨N, hN⟩ := ih (fun T hT => hh T (by simp [hT]))
      rcases hh S (by simp) with ⟨k,hk⟩ | hs
      · refine ⟨max N (k+1), ?_⟩
        intro i hi T hT j l hj hl
        rcases List.mem_cons.mp hT with rfl | hT
        · have := hk i j hj
          omega
        · exact hN i (by omega) T hT j l hj hl
      · refine ⟨N, ?_⟩
        intro i hi T hT j l hj hl
        rcases List.mem_cons.mp hT with rfl | hT
        · exact hs i j l hj hl
        · exact hN i hi T hT j l hj hl
  obtain ⟨N, hN⟩ := bound L h
  exact ⟨N, hN N (Nat.le_refl _)⟩

theorem avoid_column {L : List (Branch → Prop)} {g : Nat → Nat → Branch}
    {i : Nat} (h : ∀ S ∈ L, ∀ j l, S (g i j) → S (g i l) → j = l) :
    ∃ j, ∀ S ∈ L, ¬ S (g i j) := by
  classical
  have aux : ∀ L : List (Branch → Prop),
      (∀ S ∈ L, ∀ j l, S (g i j) → S (g i l) → j = l) →
      ∃ N, ∀ j ≥ N, ∀ S ∈ L, ¬ S (g i j) := by
    intro L
    induction L with
    | nil => simp
    | cons S L ih =>
      intro hh
      obtain ⟨N, hN⟩ := ih (fun T hT => hh T (by simp [hT]))
      by_cases hs : ∃ j, S (g i j)
      · obtain ⟨k,hk⟩ := hs
        refine ⟨max N (k+1), ?_⟩
        intro j hj T hT ht
        rcases List.mem_cons.mp hT with rfl | hT
        · have := hh T (by simp) j k ht hk
          omega
        · exact hN j (by omega) T hT ht
      · refine ⟨N, ?_⟩
        intro j hj T hT ht
        rcases List.mem_cons.mp hT with rfl | hT
        · exact hs ⟨j,ht⟩
        · exact hN j hj T hT ht
  obtain ⟨N,hN⟩ := aux L h
  exact ⟨N,hN N (Nat.le_refl _)⟩

theorem lattice_positive {C : Type} {v : Nat → C}
    {g : Nat → Nat → Branch} {r s : Nat} (hg : Lattice g r s)
    (hv : v r ≠ v s) : ¬ Small v (GridSet g) := by
  classical
  rintro ⟨L,hm,hc⟩
  have h : ∀ S ∈ L, (∃ i, ∀ k j, S (g k j) → k = i) ∨
      (∀ i j l, S (g i j) → S (g i l) → j = l) := by
    intro S hS
    obtain ⟨c, hcol⟩ := hm S hS
    by_cases hc : c = v s
    · left
      by_cases he : ∃ i j, S (g i j)
      · obtain ⟨i,j,hi⟩ := he
        refine ⟨i, fun k l hk => ?_⟩
        apply Classical.byContradiction
        intro hn
        exact hv ((hcol _ _ hk hi r (hg.1 k i l j hn)).trans hc)
      · exact ⟨0, fun k j hk => False.elim (he ⟨k,j,hk⟩)⟩
    · right
      intro i j l hj hl
      apply Classical.byContradiction
      intro hn
      exact hc (hcol _ _ hj hl s (hg.2 i j l hn)).symm
  obtain ⟨i,hi⟩ := avoid_rows h
  obtain ⟨j,hj⟩ := avoid_column hi
  obtain ⟨S,hS,hs⟩ := hc (g i j) ⟨i,j,rfl⟩
  exact hj S hS hs

theorem small_recolor {C D : Type} {u : Nat → C} {v : Nat → D}
    {A : Branch → Prop} (h : Small u A)
    (hcol : ∀ r s, u r = u s → v r = v s) :
    Small v A := by
  classical
  obtain ⟨L,hm,hc⟩ := h
  refine ⟨L, ?_, hc⟩
  intro S hS
  obtain ⟨c, hs⟩ := hm S hS
  by_cases he : ∃ r, u r = c
  · obtain ⟨r,hr⟩ := he
    exact ⟨v r, fun x y hx hy n hn => hcol n r ((hs x y hx hy n hn).trans hr.symm)⟩
  · exact ⟨v 0, fun x y hx hy n hn => False.elim (he ⟨n, hs x y hx hy n hn⟩)⟩

-- Assertion 1 of the candidate classification; no finiteness assumption on colors needed.
theorem inclusion_iff {C D : Type} {u : Nat → C} {v : Nat → D}
    {B : Branch → Prop} (hd : Dense B) :
    (∀ A, (∀ x, A x → B x) → Small u A → Small v A) ↔
    (∀ r s, u r = u s → v r = v s) := by
  constructor
  · intro hin r s hu
    apply Classical.byContradiction
    intro hv
    have hbad : ∀ r s, r < s → u r = u s → v r ≠ v s → False := by
      intro r s hrs hu hv
      obtain ⟨g,hg,hB⟩ := lattice_exists hd hrs
      exact lattice_positive hg hv (hin (GridSet g)
        (fun x hx => by obtain ⟨i,j,rfl⟩ := hx; exact hB i j)
        (mono_small (lattice_mono hg hu)))
    rcases Nat.lt_trichotomy r s with h | h | h
    · exact hbad r s h hu hv
    · exact hv (congrArg v h)
    · exact hbad s r h hu.symm (Ne.symm hv)
  · intro h A _ hu
    exact small_recolor hu h

theorem proper_ideal {C : Type} {u : Nat → C} {B : Branch → Prop}
    (hd : Dense B) (hne : ∃ r s, u r ≠ u s) : ¬ Small u B := by
  rintro h
  obtain ⟨r,s,hrs⟩ := hne
  have aux : ∀ r s, r < s → u r ≠ u s → False := by
    intro r s hlt hdif
    obtain ⟨g,hg,hB⟩ := lattice_exists hd hlt
    exact lattice_positive hg hdif (small_mono h (fun x hx => by
      obtain ⟨i,j,rfl⟩ := hx
      exact hB i j))
  rcases Nat.lt_trichotomy r s with hh | hh | hh
  · exact aux r s hh hrs
  · exact hrs (congrArg u hh)
  · exact aux s r hh (Ne.symm hrs)


-- First-difference distance on an injectively enumerated dictionary.
noncomputable def dist (e : Nat → Branch) (i j : Nat) : Nat := by
  classical
  exact if h : e i ≠ e j then Classical.choose (firstDiff_of_ne h) else 0

theorem dist_spec {e : Nat → Branch} {i j : Nat} (h : e i ≠ e j) :
    FirstDiff (e i) (e j) (dist e i j) := by
  unfold dist
  rw [dite_eq_left h]
  exact Classical.choose_spec (firstDiff_of_ne h)

theorem dist_symm {e : Nat → Branch} (i j : Nat) :
    dist e i j = dist e j i := by
  by_cases h : e i = e j
  · unfold dist; rw [dite_eq_right (not_not_intro h), dite_eq_right (not_not_intro h.symm)]
  · exact firstDiff_unique (dist_spec h) (firstDiff_symm (dist_spec (Ne.symm h)))

def Injective {X Y : Type} (f : X → Y) : Prop :=
  ∀ ⦃x y⦄, f x = f y → x = y

def Nondecreasing (h : Nat → Nat) : Prop :=
  ∀ a b, a ≤ b → h a ≤ h b

-- Only the two elementary three-point distance laws are needed for the construction.
structure DistanceLaws (d : Nat → Nat → Nat) : Prop where
  symm : ∀ i j, d i j = d j i
  minBound : ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
    min (d i j) (d i k) ≤ d j k
  minEq : ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
    d i j < d i k → d j k = d i j

theorem compressed_distance {e : Nat → Branch} (he : Injective e)
    {h : Nat → Nat} (hm : Nondecreasing h) :
    DistanceLaws (fun i j => h (dist e i j)) := by
  refine ⟨fun i j => congrArg h (dist_symm i j), ?_, ?_⟩
  · intro i j k hij hik hjk
    have hb := firstDiff_ge
      (dist_spec (fun hh => hij (he hh)))
      (dist_spec (fun hh => hik (he hh)))
      (dist_spec (fun hh => hjk (he hh)))
    show min (h (dist e i j)) (h (dist e i k)) ≤ h (dist e j k)
    by_cases hr : dist e i j ≤ dist e i k
    · rw [Nat.min_eq_left (hm _ _ hr)]
      exact hm _ _ (by omega)
    · rw [Nat.min_eq_right (hm _ _ (by omega))]
      exact hm _ _ (by omega)
  · intro i j k hij hik hjk hh
    have hn : dist e i j < dist e i k := by
      apply Classical.byContradiction
      intro hn
      have := hm (dist e i k) (dist e i j) (by omega)
      change h (dist e i j) < h (dist e i k) at hh
      omega
    exact congrArg h (firstDiff_unique
      (dist_spec (fun h' => hjk (he h')))
      (firstDiff_min (dist_spec (fun h' => hij (he h')))
        (dist_spec (fun h' => hik (he h'))) hn))

theorem finite_max (f : Nat → Nat) (n : Nat) (hn : n > 0) :
    ∃ k < n, ∀ i < n, f i ≤ f k := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hz : n = 0
    · subst n
      exact ⟨0, by omega, fun i hi => by
        have he : i = 0 := by omega
        rw [he]; exact Nat.le_refl _⟩
    · obtain ⟨k,hk,hmax⟩ := ih (by omega)
      by_cases h : f n ≤ f k
      · refine ⟨k, by omega, fun i hi => ?_⟩
        by_cases hi' : i = n
        · simpa [hi'] using h
        · exact hmax i (by omega)
      · refine ⟨n, by omega, fun i hi => ?_⟩
        by_cases hi' : i = n
        · simp [hi']
        · exact Nat.le_trans (hmax i (by omega)) (by omega)

theorem finite_bound (f : Nat → Nat) (n : Nat) :
    ∃ N, ∀ i < n, f i < N := by
  induction n with
  | zero => exact ⟨0, fun i hi => by omega⟩
  | succ n ih =>
    obtain ⟨N,hN⟩ := ih
    refine ⟨max N (f n + 1), fun i hi => ?_⟩
    by_cases h : i = n
    · subst i; omega
    · have := hN i (by omega); omega

structure Partial (B : Branch → Prop) (d : Nat → Nat → Nat) (n : Nat) where
  vals : Nat → Branch
  belongs : ∀ i < n, B (vals i)
  separates : ∀ i j, i < n → j < n → i ≠ j → FirstDiff (vals i) (vals j) (d i j)

theorem extension_exists {B : Branch → Prop} (hd : Dense B)
    {d : Nat → Nat → Nat} (hl : DistanceLaws d) {n : Nat}
    (p : Partial B d n) :
    ∃ q : Partial B d (n+1), ∀ i < n, q.vals i = p.vals i := by
  classical
  have b_exists : ∃ b, B b ∧ ∀ j < n, FirstDiff b (p.vals j) (d n j) := by
    by_cases hn : n = 0
    · obtain ⟨b,hb,_⟩ := hd (fun _ => 0) 0
      exact ⟨b,hb, fun j hj => by omega⟩
    · obtain ⟨k,hk,hmax⟩ := finite_max (d n) n (by omega)
      let m := d n k
      obtain ⟨N,hN⟩ := finite_bound (fun j => p.vals j m) n
      let pref : Branch := fun t => if t < m then p.vals k t else N
      obtain ⟨b,hb,hpre⟩ := hd pref (m+1)
      have hagree : ∀ t < m, b t = p.vals k t := by
        intro t ht
        simpa [pref,ht] using hpre t (by omega)
      have hb_m : b m = N := by simpa [pref] using hpre m (by omega)
      refine ⟨b,hb, fun j hj => ?_⟩
      have hnm : d n j ≤ m := hmax j hj
      by_cases hlt : d n j < m
      · have hjk : j ≠ k := by intro he; subst j; exact Nat.lt_irrefl _ hlt
        have he := hl.minEq n j k (by omega) (by omega) hjk hlt
        have hf := p.separates j k hj hk hjk
        rw [he] at hf
        refine ⟨?_, ?_⟩
        · rw [hagree _ hlt]
          exact Ne.symm hf.1
        · intro t ht
          rw [hagree t (by omega), ← hf.2 t ht]
      · have he : d n j = m := by omega
        rw [he]
        refine ⟨?_, fun t ht => ?_⟩
        · rw [hb_m]; exact Nat.ne_of_gt (hN j hj)
        · rw [hagree t ht]
          by_cases hjk : j = k
          · simp [hjk]
          · have hmin := hl.minBound n j k (by omega) (by omega) hjk
            change min (d n j) m ≤ d j k at hmin
            rw [he, Nat.min_self] at hmin
            exact ((p.separates j k hj hk hjk).2 t (by omega)).symm
  obtain ⟨b,hb,hsep⟩ := b_exists
  let f : Nat → Branch := fun i => if i = n then b else p.vals i
  have old : ∀ i < n, f i = p.vals i := by
    intro i hi
    simp [f,show i ≠ n by omega]
  have newval : f n = b := by simp [f]
  refine ⟨⟨f, ?_, ?_⟩, old⟩
  · intro i hi
    by_cases hei : i = n
    · subst i; rw [newval]; exact hb
    · rw [old i (by omega)]
      exact p.belongs i (by omega)
  · intro i j hi hj hij
    by_cases hei : i = n
    · subst i
      rw [newval,old j (by omega)]
      exact hsep j (by omega)
    · by_cases hej : j = n
      · subst j
        rw [old i (by omega),newval,hl.symm i n]
        exact firstDiff_symm (hsep i (by omega))
      · rw [old i (by omega),old j (by omega)]
        exact p.separates i j (by omega) (by omega) hij

noncomputable def stage {B : Branch → Prop} (hd : Dense B)
    {d : Nat → Nat → Nat} (hl : DistanceLaws d) (n : Nat) : Partial B d n :=
  match n with
  | 0 => ⟨fun _ _ => 0, fun i hi => by omega, fun i j hi _ _ => by omega⟩
  | n+1 => Classical.choose (extension_exists hd hl (stage hd hl n))

theorem stage_agrees {B : Branch → Prop} (hd : Dense B)
    {d : Nat → Nat → Nat} (hl : DistanceLaws d) (n i : Nat) (hi : i < n) :
    (stage hd hl (n+1)).vals i = (stage hd hl n).vals i := by
  rw [stage]
  exact Classical.choose_spec (extension_exists hd hl (stage hd hl n)) i hi

theorem stage_coherent {B : Branch → Prop} (hd : Dense B)
    {d : Nat → Nat → Nat} (hl : DistanceLaws d) (m n i : Nat)
    (hi : i < m) (hmn : m ≤ n) :
    (stage hd hl n).vals i = (stage hd hl m).vals i := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases he : m = n+1
    · subst m; rfl
    · exact (stage_agrees hd hl n i (by omega)).trans (ih (by omega))

theorem distance_embedding {B : Branch → Prop} (hd : Dense B)
    {d : Nat → Nat → Nat} (hl : DistanceLaws d) :
    ∃ F : Nat → Branch, (∀ i, B (F i)) ∧
      (∀ i j, i ≠ j → FirstDiff (F i) (F j) (d i j)) := by
  let F : Nat → Branch := fun i => (stage hd hl (i+1)).vals i
  refine ⟨F, fun i => (stage hd hl (i+1)).belongs i (by omega), ?_⟩
  intro i j hij
  let k := max (i+1) (j+1)
  have hi : F i = (stage hd hl k).vals i :=
    (stage_coherent hd hl (i+1) k i (by omega) (by omega)).symm
  have hj : F j = (stage hd hl k).vals j :=
    (stage_coherent hd hl (j+1) k j (by omega) (by omega)).symm
  rw [hi,hj]
  exact (stage hd hl k).separates i j (by omega) (by omega) hij


def Enumerates (e : Nat → Branch) (B : Branch → Prop) : Prop :=
  Injective e ∧ (∀ i, B (e i)) ∧ (∀ x, B x → ∃ i, e i = x)

def PreimageOn (B : Branch → Prop) (F : Branch → Branch) (A : Branch → Prop) :
    Branch → Prop := fun x => B x ∧ A (F x)

def KatetovBlass {C D : Type} (u : Nat → C) (v : Nat → D)
    (A B : Branch → Prop) : Prop :=
  ∃ F : Branch → Branch, (∀ x, B x → A (F x)) ∧
    (∀ x y, B x → B y → F x = F y → x = y) ∧
    (∀ S, Small u S → Small v (PreimageOn B F S))

theorem pullback_small {C D : Type} {u : Nat → C} {v : Nat → D}
    {B : Branch → Prop} {F : Branch → Branch} (pi : C → D)
    (hcol : ∀ x y, B x → B y → ∀ n, FirstDiff x y n →
      ∃ m, FirstDiff (F x) (F y) m ∧ v n = pi (u m))
    {S : Branch → Prop} (hs : Small u S) : Small v (PreimageOn B F S) := by
  obtain ⟨L,hm,hc⟩ := hs
  refine ⟨L.map (PreimageOn B F), ?_, ?_⟩
  · intro T hT
    obtain ⟨R,hR,rfl⟩ := List.mem_map.mp hT
    obtain ⟨c,hc⟩ := hm R hR
    refine ⟨pi c, fun x y hx hy n hn => ?_⟩
    obtain ⟨m,hm,he⟩ := hcol x y hx.1 hy.1 n hn
    exact he.trans (congrArg pi (hc _ _ hx.2 hy.2 m hm))
  · intro x hx
    obtain ⟨R,hR,hxR⟩ := hc (F x) hx.2
    exact ⟨PreimageOn B F R, List.mem_map.mpr ⟨R,hR,rfl⟩, hx.1,hxR⟩

-- The level map may identify an entire (even infinite) constant run.
-- This is the positive half of the run-word criterion on the actual
-- countable dense branch dictionary; no embedding into a larger dictionary.
theorem recolored_level_reduction {C D : Type} {u : Nat → C} {v : Nat → D}
    {A B : Branch → Prop} {e : Nat → Branch}
    (hd : Dense A) (he : Enumerates e B) (pi : C → D)
    (h : Nat → Nat) (hm : Nondecreasing h)
    (hc : ∀ n, v n = pi (u (h n))) :
    KatetovBlass u v A B := by
  classical
  obtain ⟨values,hval,hsep⟩ := distance_embedding hd (compressed_distance he.1 hm)
  let F : Branch → Branch := fun x => if hx : B x then
      values (Classical.choose (he.2.2 x hx)) else fun _ => 0
  have Fval : ∀ i, F (e i) = values i := by
    intro i
    have hb := he.2.1 i
    have hchoose : Classical.choose (he.2.2 (e i) hb) = i :=
      he.1 (Classical.choose_spec (he.2.2 (e i) hb))
    simp only [F, dite_eq_left hb, hchoose]
  have hcol : ∀ x y, B x → B y → ∀ n, FirstDiff x y n →
      ∃ m, FirstDiff (F x) (F y) m ∧ v n = pi (u m) := by
    intro x y hx hy n hn
    obtain ⟨i,rfl⟩ := he.2.2 x hx
    obtain ⟨j,rfl⟩ := he.2.2 y hy
    have hij : i ≠ j := by
      intro h'; subst j; exact hn.1 rfl
    have hd' := firstDiff_unique (dist_spec (fun hh => hn.1 (congrFun hh n))) hn
    refine ⟨h n, ?_, hc n⟩
    rw [Fval,Fval,← hd']
    exact hsep i j hij
  refine ⟨F, ?_, ?_, fun S hs => pullback_small pi hcol hs⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := he.2.2 x hx
    rw [Fval]
    exact hval i
  · intro x y hx hy hh
    apply Classical.byContradiction
    intro hne
    obtain ⟨n,hn⟩ := firstDiff_of_ne hne
    obtain ⟨m,hm,_⟩ := hcol x y hx hy n hn
    exact hm.1 (congrFun hh m)

noncomputable def runIndex {D : Type} (v : Nat → D) : Nat → Nat
  | 0 => 0
  | n+1 => by
    classical
    exact runIndex v n + if v n = v (n+1) then 0 else 1

theorem runIndex_le_succ {D : Type} (v : Nat → D) (n : Nat) :
    runIndex v n ≤ runIndex v (n+1) := by
  classical
  rw [runIndex]; omega

theorem runIndex_monotone {D : Type} (v : Nat → D) :
    Nondecreasing (runIndex v) := by
  intro a b hab
  induction b with
  | zero =>
    have h : a = 0 := by omega
    rw [h]; exact Nat.le_refl _
  | succ b ih =>
    by_cases he : a = b+1
    · subst a; exact Nat.le_refl _
    · exact Nat.le_trans (ih (by omega)) (runIndex_le_succ v b)

theorem run_constant {D : Type} (v : Nat → D) (a b : Nat)
    (h : runIndex v a = runIndex v b) : v a = v b := by
  classical
  have aux : ∀ b, ∀ a ≤ b, runIndex v a = runIndex v b → v a = v b := by
    intro b
    induction b with
    | zero =>
      intro a ha _
      have : a = 0 := by omega
      subst a; rfl
    | succ b ih =>
      intro a ha he
      by_cases hab : a = b+1
      · subst a; rfl
      · have hle : a ≤ b := by omega
        have hmono := runIndex_monotone v a b hle
        have hnext := runIndex_le_succ v b
        have hsame : runIndex v a = runIndex v b := by omega
        have hc : v b = v (b+1) := by
          apply Classical.byContradiction
          intro hn
          have hs : runIndex v (b+1) = runIndex v b + 1 := by rw [runIndex]; simp [hn]
          omega
        exact (ih a hle hsame).trans hc
  by_cases hle : a ≤ b
  · exact aux b a hle h
  · exact (aux a b (by omega) h.symm).symm

-- The labels on realized run indices are uniquely determined; padding
-- outside their range is irrelevant when there is a final infinite run.
noncomputable def runLabel {D : Type} (v : Nat → D) (i : Nat) : D := by
  classical
  exact if h : ∃ n, runIndex v n = i then v (Classical.choose h) else v 0

theorem runLabel_spec {D : Type} (v : Nat → D) (n : Nat) :
    runLabel v (runIndex v n) = v n := by
  classical
  have hex : ∃ k, runIndex v k = runIndex v n := ⟨n,rfl⟩
  unfold runLabel
  rw [dite_eq_left hex]
  exact run_constant v _ n (Classical.choose_spec hex)

theorem run_word_sufficiency {C D : Type} {u : Nat → C} {v : Nat → D}
    {A B : Branch → Prop} {e : Nat → Branch}
    (hd : Dense A) (he : Enumerates e B) (pi : C → D)
    (t : Nat → Nat) (ht : ∀ i j, i < j → t i < t j)
    (hc : ∀ i, (∃ n, runIndex v n = i) → pi (u (t i)) = runLabel v i) :
    KatetovBlass u v A B := by
  refine recolored_level_reduction hd he pi (fun n => t (runIndex v n)) ?_ ?_
  · intro a b hab
    have hh := runIndex_monotone v a b hab
    rcases Nat.lt_or_eq_of_le hh with hh | hh
    · exact Nat.le_of_lt (ht _ _ hh)
    · exact Nat.le_of_eq (congrArg t hh)
  · intro n
    rw [hc _ ⟨n,rfl⟩,runLabel_spec]

theorem periodic_positive {A B : Branch → Prop} {e : Nat → Branch}
    (hd : Dense A) (he : Enumerates e B) {k l : Nat} (hl : 0 < l) (hkl : l ≤ k) :
    KatetovBlass (fun n => n % k) (fun n => n % l) A B := by
  refine recolored_level_reduction hd he id (fun n => n*k + n%l) ?_ ?_
  · intro a b hab
    by_cases hh : a = b
    · simp [hh]
    · have ha : a%l < l := Nat.mod_lt _ hl
      have habk : (a+1)*k ≤ b*k := Nat.mul_le_mul_right k (by omega)
      rw [Nat.add_mul, Nat.one_mul] at habk
      change a*k + a%l ≤ b*k + b%l
      omega
  · intro n
    change n%l = (n*k + n%l)%k
    rw [Nat.add_mod, Nat.mul_mod_left, Nat.zero_add, Nat.mod_mod,
      Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mod_lt _ hl) hkl)]


def Increasing (t : Nat → Nat) : Prop := ∀ i j, i < j → t i < t j

theorem least_nat {P : Nat → Prop} (h : ∃ n, P n) :
    ∃ n, P n ∧ ∀ m, P m → n ≤ m := by
  classical
  obtain ⟨n,hn⟩ := h
  have aux : ∀ n, P n → ∃ k, P k ∧ ∀ m, P m → k ≤ m := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro hn
      by_cases he : ∃ m < n, P m
      · obtain ⟨m,hm,hp⟩ := he
        exact ih m hm hp
      · exact ⟨n, hn, fun m hm => Classical.byContradiction fun hlt => he ⟨m,by omega,hm⟩⟩
  exact aux n hn

noncomputable def next (P : Nat → Prop) (lo : Nat) : Nat := by
  classical
  exact if h : ∃ n, lo ≤ n ∧ P n then Classical.choose (least_nat h) else lo

theorem next_spec (P : Nat → Prop) (lo : Nat) (h : ∃ n, lo ≤ n ∧ P n) :
    (lo ≤ next P lo ∧ P (next P lo)) ∧
      ∀ m, lo ≤ m ∧ P m → next P lo ≤ m := by
  unfold next
  rw [dite_eq_left h]
  exact Classical.choose_spec (least_nat h)

noncomputable def greedy (P : Nat → Nat → Prop) : Nat → Nat
  | 0 => next (P 0) 0
  | n+1 => next (P (n+1)) (greedy P n + 1)

theorem greedy_le (P : Nat → Nat → Prop) {t : Nat → Nat} (ht : Increasing t)
    {i : Nat} (hp : ∀ j ≤ i, P j (t j)) :
    greedy P i ≤ t i ∧ P i (greedy P i) ∧
      (∀ j, j+1 = i → greedy P j < greedy P i) := by
  induction i with
  | zero =>
    have h := next_spec (P 0) 0 ⟨t 0, Nat.zero_le _, hp 0 (by omega)⟩
    exact ⟨h.2 (t 0) ⟨Nat.zero_le _, hp 0 (by omega)⟩, h.1.2, fun j hj => by omega⟩
  | succ i ih =>
    have hi := ih (fun j hj => hp j (by omega))
    have hbound : greedy P i + 1 ≤ t (i+1) := by
      have := ht i (i+1) (by omega)
      omega
    have h := next_spec (P (i+1)) (greedy P i+1)
      ⟨t (i+1), hbound, hp (i+1) (by omega)⟩
    change next (P (i+1)) (greedy P i+1) ≤ t (i+1) ∧
      P (i+1) (next (P (i+1)) (greedy P i+1)) ∧ _
    refine ⟨h.2 _ ⟨hbound,hp (i+1) (by omega)⟩, h.1.2, ?_⟩
    intro j hj
    have he : j = i := by omega
    subst j
    exact Nat.lt_of_succ_le h.1.1

-- Greedy compactness on the well-ordered set of natural levels.
theorem prefix_compactness (P : Nat → Nat → Prop)
    (h : ∀ n, ∃ t, Increasing t ∧ ∀ i < n, P i (t i)) :
    ∃ t, Increasing t ∧ ∀ i, P i (t i) := by
  have hgood : ∀ i, P i (greedy P i) ∧ greedy P i < greedy P (i+1) := by
    intro i
    obtain ⟨t,ht,hp⟩ := h (i+2)
    exact ⟨(greedy_le P ht (fun j hj => hp j (by omega))).2.1,
      (greedy_le P ht (fun j hj => hp j (by omega))).2.2 i rfl⟩
  have hmono : ∀ b a, a ≤ b → greedy P a ≤ greedy P b := by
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
      · exact Nat.le_trans (ih a (by omega)) (Nat.le_of_lt (hgood b).2)
  exact ⟨greedy P, fun i j hij => Nat.lt_of_lt_of_le (hgood i).2
    (hmono j (i+1) (by omega)), fun i => (hgood i).1⟩

theorem finite_prefix_choice {X : Type} (L : List X) (P : X → Nat → Prop)
    (hmono : ∀ x a b, a ≤ b → P x b → P x a)
    (h : ∀ n, ∃ x ∈ L, P x n) :
    ∃ x ∈ L, ∀ n, P x n := by
  classical
  apply Classical.byContradiction
  intro hn
  have hf : ∀ x ∈ L, ∃ n, ¬ P x n := by
    intro x hx
    apply Classical.byContradiction
    intro hh
    exact hn ⟨x,hx,fun n => Classical.byContradiction fun hneg => hh ⟨n,hneg⟩⟩
  have hb : ∀ L : List X, (∀ x ∈ L, ∃ n, ¬ P x n) →
      ∃ N, ∀ x ∈ L, ¬ P x N := by
    intro L
    induction L with
    | nil => exact fun _ => ⟨0,by simp⟩
    | cons x L ih =>
      intro hf
      obtain ⟨a,ha⟩ := hf x (by simp)
      obtain ⟨b,hb⟩ := ih (fun y hy => hf y (by simp [hy]))
      refine ⟨max a b, fun y hy hP => ?_⟩
      rcases List.mem_cons.mp hy with hxy | hy
      · subst y; exact ha (hmono _ _ _ (by omega) hP)
      · exact hb y hy (hmono _ _ _ (by omega) hP)
  obtain ⟨N,hN⟩ := hb L hf
  obtain ⟨x,hx,hh⟩ := h N
  exact hN x hx hh

def functionList (k : Nat) : (m : Nat) → List (Fin m → Fin k)
  | 0 => [Fin.elim0]
  | m+1 => (List.finRange k).flatMap fun c =>
      (functionList k m).map fun f => Fin.cases c f

theorem mem_functionList (k m : Nat) (f : Fin m → Fin k) :
    f ∈ functionList k m := by
  induction m with
  | zero =>
    have he : f = Fin.elim0 := funext fun i => Fin.elim0 i
    simp [functionList,he]
  | succ m ih =>
    rw [functionList,List.mem_flatMap]
    refine ⟨f 0, by simp, ?_⟩
    rw [List.mem_map]
    refine ⟨fun i => f i.succ, ih _, ?_⟩
    apply funext
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · rfl

-- From all finite run prefixes, extract one fixed finite recoloring and
-- a single increasing sequence of actual levels.  The canonization
-- lemma is the mathematical input needed to obtain these prefixes.
theorem finite_to_global_run_word {k l : Nat} (u : Nat → Fin k) (v : Nat → Fin l)
    (h : ∀ n, ∃ pi : Fin k → Fin l, ∃ t, Increasing t ∧
      ∀ i < n, (∃ j, runIndex v j = i) →
        pi (u (t i)) = runLabel v i) :
    ∃ pi : Fin k → Fin l, ∃ t, Increasing t ∧
      ∀ i, (∃ j, runIndex v j = i) → pi (u (t i)) = runLabel v i := by
  let P := fun (pi : Fin k → Fin l) n => ∃ t, Increasing t ∧
    ∀ i < n, (∃ j, runIndex v j = i) → pi (u (t i)) = runLabel v i
  have hm : ∀ pi a b, a ≤ b → P pi b → P pi a := by
    intro pi a b hab hp
    obtain ⟨t,ht,hh⟩ := hp
    exact ⟨t,ht,fun i hi => hh i (by omega)⟩
  obtain ⟨pi,_,hpi⟩ := finite_prefix_choice (functionList l k) P hm
    (fun n => by obtain ⟨pi,hp⟩ := h n; exact ⟨pi,mem_functionList l k pi,hp⟩)
  obtain ⟨t,ht,hc⟩ := prefix_compactness
    (fun i d => (∃ j, runIndex v j = i) → pi (u d) = runLabel v i) hpi
  exact ⟨pi,t,ht,hc⟩

theorem finite_prefix_reduction {k l : Nat} (u : Nat → Fin k) (v : Nat → Fin l)
    {A B : Branch → Prop} {e : Nat → Branch} (hd : Dense A) (he : Enumerates e B)
    (h : ∀ n, ∃ pi : Fin k → Fin l, ∃ t, Increasing t ∧
      ∀ i < n, (∃ j, runIndex v j = i) → pi (u (t i)) = runLabel v i) :
    KatetovBlass u v A B := by
  obtain ⟨pi,t,ht,hc⟩ := finite_to_global_run_word u v h
  exact run_word_sufficiency hd he pi t ht hc

#print axioms inclusion_iff
#print axioms proper_ideal
#print axioms distance_embedding
#print axioms recolored_level_reduction
#print axioms run_word_sufficiency
#print axioms periodic_positive
#print axioms finite_to_global_run_word
#print axioms finite_prefix_reduction
end Chromatic
