import Std

namespace DoublingRule

open List

/-- Lists describe unordered multisets; a move can select any two distinct
    entries. Transfers from the larger count to the smaller count are
    compulsory for a nonempty-producing move. -/
def Move (s t : List Nat) : Prop :=
  ∃ a b r, 0 < a ∧ a < b ∧ s.Perm (a :: b :: r) ∧
    t.Perm (2*a :: (b-a) :: r)

def Valid (k n : Nat) (s : List Nat) : Prop :=
  s.length = k ∧ s.sum = k*n ∧ ∀ a ∈ s, 0 < a

def Terminal (k n : Nat) (s : List Nat) : Prop :=
  s = List.replicate k n

instance (k n : Nat) (s : List Nat) : Decidable (Terminal k n s) :=
  inferInstanceAs (Decidable (s = List.replicate k n))

def Direct (k n : Nat) (s : List Nat) : Prop :=
  Move s (List.replicate k n)

def DrawRegion (k n : Nat) (s : List Nat) : Prop :=
  Valid k n s ∧ ¬ Terminal k n s ∧ ¬ Direct k n s

private theorem sum_perm {s t : List Nat} (h : s.Perm t) : s.sum = t.sum := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [List.sum_cons, ih]
  | swap a b r => simp only [List.sum_cons]; omega
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private theorem sum_le {s : List Nat} {n : Nat} (h : ∀ a ∈ s, a ≤ n) :
    s.sum ≤ s.length*n := by
  induction s with
  | nil => simp
  | cons a r ih =>
      have ha := h a (by simp)
      have hr := ih (fun x hx => h x (by simp [hx]))
      simp only [List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
      omega

private theorem sum_ge {s : List Nat} {n : Nat} (h : ∀ a ∈ s, n ≤ a) :
    s.length*n ≤ s.sum := by
  induction s with
  | nil => simp
  | cons a r ih =>
      have ha := h a (by simp)
      have hr := ih (fun x hx => h x (by simp [hx]))
      simp only [List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
      omega

private theorem above_below {k n : Nat} {s : List Nat}
    (h : Valid k n s) (ht : ¬ Terminal k n s) :
    (∃ a ∈ s, a < n) ∧ ∃ b ∈ s, n < b := by
  classical
  have hd : ∃ x ∈ s, x ≠ n := by
    apply Classical.byContradiction; intro hn
    apply ht
    exact List.eq_replicate_iff.mpr ⟨h.1, fun x hx => by
      apply Classical.byContradiction; intro hne
      exact hn ⟨x,hx,hne⟩⟩
  obtain ⟨x, hx, hxn⟩ := hd
  have hp := List.perm_cons_erase hx
  have hl := hp.length_eq
  rw [h.1, List.length_cons] at hl
  have hs := sum_perm hp
  rw [h.2.1, List.sum_cons, hl, Nat.add_mul, Nat.one_mul] at hs
  constructor
  · apply Classical.byContradiction; intro hn
    have hn' (a : Nat) (ha : a ∈ s) : n ≤ a := by
      apply Classical.byContradiction; intro hl
      exact hn ⟨a,ha,by omega⟩
    have hh := hn' x hx
    have hr := sum_ge (s := s.erase x) (n := n)
      (fun a ha => hn' a (List.mem_of_mem_erase ha))
    omega
  · apply Classical.byContradiction; intro hn
    have hn' (a : Nat) (ha : a ∈ s) : a ≤ n := by
      apply Classical.byContradiction; intro hl
      exact hn ⟨a,ha,by omega⟩
    have hh := hn' x hx
    have hr := sum_le (s := s.erase x) (n := n)
      (fun a ha => hn' a (List.mem_of_mem_erase ha))
    omega

private theorem choose_move {s : List Nat} {a b : Nat}
    (ha : a ∈ s) (hb : b ∈ s) (ha0 : 0 < a) (hab : a < b) :
    ∃ r, s.Perm (a :: b :: r) ∧ Move s (2*a :: (b-a) :: r) := by
  have hb' : b ∈ s.erase a := (List.mem_erase_of_ne (by omega)).mpr hb
  let r := (s.erase a).erase b
  have hp : s.Perm (a :: b :: r) :=
    (List.perm_cons_erase ha).trans (.cons a (List.perm_cons_erase hb'))
  exact ⟨r, hp, a, b, r, ha0, hab, hp, .rfl⟩

theorem move_valid {k n : Nat} {s t : List Nat} (hs : Valid k n s)
    (hm : Move s t) : Valid k n t := by
  obtain ⟨a,b,r,ha,hab,hp,hq⟩ := hm
  have hl := hp.length_eq
  have hl' := hq.length_eq
  have hsum := sum_perm hp
  have hsum' := sum_perm hq
  simp only [List.length_cons, List.sum_cons] at hl hl' hsum hsum'
  have hlen := hs.1
  refine ⟨by omega, by have := hs.2.1; omega, ?_⟩
  intro x hx
  have hx' := hq.mem_iff.mp hx
  simp only [List.mem_cons] at hx'
  rcases hx' with rfl | rfl | hr
  · omega
  · omega
  · exact hs.2.2 x (hp.mem_iff.mpr (by simp [hr]))

theorem terminal_no_move {k n : Nat} {s t : List Nat}
    (ht : Terminal k n s) : ¬ Move s t := by
  rintro ⟨a,b,r,_,hab,hp,_⟩
  have ha : a ∈ s := hp.mem_iff.mpr (by simp)
  have hb : b ∈ s := hp.mem_iff.mpr (by simp)
  unfold Terminal at ht
  subst s
  have h1 : a = n := (List.mem_replicate.mp ha).2
  have h2 : b = n := (List.mem_replicate.mp hb).2
  omega

/-- The paper's exact single winning state (up to permutation).
    The two moved positions have to be n/2 and 3n/2. -/
theorem direct_iff {k n : Nat} {s : List Nat} (hk : 2 ≤ k) (hn : 0 < n) :
    Direct k n s ↔ 2 * (n / 2) = n ∧
      s.Perm (n/2 :: 3*(n/2) :: List.replicate (k-2) n) := by
  constructor
  · rintro ⟨a,b,r,ha,hab,hp,hout⟩
    have h := List.perm_replicate.mp hout.symm
    have ha' : 2*a = n := (List.mem_replicate.mp (by rw [← h]; simp)).2
    have hb' : b-a = n := (List.mem_replicate.mp (by rw [← h]; simp)).2
    have hr : r = List.replicate (k-2) n := by
      refine List.eq_replicate_iff.mpr ⟨?_, ?_⟩
      · have hlen := hout.length_eq
        simp only [List.length_replicate, List.length_cons] at hlen
        omega
      · intro x hx
        exact (List.mem_replicate.mp (by rw [← h]; simp [hx])).2
    refine ⟨by omega, ?_⟩
    have ea : a = n/2 := by omega
    have eb : b = 3*(n/2) := by omega
    simpa only [ea, eb, hr] using hp
  · rintro ⟨he, hp⟩
    refine ⟨n/2, 3*(n/2), List.replicate (k-2) n, by omega, by omega, hp, ?_⟩
    have hb : 3*(n/2) - n/2 = n := by omega
    rw [he, hb]
    apply List.Perm.symm
    apply (List.perm_replicate (n := k)).mpr
    exact List.eq_replicate_iff.mpr ⟨by simp; omega, by simp +contextual⟩

private theorem direct_count {k n : Nat} {s : List Nat} (h : Direct k n s) :
    k-2 ≤ s.count n := by
  obtain ⟨a,b,r,_,_,hp,ho⟩ := h
  have hr : r = List.replicate (k-2) n := by
    refine List.eq_replicate_iff.mpr ⟨?_, ?_⟩
    · have hl := ho.length_eq
      simp only [List.length_cons, List.length_replicate] at hl
      omega
    · intro x hx
      exact (List.mem_replicate.mp (ho.mem_iff.mpr (by simp [hx]))).2
  rw [hp.count]
  have h₁ := List.count_le_count_cons (a := n) (b := a) (l := b :: r)
  have h₂ := List.count_le_count_cons (a := n) (b := b) (l := r)
  simpa [hr] using Nat.le_trans h₂ h₁

theorem draw_closed {k n : Nat} {s : List Nat} (hk : 5 ≤ k) (hn : 0 < n)
    (h : DrawRegion k n s) : ∃ t, Move s t ∧ DrawRegion k n t := by
  classical
  obtain ⟨⟨a,ha,han⟩, b,hb,hnb⟩ := above_below h.1 h.2.1
  by_cases hmem : n ∈ s
  · obtain ⟨r, _, hm⟩ := choose_move hmem hb hn hnb
    let t := 2*n :: (b-n) :: r
    have htmem : 2*n ∈ t := by simp [t]
    refine ⟨t, hm, move_valid h.1 hm, ?_, ?_⟩
    · intro ht
      have he := (List.mem_replicate.mp (show 2*n ∈ List.replicate k n by
        rw [← ht]; exact htmem)).2
      omega
    · intro hd
      obtain ⟨he, hp⟩ := (direct_iff (by omega) hn).mp hd
      have ht := hp.mem_iff.mp htmem
      simp only [List.mem_cons] at ht
      rcases ht with e | e | e
      · omega
      · omega
      · have hh := (List.mem_replicate.mp e).2
        omega
  · obtain ⟨r, hp, hm⟩ := choose_move ha hb (h.1.2.2 a ha) (by omega)
    let t := 2*a :: (b-a) :: r
    have hr : r.count n = 0 := by
      apply List.count_eq_zero.mpr
      intro hm
      exact hmem (hp.mem_iff.mpr (by simp [hm]))
    have htcount : t.count n ≤ 2 := by
      simp only [t, List.count_cons, hr]
      split <;> split <;> omega
    refine ⟨t,hm,move_valid h.1 hm, ?_, ?_⟩
    · intro ht
      have hc : t.count n = k := by simp [show t = List.replicate k n from ht]
      omega
    · intro hd
      have hc := direct_count hd
      omega

/-- A bounded game-tree definition of forcing a win. `ours` means that the
    player trying to force a win is to move. A position reached after one
    player's terminal move is won by that player, i.e. by the player not to
    move. Only legal moves appear below. -/
def ForcesWithin (k n : Nat) : Nat → Bool → List Nat → Prop
  | 0, ours, s => Terminal k n s ∧ ours = false
  | fuel+1, ours, s => if Terminal k n s then ours = false
    else if ours then ∃ t, Move s t ∧ ForcesWithin k n fuel false t
    else ∀ t, Move s t → ForcesWithin k n fuel true t

theorem direct_forces_one {k n : Nat} {s : List Nat} (hd : Direct k n s) :
    ForcesWithin k n 1 true s := by
  classical
  have ht : ¬ Terminal k n s := fun h => terminal_no_move h hd
  simp only [ForcesWithin, ite_eq_right ht, ite_true]
  exact ⟨List.replicate k n, hd, rfl, True.intro⟩

theorem draw_not_forced_within {k n : Nat} (hk : 5 ≤ k) (hn : 0 < n)
    (fuel : Nat) (ours : Bool) {s : List Nat} (h : DrawRegion k n s) :
    ¬ ForcesWithin k n fuel ours s := by
  classical
  induction fuel generalizing ours s with
  | zero => exact fun hw => h.2.1 hw.1
  | succ fuel ih =>
    cases ours with
    | false =>
      simp only [ForcesWithin, ite_eq_right h.2.1, Bool.false_eq_true, ite_false]
      intro hw
      obtain ⟨t,hm,ht⟩ := draw_closed hk hn h
      exact ih true ht (hw t hm)
    | true =>
      simp only [ForcesWithin, ite_eq_right h.2.1, ite_true]
      rintro ⟨t,hm,ht⟩
      have hnt : ¬ Terminal k n t := by
        intro e
        exact h.2.2 (show Move s (List.replicate k n) by
          rw [← e]; exact hm)
      by_cases hd : Direct k n t
      · cases fuel with
        | zero => exact hnt ht.1
        | succ g =>
          simp only [ForcesWithin, ite_eq_right hnt, Bool.false_eq_true, ite_false] at ht
          have hw := ht _ hd
          cases g with
          | zero => exact Bool.noConfusion hw.2
          | succ g =>
            simp [ForcesWithin, Terminal] at hw
      · exact ih false ⟨move_valid h.1 hm, hnt, hd⟩ ht

/-- Positional strategy certificate for avoiding loss: after each of our
    turns, either we win immediately, or any opponent response returns
    to the invariant. This formulation does not assume a finite horizon. -/
def SafetyCertificate (k n : Nat) (P : List Nat → Prop) : Prop :=
  ∀ s, P s → ∃ t, Move s t ∧
    (Terminal k n t ∨ (¬ Terminal k n t ∧
      ∀ u, Move t u → ¬ Terminal k n u ∧ P u))

def SafeAtOurTurn (k n : Nat) (s : List Nat) : Prop :=
  Valid k n s ∧ ¬ Terminal k n s

theorem strategy_certificate {k n : Nat} (hk : 5 ≤ k) (hn : 0 < n) :
    SafetyCertificate k n (SafeAtOurTurn k n) := by
  classical
  intro s hs
  by_cases hd : Direct k n s
  · exact ⟨_, hd, Or.inl rfl⟩
  · obtain ⟨t,hm,ht⟩ := draw_closed hk hn ⟨hs.1,hs.2,hd⟩
    refine ⟨t,hm,Or.inr ⟨ht.2.1,?_⟩⟩
    intro u hu
    have hnterm : ¬ Terminal k n u := by
      intro htu
      exact ht.2.2 (show Move t (List.replicate k n) by rw [← htu]; exact hu)
    exact ⟨hnterm, move_valid ht.1 hu, hnterm⟩

theorem draw_safe_if_opponent_first {k n : Nat} {s : List Nat} (h : DrawRegion k n s) :
    ∀ t, Move s t → ¬ Terminal k n t ∧ SafeAtOurTurn k n t := by
  intro t hm
  have ht : ¬ Terminal k n t := by
    intro e
    exact h.2.2 (show Move s (List.replicate k n) by rw [← e]; exact hm)
  exact ⟨ht, move_valid h.1 hm, ht⟩

/-- Both players can play indefinitely without winning or losing when they
    choose draw-preserving moves. This companion theorem gives an actual
    infinite legal play, not just arbitrarily long finite plays. -/
noncomputable def stayInDraw {k n : Nat} (hk : 5 ≤ k) (hn : 0 < n) :
    {s : List Nat // DrawRegion k n s} → {s : List Nat // DrawRegion k n s} :=
  fun s => let h := draw_closed hk hn s.property
    ⟨Classical.choose h, (Classical.choose_spec h).2⟩

noncomputable def foreverDraw {k n : Nat} (hk : 5 ≤ k) (hn : 0 < n)
    (s : {s : List Nat // DrawRegion k n s}) : Nat → {s : List Nat // DrawRegion k n s}
  | 0 => s
  | m+1 => stayInDraw hk hn (foreverDraw hk hn s m)

theorem draw_infinite_play {k n : Nat} {s : List Nat} (hk : 5 ≤ k)
    (hn : 0 < n) (h : DrawRegion k n s) :
    ∃ f : Nat → List Nat, f 0 = s ∧
      ∀ m, Move (f m) (f (m+1)) ∧ DrawRegion k n (f m) := by
  refine ⟨fun m => (foreverDraw hk hn ⟨s,h⟩ m).val, rfl, ?_⟩
  intro m
  exact ⟨(Classical.choose_spec
    (draw_closed hk hn (foreverDraw hk hn ⟨s,h⟩ m).property)).1,
    (foreverDraw hk hn ⟨s,h⟩ m).property⟩

theorem classification {k n : Nat} {s : List Nat} (hk : 5 ≤ k)
    (hn : 0 < n) (h : Valid k n s) :
    (Terminal k n s ∧ ∀ t, ¬ Move s t) ∨
    (Direct k n s ∧ ForcesWithin k n 1 true s) ∨
    (DrawRegion k n s ∧ (∀ fuel ours, ¬ ForcesWithin k n fuel ours s) ∧
      (∃ f : Nat → List Nat, f 0 = s ∧
        ∀ m, Move (f m) (f (m+1)) ∧ DrawRegion k n (f m))) := by
  classical
  by_cases ht : Terminal k n s
  · exact Or.inl ⟨ht, fun _ => terminal_no_move ht⟩
  · by_cases hd : Direct k n s
    · exact Or.inr (Or.inl ⟨hd,direct_forces_one hd⟩)
    · have hh : DrawRegion k n s := ⟨h,ht,hd⟩
      exact Or.inr (Or.inr ⟨hh, fun fuel ours => draw_not_forced_within hk hn fuel ours hh,
        draw_infinite_play hk hn hh⟩)

#print axioms direct_iff
#print axioms classification
#print axioms strategy_certificate
#print axioms draw_safe_if_opponent_first

end DoublingRule
