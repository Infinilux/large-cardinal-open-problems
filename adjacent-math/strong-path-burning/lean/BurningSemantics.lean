import GridGeometry

namespace StrongPathBurning

variable {n d : Nat}

def Spread (s : Point n d → Prop) (q : Point n d) : Prop := ∃ p, s p ∧ Close 1 p q

/-- One burning round: propagate to adjacent vertices while keeping old
    burns, and optionally ignite an additional centre. -/
def Round (a : Option (Point n d)) (s : Point n d → Prop) (q : Point n d) : Prop :=
  Spread s q ∨ a = some q

theorem spread_adj (s : Point n d → Prop) (q : Point n d) :
    Spread s q ↔ s q ∨ ∃ p, s p ∧ Adj p q := by
  constructor
  · rintro ⟨p,hp,he⟩
    rcases close_one_iff.mp he with h|h
    · exact Or.inl (h ▸ hp)
    · exact Or.inr ⟨p,hp,h⟩
  · rintro (h|⟨p,hp,he⟩)
    · exact ⟨q,h,close_refl _ _⟩
    · exact ⟨p,hp,he.2⟩

def Run : List (Option (Point n d)) → (Point n d → Prop) → Point n d → Prop
  | [], s => s
  | a::w, s => Run w (Round a s)

/-- Each executed round ignites a not-yet-burned vertex; a missing
    ignition is permitted only after all vertices have already burned,
    allowing a completed process to be padded to a prescribed length. -/
def LegalRound (a : Option (Point n d)) (s : Point n d → Prop) : Prop :=
  match a with
  | none => ∀ q, s q
  | some q => ¬ s q

def Legal : List (Option (Point n d)) → (Point n d → Prop) → Prop
  | [], _ => True
  | a::w, s => LegalRound a s ∧ Legal w (Round a s)

def BurnsIn (t : Nat) (n d : Nat) : Prop :=
  ∃ w : List (Option (Point n d)), w.length = t ∧ Legal w (fun _ => False) ∧
      ∀ q, Run w (fun _ => False) q

/-- Prescribed ignition balls with chronological radii t-1,...,0. -/
def Covered : List (Option (Point n d)) → Point n d → Prop
  | [], _ => False
  | a::w, q => (∃ p, a = some p ∧ Close w.length p q) ∨ Covered w q

theorem Run_formula (w : List (Option (Point n d))) (s : Point n d → Prop)
    (q : Point n d) :
    Run w s q ↔ (∃ p, s p ∧ Close w.length p q) ∨ Covered w q := by
  induction w generalizing s with
  | nil =>
    constructor
    · intro h; exact Or.inl ⟨q,h,close_refl _ _⟩
    · rintro (⟨p,hp,he⟩ | h)
      · exact (close_zero_iff.mp he) ▸ hp
      · exact h.elim
  | cons a w ih =>
    change Run w (Round a s) q ↔ _
    rw [ih]
    constructor
    · rintro (⟨p, (⟨x,hx,hxp⟩ | he), hpq⟩ | h)
      · refine Or.inl ⟨x,hx,?_⟩
        exact close_succ_split.mpr ⟨p,hxp,hpq⟩
      · exact Or.inr (Or.inl ⟨p,he,hpq⟩)
      · exact Or.inr (Or.inr h)
    · rintro (⟨x,hx,hxq⟩ | (⟨p,he,hpq⟩ | h))
      · obtain ⟨p,hxp,hpq⟩ := close_succ_split.mp hxq
        exact Or.inl ⟨p,Or.inl ⟨x,hx,hxp⟩,hpq⟩
      · exact Or.inl ⟨p,Or.inr he,hpq⟩
      · exact Or.inr h

theorem run_empty_iff (w : List (Option (Point n d))) (q : Point n d) :
    Run w (fun _ => False) q ↔ Covered w q := by
  rw [Run_formula]
  exact ⟨fun h => h.elim (fun ⟨_,h,_⟩ => h.elim) id,Or.inr⟩

theorem run_mono (w : List (Option (Point n d))) {s t : Point n d → Prop}
    (h : ∀ q, s q → t q) : ∀ q, Run w s q → Run w t q := by
  intro q hq
  rw [Run_formula] at hq ⊢
  rcases hq with ⟨p,hp,hc⟩ | hc
  · exact Or.inl ⟨p,h p hp,hc⟩
  · exact Or.inr hc

private theorem replace_one (a : Option (Point n d)) (s : Point n d → Prop) :
    ∃ b, LegalRound b s ∧ ∀ q, Round a s q → Round b s q := by
  classical
  by_cases hFresh : ∃ x, ¬ s x
  · obtain ⟨x,hx⟩ := hFresh
    cases a with
    | none =>
      refine ⟨some x,hx,?_⟩
      rintro q (h|h)
      · exact Or.inl h
      · cases h
    | some y =>
      by_cases hy : s y
      · refine ⟨some x,hx,?_⟩
        rintro q (h|h)
        · exact Or.inl h
        · cases h
          exact Or.inl ⟨_,hy,close_refl _ _⟩
      · exact ⟨some y,hy,fun _ h => h⟩
  · have hAll : ∀ q, s q := fun q => Classical.byContradiction (fun h => hFresh ⟨q,h⟩)
    exact ⟨none,hAll,fun q _ => Or.inl ⟨q,hAll q,close_refl _ _⟩⟩

/-- A prescribed schedule can be repaired to obey the ignition rule.
    Igniting a vertex that burned earlier loses nothing: it already
    propagates, and the replacement adds (rather than removes) burns. -/
theorem repair_schedule (w : List (Option (Point n d))) (s : Point n d → Prop) :
    ∃ v, v.length = w.length ∧ Legal v s ∧ ∀ q, Run w s q → Run v s q := by
  induction w generalizing s with
  | nil => exact ⟨[],rfl,True.intro,fun _ h => h⟩
  | cons a w ih =>
    obtain ⟨b,hb,hInclude⟩ := replace_one a s
    obtain ⟨v,hL,hV,hRed⟩ := ih (Round b s)
    refine ⟨b::v,by simp [hL],⟨hb,hV⟩,?_⟩
    intro q hq
    exact hRed q (run_mono w hInclude q hq)

theorem burns_of_cover (w : List (Option (Point n d)))
    (h : ∀ q, Covered w q) : BurnsIn w.length n d := by
  obtain ⟨v,hL,hv,hRepair⟩ := repair_schedule w (fun _ => False)
  exact ⟨v,hL,hv,fun q => hRepair q ((run_empty_iff w q).mpr (h q))⟩

noncomputable def coverList : List (Option (Point n d)) → List (Point n d)
  | [] => []
  | a::w => (match a with
    | none => []
    | some p => CubeList w.length p) ++ coverList w

theorem mem_cover_list (w : List (Option (Point n d))) (q : Point n d) :
    q ∈ coverList w ↔ Covered w q := by
  induction w with
  | nil => simp [coverList,Covered]
  | cons a w ih =>
    cases a with
    | none => simp [coverList,Covered,ih]
    | some p => simp [coverList,Covered,cube_mem,ih]

def oddPowerSum (d : Nat) : Nat → Nat
  | 0 => 0
  | t+1 => oddPowerSum d t + (2*t+1)^d

theorem cover_list_length (w : List (Option (Point n d))) :
    (coverList w).length ≤ oddPowerSum d w.length := by
  induction w with
  | nil => exact Nat.le_refl _
  | cons a w ih =>
    cases a with
    | none =>
      change (coverList w).length ≤ oddPowerSum d w.length + (2*w.length+1)^d
      omega
    | some p =>
      have h := cube_length w.length p
      change (CubeList w.length p ++ coverList w).length ≤
        oddPowerSum d w.length + (2*w.length+1)^d
      rw [List.length_append]
      omega

/-- Exact sum-of-ball-volumes lower bound for a legal completed process. -/
theorem burn_volume_lower {n d t : Nat} (h : BurnsIn t n d) :
    n^d ≤ oddPowerSum d t := by
  obtain ⟨w,hL,_,hw⟩ := h
  have hSub : enumerate n d ⊆ coverList w := fun q _ =>
    (mem_cover_list w q).mpr ((run_empty_iff w q).mp (hw q))
  have hLen := (enumerate_nodup n d).length_le_of_subset hSub
  rw [enumerate_length] at hLen
  have hVol := cover_list_length w
  rw [hL] at hVol
  exact Nat.le_trans hLen hVol

theorem odd_power_sum_bound (d t : Nat) : oddPowerSum d t ≤ t*(2*t)^d := by
  have upper (a : Nat) (ha : a ≤ t) : oddPowerSum d a ≤ a*(2*t)^d := by
    induction a with
    | zero => simp [oddPowerSum]
    | succ a ih =>
      have h1 := ih (by omega)
      have h2 := Nat.pow_le_pow_left (show 2*a+1 ≤ 2*t by omega) d
      rw [oddPowerSum,Nat.succ_mul a ((2*t)^d)]
      omega
  exact upper t (Nat.le_refl _)

/-- Equivalent to (1/2) n^(d/(d+1)) ≤ t in nonnegative real notation. -/
theorem uniform_power_lower {n d t : Nat} (h : BurnsIn t n d) :
    n^d ≤ (2*t)^(d+1) := by
  have h1 := Nat.le_trans (burn_volume_lower h) (odd_power_sum_bound d t)
  have h2 := Nat.mul_le_mul_right ((2*t)^d) (show t ≤ 2*t by omega)
  rw [Nat.pow_succ,Nat.mul_comm]
  exact Nat.le_trans h1 h2

#print axioms burns_of_cover
#print axioms burn_volume_lower
#print axioms uniform_power_lower

end StrongPathBurning
