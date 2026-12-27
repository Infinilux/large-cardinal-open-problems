import AtLeastFive

namespace DoublingRule

def Positive (s : List Nat) : Prop := ∀ x ∈ s, 0 < x
def NearFair (s : List Nat) : Prop := ∀ x ∈ s, x = 1 ∨ x = 2

def Extras (s : List Nat) : Nat := (s.map (· - 2)).sum
def Big (s : List Nat) : Nat := s.countP fun x => decide (2 ≤ x)

inductive ReachIn : Nat → List Nat → List Nat → Prop where
  | refl (s) : ReachIn 0 s s
  | step {m s t u} : Move s t → ReachIn m t u → ReachIn (m+1) s u

private theorem sum_perm' {s t : List Nat} (h : s.Perm t) : s.sum = t.sum := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [List.sum_cons, ih]
  | swap a b r => simp only [List.sum_cons]; omega
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem extras_perm {s t : List Nat} (h : s.Perm t) : Extras s = Extras t :=
  sum_perm' (h.map _)

theorem big_perm {s t : List Nat} (h : s.Perm t) : Big s = Big t :=
  h.countP_eq _

theorem move_invariants {s t : List Nat} (h : Move s t) (hp : Positive s) :
    Positive t ∧ t.length = s.length ∧ t.sum = s.sum := by
  obtain ⟨a,b,r,ha,hab,hσ,hτ⟩ := h
  have L₁ := hσ.length_eq
  have L₂ := hτ.length_eq
  have S₁ := sum_perm' hσ
  have S₂ := sum_perm' hτ
  simp only [List.length_cons,List.sum_cons] at L₁ L₂ S₁ S₂
  refine ⟨?_, by omega, by omega⟩
  intro x hx
  have hx' := hτ.mem_iff.mp hx
  simp only [List.mem_cons] at hx'
  rcases hx' with rfl | rfl | hr
  · omega
  · omega
  · exact hp x (hσ.mem_iff.mpr (by simp [hr]))

private theorem move_big {s t : List Nat} (h : Move s t) :
    Big t ≤ Big s + 1 := by
  obtain ⟨a,b,r,ha,hab,hσ,hτ⟩ := h
  rw [big_perm hσ, big_perm hτ]
  have hb : 2 ≤ b := by omega
  unfold Big
  simp only [List.countP_cons, decide_eq_true_eq, hb, ite_true]
  split <;> split <;> split <;> omega

private theorem reach_big {m : Nat} {s t : List Nat} (h : ReachIn m s t) :
    Big t ≤ Big s + m := by
  induction h with
  | refl => simp
  | step hm _ ih => have hh := move_big hm; omega

private theorem accounting {s : List Nat} (hp : Positive s) :
    s.sum = s.length + Big s + Extras s := by
  induction s with
  | nil => rfl
  | cons a r ih =>
    have ha : 0 < a := hp a (by simp)
    have hr : Positive r := fun x hx => hp x (by simp [hx])
    have hh := ih hr
    unfold Big Extras at *
    simp only [List.length_cons,List.sum_cons,List.map_cons,List.countP_cons,
      decide_eq_true_eq]
    split <;> omega

private theorem exists_one {s : List Nat} (hp : Positive s)
    (hs : s.sum < 2*s.length) : 1 ∈ s := by
  apply Classical.byContradiction
  intro h
  have he : 2 * s.length ≤ s.sum := by
    clear hs
    induction s with
    | nil => simp
    | cons x r ih =>
      have hx := hp x (by simp)
      have hne : x ≠ 1 := fun e => h (by simp [e])
      have hr : Positive r := fun y hy => hp y (by simp [hy])
      have hn : 1 ∉ r := fun hy => h (by simp [hy])
      have hrr := ih hr hn
      simp only [List.length_cons, List.sum_cons]
      omega
  omega

private theorem zero_extras_iff {s : List Nat} (hp : Positive s) :
    Extras s = 0 ↔ NearFair s := by
  unfold Extras
  rw [List.sum_eq_zero_iff_forall_eq_nat]
  constructor
  · intro h x hx
    have hz := h (x-2) (List.mem_map.mpr ⟨x,hx,rfl⟩)
    have hpos := hp x hx
    omega
  · intro hn z hz
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
    rcases hn x hx with h | h <;> omega

private theorem decrease {s : List Nat} (hp : Positive s)
    (hs : s.sum < 2*s.length) (hx : 0 < Extras s) :
    ∃ t, Move s t ∧ Extras s = Extras t + 1 := by
  classical
  have h1 := exists_one hp hs
  have hlarge : ∃ a ∈ s, 2 < a := by
    apply Classical.byContradiction
    intro he
    have hv : NearFair s := by
      intro x hmem
      have hh := hp x hmem
      have hn : ¬ 2 < x := fun hh => he ⟨x,hmem,hh⟩
      omega
    have hn := (zero_extras_iff hp).mpr hv
    omega
  obtain ⟨a,ha,haa⟩ := hlarge
  have ha' : a ∈ s.erase 1 := (List.mem_erase_of_ne (by omega)).mpr ha
  let r := (s.erase 1).erase a
  have hσ : s.Perm (1 :: a :: r) :=
    (List.perm_cons_erase h1).trans (.cons _ (List.perm_cons_erase ha'))
  refine ⟨2 :: (a-1) :: r, ⟨1,a,r,by decide,by omega,hσ,.rfl⟩, ?_⟩
  rw [extras_perm hσ]
  unfold Extras
  simp only [List.map_cons, List.sum_cons]
  omega

theorem reaches_fair_in_extras {s : List Nat} (hp : Positive s)
    (hs : s.sum < 2*s.length) :
    ∃ t, ReachIn (Extras s) s t ∧ NearFair t := by
  generalize hm : Extras s = m
  induction m generalizing s with
  | zero =>
    exact ⟨s, .refl s, (zero_extras_iff hp).mp hm⟩
  | succ m ih =>
    obtain ⟨t, hmov, hex⟩ := decrease hp hs (by omega)
    obtain ⟨ht, hl, hsum⟩ := move_invariants hmov hp
    obtain ⟨u, hreach, hfair⟩ := ih ht (by rw [hl,hsum]; exact hs) (by omega)
    exact ⟨u, .step hmov hreach, hfair⟩

private theorem reach_invariants {m : Nat} {s t : List Nat} (h : ReachIn m s t)
    (hp : Positive s) : Positive t ∧ t.length = s.length ∧ t.sum = s.sum := by
  induction h with
  | refl => exact ⟨hp,rfl,rfl⟩
  | step h _ ih =>
    obtain ⟨hp',hl,hs⟩ := move_invariants h hp
    obtain ⟨hp'',hl',hs'⟩ := ih hp'
    exact ⟨hp'',hl'.trans hl,hs'.trans hs⟩

private theorem big_zero {s : List Nat} (hp : Positive s) (hb : Big s = 0) :
    NearFair s := by
  intro x hx
  have hcnt := List.countP_eq_zero.mp hb x hx
  have hxx := hp x hx
  simp only [decide_eq_true_eq] at hcnt
  omega

/-- Near-uniform case: the upper bound for every positive initial state. -/
theorem near_uniform_upper {s : List Nat} {k r : Nat} (hr : r < k)
    (hlen : s.length = k) (hsum : s.sum = k+r) (hp : Positive s) :
    ∃ t m, ReachIn m s t ∧ NearFair t ∧ m ≤ r-1 := by
  have hex := accounting hp
  have hbound : Extras s ≤ r-1 := by
    by_cases hb : Big s = 0
    · have hz := (zero_extras_iff hp).mpr (big_zero hp hb)
      omega
    · omega
  obtain ⟨t,hreach,hfair⟩ := reaches_fair_in_extras hp (by omega)
  exact ⟨t, Extras s, hreach, hfair, hbound⟩

/-- A legal initial state witnessing the exact worst-case lower bound. -/
theorem near_uniform_sharp {k r : Nat} (hr : r < k) :
    ∃ s : List Nat, s.length = k ∧ s.sum = k+r ∧ Positive s ∧
      ∀ t m, ReachIn m s t → NearFair t → r-1 ≤ m := by
  let s := (r+1) :: List.replicate (k-1) 1
  have hlen : s.length = k := by simp [s]; omega
  have hsum : s.sum = k+r := by simp [s, List.sum_replicate_nat]; omega
  have hpos : Positive s := by
    intro x hx
    simp only [s,List.mem_cons] at hx
    rcases hx with rfl | hx
    · omega
    · have e := (List.mem_replicate.mp hx).2
      omega
  have hb : Big s ≤ 1 := by
    unfold Big
    simp only [s,List.countP_cons,List.countP_replicate,decide_eq_true_eq]
    split <;> split <;> omega
  refine ⟨s,hlen,hsum,hpos,?_⟩
  intro t m hm ht
  obtain ⟨hp,hl,hss⟩ := reach_invariants hm hpos
  have htacc := accounting hp
  have htzero := (zero_extras_iff hp).mpr ht
  have hbig := reach_big hm
  omega

#print axioms near_uniform_upper
#print axioms near_uniform_sharp

end DoublingRule
