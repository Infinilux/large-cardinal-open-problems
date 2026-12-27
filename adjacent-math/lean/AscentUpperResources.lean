import AscentCoarseUpper

namespace SimultaneousPatterns

def leadingZeros : List Bool → Nat
  | false::l => leadingZeros l + 1
  | _ => 0

def ones (l : List Bool) : Nat := l.count true
def nzeros (l : List Bool) : Nat := (l.filter (! ·)).length

theorem ones_plus_nzeros (l : List Bool) : ones l + nzeros l = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases a <;> simp [ones,nzeros] at * <;> omega

theorem any_id_iff_ones (l : List Bool) : l.any id = true ↔ 0 < ones l := by
  induction l with
  | nil => simp [ones]
  | cons a l ih =>
    cases a <;> simp [ones] at * <;> omega

theorem leading_le_nzeros (l : List Bool) : leadingZeros l ≤ nzeros l := by
  induction l with
  | nil => simp [leadingZeros,nzeros]
  | cons a l ih => cases a <;> simp [leadingZeros,nzeros] at * <;> omega

theorem leading_le_len (l : List Bool) : leadingZeros l ≤ l.length :=
  Nat.le_trans (leading_le_nzeros l) (List.filter_sublist.length_le)

theorem leading_append_of_mark (l r : List Bool) (h : l.any id = true) :
    leadingZeros (l ++ r) = leadingZeros l := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    cases a <;> simp [leadingZeros] at * <;> simp [ih h]

theorem leading_append_of_unmarked (l r : List Bool) (h : l.any id = false) :
    leadingZeros (l ++ r) = l.length + leadingZeros r := by
  induction l with
  | nil => simp
  | cons a l ih =>
    cases a
    · simp only [List.any_cons,id_eq,Bool.false_or] at h
      simp only [List.cons_append,leadingZeros,List.length_cons]
      rw [ih h]
      omega
    · simp at h

theorem filter_leading (l : List Bool) :
    (l.filter (! ·)).any id = false := by
  induction l with
  | nil => rfl
  | cons a l ih => cases a <;> simp [ih]

theorem ones_filter (l : List Bool) :
    ones (l.filter (! ·)) = 0 := by
  have h : ¬ ((l.filter (! ·)).any id = true) := by rw [filter_leading]; decide
  rw [any_id_iff_ones] at h
  omega

structure StepResources where
  descents : Nat
  risesToSeen : Nat
  risesToUnseen : Nat
  erasedExcess : Nat
  skippedZeros : Nat

def resources (l : List Bool) (a : Bool) : StepResources :=
  if l.any id then
    ⟨0, if a then 1 else 0, if a then 0 else 1, ones l - 1,
      if a then 0 else nzeros l - leadingZeros l⟩
  else
    ⟨if a then 0 else 1,0,0,0,0⟩

/-- Exact length and mark accounting, plus the leading-zero potential
bound for the skipped-zero code. Combinatorial prerequisites for the
paper's sharp two-logarithm upper estimate. -/
theorem one_step_resources (l : List Bool) (a : Bool) (r : List Bool) :
    let s := l ++ a :: r
    let t := updateBits l a r
    let q := resources l a
    t.length + q.erasedExcess = s.length ∧
      ones t + q.risesToSeen + q.erasedExcess = ones s + q.descents ∧
      leadingZeros s + q.skippedZeros ≤ leadingZeros t + s.length*q.descents := by
  rcases h : l.any id with _ | _
  · have hl : ones l = 0 := by
      have hz : ¬ 0 < ones l := by
        intro hh
        have hf := (any_id_iff_ones l).mpr hh
        rw [h] at hf
        contradiction
      omega
    have hlx : leadingZeros (l ++ a :: r) = l.length + leadingZeros (a::r) :=
      leading_append_of_unmarked _ _ h
    have hly : leadingZeros (l ++ true :: r) = l.length :=
      (leading_append_of_unmarked _ _ h).trans (Nat.add_zero _)
    simp only [updateBits,resources,h,Bool.false_eq_true,ite_false]
    constructor
    · simp
    constructor
    · cases a <;> simp [ones,List.count_append] <;> omega
    · rw [hlx,hly]
      cases a
      · simp [leadingZeros]
        have := leading_le_len r
        omega
      · simp [leadingZeros]
  · have he : 0 < ones l := (any_id_iff_ones l).mp h
    have hsum := ones_plus_nzeros l
    have hcl : leadingZeros (l ++ a :: r) = leadingZeros l := leading_append_of_mark _ _ h
    have hcr : leadingZeros (l.filter (! ·) ++ true :: r ++ [false]) = nzeros l := by
      simp only [List.append_assoc,List.cons_append]
      rw [leading_append_of_unmarked _ _ (filter_leading l)]
      rfl
    simp only [updateBits,resources,h,ite_true]
    constructor
    · simp only [List.length_append,List.length_cons]
      change nzeros l + (r.length+1+1)+(ones l-1) = l.length+(r.length+1)
      omega
    constructor
    · have hz := ones_filter l
      have ht : ones (l.filter (! ·) ++ true :: r ++ [false]) = 1+ones r := by
        have hv : (l.filter (! ·)).count true = 0 := hz
        simp [ones,List.count_append,hv,Nat.add_comm]
      rw [ht]
      simp only [ones] at he
      cases a <;> simp [ones,List.count_append] <;> omega
    · rw [hcl,hcr]
      cases a <;> simp
      · have := leading_le_nzeros l
        omega
      · exact leading_le_nzeros l


abbrev Split := List Bool × Bool × List Bool

inductive LabelRun : List Bool → List Split → List Bool → Prop
  | nil (s : List Bool) : LabelRun s [] s
  | cons {l r : List Bool} {a : Bool} {cs : List Split} {t : List Bool} :
      LabelRun (updateBits l a r) cs t →
      LabelRun (l ++ a :: r) ((l,a,r)::cs) t

def StepResources.add (a b : StepResources) : StepResources :=
  ⟨a.descents+b.descents, a.risesToSeen+b.risesToSeen,
    a.risesToUnseen+b.risesToUnseen, a.erasedExcess+b.erasedExcess,
    a.skippedZeros+b.skippedZeros⟩

def totalResources : List Split → StepResources
  | [] => ⟨0,0,0,0,0⟩
  | (l,a,_)::cs => (resources l a).add (totalResources cs)

/-- On every legal continuation, erased-excess and marker changes
telescope exactly, while skipped-zero steps obey a uniform potential bound. -/
theorem run_resources {s t : List Bool} {cs : List Split} (h : LabelRun s cs t) :
    let q := totalResources cs
    t.length + q.erasedExcess = s.length ∧
      ones t + q.risesToSeen + q.erasedExcess = ones s + q.descents ∧
      leadingZeros s + q.skippedZeros ≤ leadingZeros t + s.length*q.descents ∧
      q.descents + q.risesToSeen + q.risesToUnseen ≤ cs.length := by
  induction h with
  | nil s => simp [totalResources]
  | @cons l r a cs t hh ih =>
    let m := updateBits l a r
    let s := l ++ a :: r
    let k := resources l a
    let q := totalResources cs
    obtain ⟨hlen,hseen,hskip,hsum⟩ := ih
    obtain ⟨hmlen,hmseen,hmskip⟩ := one_step_resources l a r
    change t.length + q.erasedExcess = m.length at hlen
    change ones t + q.risesToSeen + q.erasedExcess = ones m + q.descents at hseen
    change leadingZeros m + q.skippedZeros ≤ leadingZeros t + m.length*q.descents at hskip
    have hk : k.descents+k.risesToSeen+k.risesToUnseen ≤ 1 := by
      change (resources l a).descents + (resources l a).risesToSeen + (resources l a).risesToUnseen ≤ 1
      cases ha : l.any id <;> cases a <;> simp [resources,ha]
    change leadingZeros s + k.skippedZeros ≤ leadingZeros m + s.length*k.descents at hmskip
    change m.length+k.erasedExcess = s.length at hmlen
    have hle : m.length ≤ s.length := by omega
    have hmul := Nat.mul_le_mul_right q.descents hle
    simp only [totalResources,StepResources.add,List.length_cons,Nat.mul_add]
    change t.length + (k.erasedExcess+q.erasedExcess) = s.length ∧
      ones t + (k.risesToSeen+q.risesToSeen) + (k.erasedExcess+q.erasedExcess) =
        ones s + (k.descents+q.descents) ∧
      leadingZeros s + (k.skippedZeros+q.skippedZeros) ≤
        leadingZeros t + (s.length*k.descents+s.length*q.descents) ∧
      (k.descents+q.descents)+(k.risesToSeen+q.risesToSeen)+(k.risesToUnseen+q.risesToUnseen) ≤ cs.length+1
    change ones m+k.risesToSeen+k.erasedExcess = ones s+k.descents at hmseen
    change q.descents+q.risesToSeen+q.risesToUnseen ≤ cs.length at hsum
    exact ⟨by omega,by omega,by omega,by omega⟩

theorem sharp_path_budgets {s t : List Bool} {cs : List Split} (h : LabelRun s cs t)
    (hs : ones s = 1) :
    let q := totalResources cs
    q.erasedExcess ≤ s.length ∧
      q.descents ≤ q.risesToSeen + 2*s.length ∧
      q.skippedZeros ≤ s.length*(q.descents+1) := by
  let q := totalResources cs
  obtain ⟨hlen,hseen,hskip,_⟩ := run_resources h
  change t.length+q.erasedExcess = s.length at hlen
  change ones t+q.risesToSeen+q.erasedExcess = ones s+q.descents at hseen
  change leadingZeros s+q.skippedZeros ≤ leadingZeros t+s.length*q.descents at hskip
  have h1 := ones_plus_nzeros t
  have h2 := leading_le_len t
  change q.erasedExcess ≤ s.length ∧ q.descents ≤ q.risesToSeen + 2*s.length ∧
    q.skippedZeros ≤ s.length*(q.descents+1)
  rw [Nat.mul_add,Nat.mul_one]
  exact ⟨by omega,by omega,by omega⟩


inductive ChoiceCode
  | stay
  | descend (position : Nat)
  | riseSeen (erasedExcess : Nat)
  | riseUnseen (erasedExcess skippedZeros : Nat)
  deriving DecidableEq

def codeChoice (l : List Bool) (a : Bool) : ChoiceCode :=
  if l.any id then
    if a then .riseSeen (ones l-1)
      else .riseUnseen (ones l-1) (nzeros l-leadingZeros l)
  else if a then .stay else .descend l.length

theorem equal_cut_of_equal_index {l₁ r₁ l₂ r₂ : List Bool} {a₁ a₂ : Bool}
    (h : l₁ ++ a₁ :: r₁ = l₂ ++ a₂ :: r₂) (hl : l₁.length = l₂.length) :
    (l₁,a₁,r₁) = (l₂,a₂,r₂) := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => simpa using h
    | cons x xs => simp at hl
  | cons x xs ih =>
    cases l₂ with
    | nil => simp at hl
    | cons y ys =>
      simp only [List.cons_append,List.cons.injEq] at h
      simp only [List.length_cons,Nat.add_right_cancel_iff] at hl
      have H := ih h.2 hl
      simp only [Prod.mk.injEq] at H ⊢
      exact ⟨by rw [h.1,H.1],H.2⟩

theorem cut_left_prefix_strict {l₁ r₁ l₂ r₂ : List Bool} {a₁ a₂ : Bool}
    (h : l₁ ++ a₁ :: r₁ = l₂ ++ a₂ :: r₂) (hl : l₁.length < l₂.length) :
    ∃ u, l₂ = l₁ ++ a₁ :: u := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => simp at hl
    | cons y ys =>
      have h' := List.cons.inj h
      exact ⟨ys, by simp only [h'.1,List.nil_append]⟩
  | cons x xs ih =>
    cases l₂ with
    | nil => simp at hl
    | cons y ys =>
      have h' := List.cons.inj h
      simp only [List.length_cons] at hl
      obtain ⟨u,hu⟩ := ih h'.2 (by omega)
      exact ⟨u, by rw [← h'.1,hu,List.cons_append]⟩

theorem earlier_seen_code_lt {l₁ r₁ l₂ r₂ : List Bool} {a₂ : Bool}
    (h : l₁ ++ true :: r₁ = l₂ ++ a₂ :: r₂) (hl : l₁.length < l₂.length) :
    ones l₁ < ones l₂ := by
  obtain ⟨u,hu⟩ := cut_left_prefix_strict h hl
  rw [hu]
  simp [ones,List.count_append]

theorem seen_code_index {l₁ r₁ l₂ r₂ : List Bool}
    (h : l₁ ++ true :: r₁ = l₂ ++ true :: r₂) (he : ones l₁ = ones l₂) :
    l₁.length = l₂.length := by
  by_cases h₁ : l₁.length < l₂.length
  · have := earlier_seen_code_lt h h₁
    omega
  · by_cases h₂ : l₂.length < l₁.length
    · have := earlier_seen_code_lt h.symm h₂
      omega
    · omega

/-- The short code uniquely determines a legal selection within a fixed label.
It reproduces counts with multiplicity even when destination labels agree. -/
theorem codeChoice_injective_at_label {l₁ r₁ l₂ r₂ : List Bool} {a₁ a₂ : Bool}
    (h : l₁ ++ a₁ :: r₁ = l₂ ++ a₂ :: r₂)
    (hc : codeChoice l₁ a₁ = codeChoice l₂ a₂) :
    (l₁,a₁,r₁) = (l₂,a₂,r₂) := by
  apply equal_cut_of_equal_index h
  have hOn₁ := any_id_iff_ones l₁
  have hOn₂ := any_id_iff_ones l₂
  have hl₁ := ones_plus_nzeros l₁
  have hl₂ := ones_plus_nzeros l₂
  have hg₁ := leading_le_nzeros l₁
  have hg₂ := leading_le_nzeros l₂
  cases ha₁ : l₁.any id <;> cases ha₂ : l₂.any id <;> cases a₁ <;> cases a₂ <;>
    simp [codeChoice,ha₁,ha₂] at hc
  · exact hc
  · apply seen_code_index h
    rw [ha₁] at hOn₁
    rw [ha₂] at hOn₂
    simp only [Bool.false_eq_true,false_iff] at hOn₁ hOn₂
    omega
  · have hP₁ := hOn₁.mp ha₁
    have hP₂ := hOn₂.mp ha₂
    have hL₁ := leading_append_of_mark l₁ (false::r₁) ha₁
    have hL₂ := leading_append_of_mark l₂ (false::r₂) ha₂
    rw [h,hL₂] at hL₁
    omega
  · apply seen_code_index h
    have hP₁ := hOn₁.mp ha₁
    have hP₂ := hOn₂.mp ha₂
    omega

end SimultaneousPatterns

#print axioms SimultaneousPatterns.sharp_path_budgets
#print axioms SimultaneousPatterns.codeChoice_injective_at_label
