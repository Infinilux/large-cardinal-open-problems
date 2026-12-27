import Std

/-! The simultaneous avoidance class for 0120 and 0121.
The ordered frontier uses concrete values of the sequence before projecting to
the bit labels in the finite transfer recurrence. -/

namespace SimultaneousPatterns

/-- All choices of a single position, retaining both surrounding lists. -/
def cuts : List α → List (List α × α × List α)
  | [] => []
  | a :: as => ([], a, as) :: (cuts as).map (fun (l,b,r) => (a :: l,b,r))

theorem cuts_map (f : α → β) (xs : List α) :
    cuts (xs.map f) =
    (cuts xs).map (fun (l,b,r) => (l.map f, f b, r.map f)) := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    simp only [List.map_cons, cuts, ih, List.map_map]
    rfl

theorem mem_cuts {xs l r : List α} {a : α} :
    (l,a,r) ∈ cuts xs ↔ xs = l ++ a :: r := by
  induction xs generalizing l a r with
  | nil =>
    cases l <;> simp [cuts]
  | cons b bs ih =>
    cases l with
    | nil => simp [cuts, eq_comm, and_comm]
    | cons c cs =>
      simp only [cuts, List.mem_cons, Prod.mk.injEq, List.cons_ne_nil, false_and,
        false_or, List.mem_map, List.cons_append, List.cons.injEq]
      constructor
      · rintro ⟨⟨l,a',r'⟩, hm, he⟩
        obtain ⟨⟨hc, hl⟩, ha, hr⟩ := he
        simp only at hl ha hr
        subst c; subst l; subst a'; subst r'
        exact ⟨rfl, ih.mp hm⟩
      · rintro ⟨rfl, he⟩
        exact ⟨(cs,a,r), ih.mpr he, ⟨⟨rfl,rfl⟩,rfl,rfl⟩⟩

abbrev Marked := Nat × Bool
structure Frontier where
  entries : List Marked
  cap : Nat

/-- Choosing after an existing mark is an ascent. It deletes all previously
seen smaller values (marks in the left list) and exposes one fresh value. -/
def updateBits (l : List Bool) (_a : Bool) (r : List Bool) : List Bool :=
  if l.any id then l.filter (! ·) ++ true :: r ++ [false]
  else l ++ true :: r

def updateFrontier (cap : Nat) (l : List Marked) (a : Marked) (r : List Marked) :
    Frontier :=
  if l.any Prod.snd then ⟨l.filter (! ·.2) ++ (a.1,true) :: r ++ [(cap+1,false)], cap+1⟩
  else ⟨l ++ (a.1,true) :: r, cap⟩

def bits (F : Frontier) : List Bool := F.entries.map Prod.snd

def step (L : List Bool) : List (List Bool) :=
  (cuts L).map (fun (l,a,r) => updateBits l a r)

def frontierStep (F : Frontier) : List Frontier :=
  (cuts F.entries).map (fun (l,a,r) => updateFrontier F.cap l a r)

theorem update_projection (cap : Nat) (l : List Marked) (a : Marked) (r : List Marked) :
    bits (updateFrontier cap l a r) =
    updateBits (l.map Prod.snd) a.2 (r.map Prod.snd) := by
  simp only [bits, updateFrontier, updateBits, List.any_map]
  change (Frontier.entries (if l.any Prod.snd then _ else _)).map Prod.snd =
    if l.any Prod.snd then _ else _
  split <;> simp [List.filter_map, Function.comp_def]

theorem step_projection (F : Frontier) :
    (frontierStep F).map bits = step (bits F) := by
  simp only [step, bits, cuts_map, frontierStep, List.map_map]
  apply List.map_congr_left
  intro x _
  rcases x with ⟨l,a,r⟩
  exact update_projection F.cap l a r

def walks (next : α → List α) : Nat → α → Nat
  | 0, _ => 1
  | n+1, s => ((next s).map (walks next n)).sum

/-- The entire continuation count is preserved by the compressed transition,
not just the set of labels reachable after one step. -/
theorem walks_projection (n : Nat) (F : Frontier) :
    walks frontierStep n F = walks step n (bits F) := by
  induction n generalizing F with
  | zero => rfl
  | succ n ih =>
    simp only [walks, ← step_projection, List.map_map]
    congr 1
    apply List.map_congr_left
    intro x _
    exact ih x

def initial (r y : Nat) : Frontier :=
  ⟨(List.range (r+1)).map (fun i => (i+2, i+2 == y)), r+2⟩

def row (r n : Nat) : Nat :=
  ((List.range r).map (fun j => walks step n (bits (initial r (j+2))))).sum

theorem row_exact (r n : Nat) :
    row r n =
    ((List.range r).map (fun j => walks frontierStep n (initial r (j+2)))).sum := by
  simp [row, walks_projection]

/-- A genuine pattern occurrence is an order-preserving subsequence. -/
def Avoids (xs : List Nat) : Prop :=
  ¬ ∃ a b c, a < b ∧ b < c ∧
    (([a,b,c,a] : List Nat).Sublist xs ∨ ([a,b,c,b] : List Nat).Sublist xs)

def Blocked (xs : List Nat) (v : Nat) : Prop :=
  ∃ a b c, a < b ∧ b < c ∧ ([a,b,c] : List Nat).Sublist xs ∧ (v = a ∨ v = b)

theorem singleton_sublist_cases {α : Type} {s : List α} {x : α}
    (h : s.Sublist [x]) : s = [] ∨ s = [x] := by
  cases h with
  | cons _ h => cases h; exact Or.inl rfl
  | cons_cons _ h => cases h; exact Or.inr rfl

theorem sublist_snoc_cases {α : Type} (zs xs : List α) (v x : α)
    (h : (zs ++ [v]).Sublist (xs ++ [x])) :
    (zs ++ [v]).Sublist xs ∨ (v = x ∧ zs.Sublist xs) := by
  obtain ⟨l,r,he,hl,hr⟩ := List.sublist_append_iff.mp h
  rcases singleton_sublist_cases hr with rfl | rfl
  · exact Or.inl (by simpa [he] using hl)
  · have hlast : v = x := by
      have h' := congrArg List.getLast? he
      simpa using h'
    subst x
    have hp : zs = l := List.append_cancel_right he
    subst l
    exact Or.inr ⟨rfl, hl⟩

theorem avoids_snoc_iff (xs : List Nat) (v : Nat) :
    Avoids (xs ++ [v]) ↔ Avoids xs ∧ ¬ Blocked xs v := by
  constructor
  · intro hn
    constructor
    · rintro ⟨a,b,c,hab,hbc,h⟩
      exact hn ⟨a,b,c,hab,hbc,h.imp
        (fun h => h.trans (List.sublist_append_left xs [v]))
        (fun h => h.trans (List.sublist_append_left xs [v]))⟩
    · rintro ⟨a,b,c,hab,hbc,h,h'⟩
      rcases h' with rfl | rfl
      · exact hn ⟨v,b,c,hab,hbc,Or.inl (h.append (List.Sublist.refl _))⟩
      · exact hn ⟨a,v,c,hab,hbc,Or.inr (h.append (List.Sublist.refl _))⟩
  · rintro ⟨hn,hb⟩ ⟨a,b,c,hab,hbc,h | h⟩
    · rcases sublist_snoc_cases [a,b,c] xs a v h with he | ⟨he,hm⟩
      · exact hn ⟨a,b,c,hab,hbc,Or.inl he⟩
      · exact hb ⟨a,b,c,hab,hbc,hm,Or.inl he.symm⟩
    · rcases sublist_snoc_cases [a,b,c] xs b v h with he | ⟨he,hm⟩
      · exact hn ⟨a,b,c,hab,hbc,Or.inr he⟩
      · exact hb ⟨a,b,c,hab,hbc,hm,Or.inr he.symm⟩

def Overshadowed (xs : List Nat) (v : Nat) : Prop :=
  ∃ c, v < c ∧ ([v,c] : List Nat).Sublist xs

theorem blocked_iff_overshadowed {xs : List Nat} {v : Nat} (hv : 0 < v) :
    Blocked (0::xs) v ↔ Overshadowed (0::xs) v := by
  constructor
  · rintro ⟨a,b,c,hab,hbc,h,hv'⟩
    rcases hv' with rfl | rfl
    · exact ⟨c, by omega, ((List.Sublist.refl [v]).append
        ((List.Sublist.refl [c]).cons b)).trans h⟩
    · exact ⟨c, hbc, ((List.Sublist.refl [v,c]).cons a).trans h⟩
  · rintro ⟨c,hvc,h⟩
    have ht : ([v,c] : List Nat).Sublist xs := by
      cases h with
      | cons _ h => exact h
      | cons_cons _ _ => omega
    exact ⟨0,v,c,by omega,hvc,ht.cons_cons 0,Or.inr rfl⟩

theorem low_blocked {xs : List Nat} {y : Nat} (hy : 1 < y)
    (h : ([0,1,y] : List Nat).Sublist xs) :
    Blocked xs 0 ∧ Blocked xs 1 :=
  ⟨⟨0,1,y,by omega,hy,h,Or.inl rfl⟩,⟨0,1,y,by omega,hy,h,Or.inr rfl⟩⟩


theorem sublist_pair_snoc (xs : List Nat) (v c x : Nat) :
    ([v,c] : List Nat).Sublist (xs ++ [x]) ↔
      ([v,c] : List Nat).Sublist xs ∨ c = x ∧ v ∈ xs := by
  simpa [List.singleton_sublist] using
    Iff.intro (sublist_snoc_cases [v] xs c x) (fun h => by
      rcases h with h | ⟨rfl,h⟩
      · exact h.trans (List.sublist_append_left _ _)
      · exact h.append (List.Sublist.refl [c]))

theorem overshadowed_snoc_iff (xs : List Nat) (v x : Nat) :
    Overshadowed (xs ++ [x]) v ↔ Overshadowed xs v ∨ v < x ∧ v ∈ xs := by
  simp only [Overshadowed, sublist_pair_snoc]
  constructor
  · rintro ⟨c,hc,h | ⟨rfl,hm⟩⟩
    · exact Or.inl ⟨c,hc,h⟩
    · exact Or.inr ⟨hc,hm⟩
  · rintro (⟨c,hc,h⟩ | ⟨hc,hm⟩)
    · exact ⟨c,hc,Or.inl h⟩
    · exact ⟨x,hc,Or.inr ⟨rfl,hm⟩⟩


/-- An independently specified raw history maintains its ordered list of
still-available high values and exactly marks the values already encountered. -/
structure Correct (xs : List Nat) (F : Frontier) : Prop where
  sorted : F.entries.Pairwise (fun a b => a.1 < b.1)
  bounded : ∀ v ∈ xs, v ≤ F.cap
  available : ∀ v t, (v,t) ∈ F.entries ↔
    2 ≤ v ∧ v ≤ F.cap ∧ ¬ Overshadowed xs v ∧ (t = true ↔ v ∈ xs)

theorem ascending_test {xs : List Nat} {v old : Nat}
    {l r : List Marked} {t : Bool} {F : Frontier}
    (h : Correct (xs ++ [old]) F) (he : F.entries = l ++ (v,t) :: r)
    (hold : 2 ≤ old) (hn : ¬ Overshadowed (xs ++ [old]) old) :
    l.any Prod.snd = true ↔ old < v := by
  have hs := List.pairwise_append.mp (he ▸ h.sorted)
  have hm : (old,true) ∈ F.entries :=
    (h.available _ _).mpr ⟨hold, h.bounded old (by simp), hn, by simp⟩
  simp only [List.any_eq_true, Prod.exists]
  constructor
  · rintro ⟨w,b,hw,rfl⟩
    have h₁ : w < v := hs.2.2 (w,true) hw (v,t) (by simp)
    have hwl : (w,true) ∈ F.entries := by rw [he]; exact List.mem_append_left _ hw
    have h₂ := (h.available _ _).mp hwl
    have h₃ : ¬ w < old := fun hw' =>
      h₂.2.2.1 ((overshadowed_snoc_iff _ _ _).mpr
        (Or.inr ⟨hw', by simpa [Nat.ne_of_lt hw'] using h₂.2.2.2.mp rfl⟩))
    omega
  · intro huv
    refine ⟨old,true,?_,rfl⟩
    rw [he, List.mem_append] at hm
    rcases hm with hm | hm
    · exact hm
    · have hvold : v ≤ old := by
        rcases List.mem_cons.mp hm with he' | hr
        · exact Nat.le_of_eq (congrArg Prod.fst he').symm
        · exact Nat.le_of_lt ((List.pairwise_cons.mp hs.2.1).1 _ hr)
      omega


def keep (v : Nat) (a : Marked) : Bool := !(decide (a.1 < v) && a.2)
def mark (v : Nat) (a : Marked) : Marked := (a.1,a.2 || (a.1 == v))

theorem update_split (cap v : Nat) (t : Bool) (l r : List Marked)
    (hs : (l ++ (v,t) :: r).Pairwise (fun a b => a.1 < b.1)) :
    (updateFrontier cap l (v,t) r).entries =
      (((l ++ (v,t) :: r).filter (keep v)).map (mark v)) ++
      if l.any Prod.snd then [(cap+1,false)] else [] := by
  have hc := List.pairwise_append.mp hs
  have hl (a : Marked) (ha : a ∈ l) : a.1 < v :=
    hc.2.2 a ha (v,t) (List.mem_cons_self ..)
  have hr (a : Marked) (ha : a ∈ r) : v < a.1 :=
    (List.pairwise_cons.mp hc.2.1).1 a ha
  have fl : l.filter (keep v) = l.filter (! ·.2) := by
    apply List.filter_congr
    intro a ha
    simp [keep, hl a ha]
  have fr : r.filter (keep v) = r := by
    apply List.filter_eq_self.mpr
    intro a ha
    simp [keep, Nat.not_lt_of_ge (Nat.le_of_lt (hr a ha))]
  have ml : (l.filter (! ·.2)).map (mark v) = l.filter (! ·.2) := by
    calc
      _ = (l.filter (! ·.2)).map id := List.map_congr_left (fun a ha => by
        have hb : (a.1 == v) = false := by simpa using Nat.ne_of_lt (hl _ (List.mem_filter.mp ha).1)
        simp [mark, hb])
      _ = _ := List.map_id _
  have mr : r.map (mark v) = r := by
    calc
      _ = r.map id := List.map_congr_left (fun a ha => by
        have hb : (a.1 == v) = false := by simpa using Nat.ne_of_gt (hr _ ha)
        simp [mark, hb])
      _ = _ := List.map_id _
  simp only [updateFrontier, List.filter_append, List.filter_cons, keep,
    Nat.lt_irrefl, decide_false, Bool.false_and, Bool.not_false, ite_true,
    List.map_append, List.map_cons]
  change Frontier.entries (if l.any Prod.snd then _ else _) =
    ((l.filter (keep v)).map (mark v) ++ mark v (v,t) :: (r.filter (keep v)).map (mark v))
      ++ if l.any Prod.snd then [(cap+1,false)] else []
  rw [fl,fr,ml,mr]
  simp only [mark, beq_self_eq_true, Bool.or_true]
  split
  · simp
  · rename_i hn
    have hl' : l.filter (! ·.2) = l := by
      apply List.filter_eq_self.mpr
      intro a ha
      cases h : a.2 with
      | false => rfl
      | true => exact (hn (List.any_eq_true.mpr ⟨a,ha,h⟩)).elim
    simp [hl']


theorem reindexed_mem {xs : List Nat} {F : Frontier} (h : Correct xs F)
    (v w : Nat) (b : Bool) :
    (w,b) ∈ ((F.entries.filter (keep v)).map (mark v)) ↔
     2 ≤ w ∧ w ≤ F.cap ∧ ¬ Overshadowed (xs ++ [v]) w ∧
       (b = true ↔ w ∈ xs ++ [v]) := by
  simp only [List.mem_map, Prod.exists, List.mem_filter, h.available, keep, mark,
    Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not,
    Prod.mk.injEq, overshadowed_snoc_iff,
    List.mem_append, List.mem_singleton, not_or]
  constructor
  · rintro ⟨a,t,⟨⟨ha,hc,hd,hh⟩,hk⟩,rfl,rfl⟩
    refine ⟨ha,hc,⟨hd,?_⟩,?_⟩
    · rcases hk with hh' | rfl
      · exact fun he => hh' he.1
      · exact fun he => Bool.noConfusion (hh.mpr he.2)
    · simp [hh]
  · rintro ⟨ha,hc,⟨hno,hn⟩,hb⟩
    let t := decide (w ∈ xs)
    have hh : t = true ↔ w ∈ xs := by simp [t]
    refine ⟨w,t,⟨⟨ha,hc,hno,hh⟩,?_⟩,rfl,?_⟩
    · by_cases hlt : w < v
      · exact Or.inr (Bool.eq_false_iff.mpr (fun ht => hn ⟨hlt, hh.mp ht⟩))
      · exact Or.inl hlt
    · have he : (t || (w == v)) = true ↔ b = true := by simp [hh, hb]
      cases b <;> simpa using he

theorem frontier_correct_snoc {xs : List Nat} {F : Frontier} {old v : Nat}
    {t : Bool} {l r : List Marked} (h : Correct (xs ++ [old]) F)
    (he : F.entries = l ++ (v,t) :: r) :
    Correct ((xs ++ [old]) ++ [v]) (updateFrontier F.cap l (v,t) r) := by
  let Y := xs ++ [old]
  let G := updateFrontier F.cap l (v,t) r
  let Z := (F.entries.filter (keep v)).map (mark v)
  let rise := l.any Prod.snd
  change Correct (Y ++ [v]) G
  have hv : 2 ≤ v ∧ v ≤ F.cap := by
    have hm : (v,t) ∈ F.entries := by simp [he]
    have hb := (h.available _ _).mp hm
    exact ⟨hb.1,hb.2.1⟩
  have hg : G.entries = Z ++ if rise then [(F.cap+1,false)] else [] := by
    dsimp [G,Z,rise]; rw [he]; exact update_split _ _ _ _ _ (he ▸ h.sorted)
  have hc : G.cap = if rise then F.cap+1 else F.cap := by
    simp [G, rise, updateFrontier]; split <;> rfl
  have hYn (w : Nat) (hm : w ∈ Y ++ [v]) : w ≤ F.cap := by
    rcases List.mem_append.mp hm with hm | hm
    · exact h.bounded _ hm
    · exact (List.mem_singleton.mp hm).symm ▸ hv.2
  have hz : Z.Pairwise (fun a b => a.1 < b.1) := by
    apply List.pairwise_map.mpr
    exact h.sorted.filter _
  constructor
  · rw [hg]
    split
    · refine List.pairwise_append.mpr ⟨hz, List.pairwise_singleton _ _, ?_⟩
      rintro ⟨w,b⟩ hm a ha
      have hw := ((reindexed_mem h _ _ _).mp hm).2.1
      simp only [List.mem_singleton] at ha
      subst a
      change w < F.cap+1
      omega
    · simpa using hz
  · intro w hm
    rw [hc]
    have hw := hYn _ hm
    split <;> omega
  · intro w b
    have hf := reindexed_mem h v w b
    change (w,b) ∈ Z ↔ 2 ≤ w ∧ w ≤ F.cap ∧ ¬ Overshadowed (Y ++ [v]) w ∧
      (b = true ↔ w ∈ Y ++ [v]) at hf
    rw [hg,hc]
    split
    · rw [List.mem_append, List.mem_singleton, Prod.mk.injEq, hf]
      have hw : ¬ (F.cap+1) ∈ Y ++ [v] := fun hm => by have := hYn _ hm; omega
      have hno : ¬ Overshadowed (Y ++ [v]) (F.cap+1) := by
        rintro ⟨c,_,hm⟩
        exact hw (hm.subset (by simp))
      constructor
      · rintro (⟨hl,hcap,ho,hb⟩ | ⟨rfl,rfl⟩)
        · exact ⟨hl, by omega,ho,hb⟩
        · exact ⟨by omega, by omega, hno, by simp [hw]⟩
      · rintro ⟨hl,hcap,ho,hb⟩
        by_cases hl' : w ≤ F.cap
        · exact Or.inl ⟨hl,hl',ho,hb⟩
        · have heq : w = F.cap+1 := by omega
          subst w
          exact Or.inr ⟨rfl, Bool.eq_false_iff.mpr (fun ht => hw (hb.mp ht))⟩
    · rw [List.append_nil]; exact hf


theorem sorted_eq (u w : List Nat)
    (hu : u.Pairwise (· < ·)) (hw : w.Pairwise (· < ·))
    (hm : ∀ v, v ∈ u ↔ v ∈ w) : u = w := by
  induction u generalizing w with
  | nil =>
    cases w with
    | nil => rfl
    | cons a as => exact (by simpa using (hm a).mpr (List.mem_cons_self ..))
  | cons a as ih =>
    cases w with
    | nil => exact (by simpa using (hm a).mp (List.mem_cons_self ..))
    | cons b bs =>
      have ha := List.pairwise_cons.mp hu
      have hb := List.pairwise_cons.mp hw
      have h₁ : a ∈ b :: bs := (hm a).mp (List.mem_cons_self ..)
      have h₂ : b ∈ a :: as := (hm b).mpr (List.mem_cons_self ..)
      have h₃ : a = b := by
        rcases List.mem_cons.mp h₁ with h | h
        · exact h
        · have hh := hb.1 _ h
          rcases List.mem_cons.mp h₂ with h' | h'
          · exact h'.symm
          · have hh' := ha.1 _ h'
            omega
      subst b
      congr 1
      apply ih _ ha.2 hb.2
      intro v
      by_cases h : v = a
      · subst v
        exact iff_of_false (fun he => Nat.lt_irrefl _ (ha.1 _ he))
          (fun he => Nat.lt_irrefl _ (hb.1 _ he))
      · simpa [h] using hm v

theorem cuts_selected_map (l : List α) :
    (cuts l).map (fun p => p.2.1) = l := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    simp only [cuts, List.map_cons, List.map_map]
    congr 1

structure HighHistory (xs : List Nat) (old : Nat) : Prop where
  zero : ∃ tail, xs = 0 :: tail
  increasing : ∃ y, 1 < y ∧ ([0,1,y] : List Nat).Sublist xs
  oldHigh : 2 ≤ old
  recent : ¬ Overshadowed xs old

/-- Independent count: choose directly from all natural numbers up to the
current ascent bound, checking subsequences via the blocked-triple condition. -/
noncomputable def rawChoices (xs : List Nat) (cap : Nat) : List Nat :=
  (List.range (cap+1)).filter (fun y => @decide (¬ Blocked xs y) (Classical.propDecidable _))

noncomputable def rawCount : Nat → List Nat → Nat → Nat → Nat
  | 0, _, _, _ => 1
  | n+1, xs, old, cap =>
    ((rawChoices xs cap).map (fun v =>
      rawCount n (xs ++ [v]) v (if old < v then cap+1 else cap))).sum

theorem rawChoices_mem (xs : List Nat) (cap v : Nat) :
    v ∈ rawChoices xs cap ↔ v ≤ cap ∧ ¬ Blocked xs v := by
  classical
  simp [rawChoices, Nat.lt_succ_iff]

theorem unblocked_iff {xs : List Nat} {old v : Nat} (h : HighHistory xs old) :
    ¬ Blocked xs v ↔ 2 ≤ v ∧ ¬ Overshadowed xs v := by
  by_cases hv : 2 ≤ v
  · obtain ⟨tail,rfl⟩ := h.zero
    rw [blocked_iff_overshadowed (by omega)]
    exact ⟨fun he => ⟨hv,he⟩, fun he => he.2⟩
  · obtain ⟨y,hy,hs⟩ := h.increasing
    have hb := low_blocked hy hs
    have h' : v = 0 ∨ v = 1 := by omega
    rcases h' with rfl | rfl
    · exact iff_of_false (fun he => he hb.1) (fun he => hv he.1)
    · exact iff_of_false (fun he => he hb.2) (fun he => hv he.1)

theorem choices_projection {xs : List Nat} {old : Nat} {F : Frontier}
    (h : Correct xs F) (hh : HighHistory xs old) :
    F.entries.map Prod.fst = rawChoices xs F.cap := by
  apply sorted_eq
  · exact List.pairwise_map.mpr h.sorted
  · exact List.pairwise_lt_range.filter _
  · intro v
    rw [rawChoices_mem, unblocked_iff hh]
    constructor
    · intro hm
      obtain ⟨⟨w,b⟩,he,rfl⟩ := List.mem_map.mp hm
      have := (h.available _ _).mp he
      exact ⟨this.2.1,this.1,this.2.2.1⟩
    · rintro ⟨hc,hl,hn⟩
      classical
      exact List.mem_map.mpr
        ⟨(v,decide (v ∈ xs)), (h.available _ _).mpr ⟨hl,hc,hn,by simp⟩,rfl⟩

theorem highHistory_snoc {xs : List Nat} {old v : Nat}
    (h : HighHistory xs old) (hv : ¬ Blocked xs v) :
    HighHistory (xs ++ [v]) v := by
  rw [unblocked_iff h] at hv
  refine ⟨?_, ?_, hv.1, ?_⟩
  · obtain ⟨tail,ht⟩ := h.zero
    exact ⟨tail ++ [v], by rw [ht, List.cons_append]⟩
  · obtain ⟨y,hy,hs⟩ := h.increasing
    exact ⟨y,hy,hs.trans (List.sublist_append_left _ _)⟩
  · rw [overshadowed_snoc_iff]
    rintro (hm | ⟨he,_⟩)
    · exact hv.2 hm
    · exact Nat.lt_irrefl _ he

/-- Full semantic correctness of the transfer recurrence after the first high
entry, for arbitrary length and arbitrary legal starting history. -/
theorem walks_eq_rawCount (n : Nat) (xs : List Nat) (old : Nat) (F : Frontier)
    (h : Correct (xs ++ [old]) F) (hh : HighHistory (xs ++ [old]) old) :
    walks step n (bits F) = rawCount n (xs ++ [old]) old F.cap := by
  rw [← walks_projection]
  induction n generalizing xs old F with
  | zero => rfl
  | succ n ih =>
    have hr : rawChoices (xs ++ [old]) F.cap =
        (cuts F.entries).map (fun p => p.2.1.1) := by
      rw [← choices_projection h hh]
      conv => lhs; rw [← cuts_selected_map F.entries]
      simp only [List.map_map]
      rfl
    rw [walks,rawCount,frontierStep,hr]
    simp only [List.map_map]
    congr 1
    apply List.map_congr_left
    rintro ⟨l,⟨v,t⟩,r⟩ hm
    change walks frontierStep n (updateFrontier F.cap l (v,t) r) =
      rawCount n ((xs ++ [old]) ++ [v]) v (if old < v then F.cap+1 else F.cap)
    have he := mem_cuts.mp hm
    have hg := frontier_correct_snoc h he
    have hlegal : ¬ Blocked (xs ++ [old]) v := by
      have hj := (h.available v t).mp (show (v,t) ∈ F.entries from by simp [he])
      exact (unblocked_iff hh).mpr ⟨hj.1,hj.2.2.1⟩
    have hn := highHistory_snoc hh hlegal
    have he' : (updateFrontier F.cap l (v,t) r).cap =
        if old < v then F.cap+1 else F.cap := by
      have haft := ascending_test h he hh.oldHigh hh.recent
      unfold updateFrontier
      split
      · rename_i hp; simp [haft.mp hp]
      · rename_i hp; have hnlt : ¬ old < v := fun hx => hp (haft.mpr hx)
        simp [hnlt]
    exact (ih _ _ _ hg hn).trans (by rw [he'])


def Binary (xs : List Nat) : Prop := ∀ v ∈ xs, v ≤ 1

theorem binary_unblocked {xs : List Nat} (h : Binary xs) (v : Nat) :
    ¬ Blocked xs v := by
  rintro ⟨a,b,c,ha,hb,hs,_⟩
  have hc := h c (hs.subset (by simp))
  omega

theorem initial_frontier_correct {xs : List Nat} {r y : Nat}
    (h : Binary xs) (hy : 2 ≤ y) (hc : y ≤ r+1) :
    Correct (xs ++ [y]) (initial r y) := by
  constructor
  · apply List.pairwise_map.mpr
    exact List.pairwise_lt_range.imp (fun h => by simpa using h)
  · intro v hv
    rcases List.mem_append.mp hv with hv | hv
    · have h₀ := h v hv
      change v ≤ r+2
      omega
    · rw [List.mem_singleton] at hv
      subst v
      change y ≤ r+2
      omega
  · intro v b
    have hov (hv : 2 ≤ v) : ¬ Overshadowed (xs ++ [y]) v := by
      rw [overshadowed_snoc_iff]
      intro he
      rcases he with ⟨c,_,hs⟩ | ⟨_,hm⟩
      · have hm := h v (hs.subset (by simp))
        omega
      · have h₀ := h v hm
        omega
    have hmem (hv : 2 ≤ v) : v ∈ xs ++ [y] ↔ v = y := by
      have hno : ¬ v ∈ xs := fun he => by have := h v he; omega
      simp [hno]
    simp only [initial, List.mem_map, List.mem_range, Prod.mk.injEq]
    constructor
    · rintro ⟨i,hi,rfl,rfl⟩
      refine ⟨by omega,by omega,hov (by omega),?_⟩
      rw [hmem (by omega),beq_iff_eq]
    · rintro ⟨hv,hb,_,he⟩
      refine ⟨v-2,by omega,by omega,?_⟩
      have he' : b = true ↔ v = y := he.trans (hmem hv)
      have hEq : v - 2 + 2 = v := by omega
      rw [hEq]
      cases hb : b <;> simp_all

theorem initial_high_history {xs : List Nat} {r y : Nat}
    (h : Binary xs) (hz : ∃ tail, xs = 0 :: tail) (h₁ : 1 ∈ xs)
    (hy : 2 ≤ y) (hc : y ≤ r+1) :
    HighHistory (xs ++ [y]) y := by
  have hF := initial_frontier_correct h hy hc
  have hmark : (y,true) ∈ (initial r y).entries := by
    apply List.mem_map.mpr
    refine ⟨y-2, List.mem_range.mpr (by omega), ?_⟩
    have he : y - 2 + 2 = y := by omega
    simp [he]
  refine ⟨?_,?_,hy,((hF.available _ _).mp hmark).2.2.1⟩
  · obtain ⟨tail,he⟩ := hz
    exact ⟨tail ++ [y], by rw [he,List.cons_append]⟩
  · refine ⟨y,by omega,?_⟩
    change ([0,1] ++ [y]).Sublist (xs ++ [y])
    apply List.Sublist.append _ (List.Sublist.refl [y])
    obtain ⟨tail,rfl⟩ := hz
    apply List.Sublist.cons_cons
    have hmem : 1 ∈ tail := by simpa using h₁
    exact List.singleton_sublist.mpr hmem

theorem first_high_counts (n : Nat) {xs : List Nat} {r y : Nat}
    (h : Binary xs) (hz : ∃ tail, xs = 0 :: tail) (h₁ : 1 ∈ xs)
    (hy : 2 ≤ y) (hc : y ≤ r+1) :
    rawCount n (xs ++ [y]) y (r+2) = walks step n (bits (initial r y)) :=
  (walks_eq_rawCount n xs y (initial r y) (initial_frontier_correct h hy hc)
    (initial_high_history h hz h₁ hy hc)).symm


/-- The finite transfer computation, including the binary-only phase.
The arguments after remaining length are the most recent bit and the number
of ascents attained while binary. -/
def beforeFirstHigh : Nat → Nat → Nat → Nat
  | 0, _, _ => 1
  | n+1, old, r => beforeFirstHigh n 0 r
      + beforeFirstHigh n 1 (if old < 1 then r+1 else r) + row r n

theorem beforeFirstHigh_exact (n : Nat) (xs : List Nat) (old r : Nat)
    (hbin : Binary (xs ++ [old])) (hzero : ∃ tail, xs ++ [old] = 0 :: tail)
    (hone : r > 0 → 1 ∈ xs ++ [old]) :
    beforeFirstHigh n old r = rawCount n (xs ++ [old]) old (r+1) := by
  induction n generalizing xs old r with
  | zero => rfl
  | succ n ih =>
    let Y := xs ++ [old]
    have hb (a : Nat) (ha : a ≤ 1) : Binary (Y ++ [a]) := by
      intro v hv
      rcases List.mem_append.mp hv with he | he
      · exact hbin _ he
      · exact (List.mem_singleton.mp he).symm ▸ ha
    have hz (a : Nat) : ∃ tail, Y ++ [a] = 0 :: tail := by
      obtain ⟨tail,he⟩ := hzero
      exact ⟨tail ++ [a], by rw [show Y = 0 :: tail from he,List.cons_append]⟩
    have h0 := ih Y 0 r (hb 0 (by omega)) (hz 0)
      (fun hp => List.mem_append_left _ (hone hp))
    have h1 := ih Y 1 (if old < 1 then r+1 else r) (hb 1 (by omega)) (hz 1)
      (fun _ => List.mem_append_right _ (by simp))
    have hr : rawChoices Y (r+1) =
        0 :: 1 :: ((List.range r).map (fun j => j+2)) := by
      classical
      unfold rawChoices
      have hre : (List.range (r+1+1)).filter (fun v => @decide (¬ Blocked Y v) (Classical.propDecidable _)) = List.range (r+1+1) := by
        apply List.filter_eq_self.mpr
        intro v _
        exact @decide_eq_true (¬ Blocked Y v) (Classical.propDecidable _) (binary_unblocked (show Binary Y from hbin) v)
      rw [hre]
      have hh : r+1+1 = 2+r := by omega
      rw [hh, List.range_add (n:=2) (m:=r)]
      simp only [Nat.add_comm 2]
      rfl
    have hold : old ≤ 1 := hbin old (by simp)
    change beforeFirstHigh (n+1) old r = rawCount (n+1) Y old (r+1)
    rw [beforeFirstHigh,rawCount,hr]
    simp only [List.map_cons,List.sum_cons,Nat.not_lt_zero,ite_false,List.map_map]
    rw [h0,h1]
    have he : (if old < 1 then r+1 else r)+1 = if old < 1 then r+1+1 else r+1 := by
      split <;> rfl
    rw [he, Nat.add_assoc]
    congr 1
    congr 1
    unfold row
    congr 1
    apply List.map_congr_left
    intro j hj
    have hj' := List.mem_range.mp hj
    simp only [Function.comp_apply, ite_eq_left (show old < j+2 by omega)]
    exact (first_high_counts n hbin hzero (hone (by omega)) (by omega) (by omega)).symm

def compressedCount : Nat → Nat
  | 0 => 1
  | n+1 => beforeFirstHigh n 0 0

noncomputable def ascentAvoidanceCount : Nat → Nat
  | 0 => 1
  | n+1 => rawCount n [0] 0 1

/-- Exact coefficient algorithm for the original simultaneous avoidance class. -/
theorem compressedCount_exact (n : Nat) : compressedCount n = ascentAvoidanceCount n := by
  cases n with
  | zero => rfl
  | succ n =>
    exact beforeFirstHigh_exact n [] 0 0 (by simp [Binary]) ⟨[],rfl⟩ (by omega)


/-- The usual ascent-sequence bounds on each new letter, separated from
pattern avoidance. The initial zero has already been included in the history. -/
def AscentBounds : Nat → Nat → List Nat → Prop
  | _, _, [] => True
  | old, cap, v::vs => v ≤ cap ∧ AscentBounds v (if old < v then cap+1 else cap) vs

noncomputable def rawWords : Nat → List Nat → Nat → Nat → List (List Nat)
  | 0, _, _, _ => [[]]
  | n+1, xs, old, cap =>
      (rawChoices xs cap).flatMap (fun v =>
        (rawWords n (xs ++ [v]) v (if old < v then cap+1 else cap)).map (v :: ·))

theorem rawWords_length (n : Nat) (xs : List Nat) (old cap : Nat) :
    (rawWords n xs old cap).length = rawCount n xs old cap := by
  induction n generalizing xs old cap with
  | zero => rfl
  | succ n ih => simp [rawWords, rawCount, List.length_flatMap, ih]

theorem avoids_mono {xs ys : List Nat} (h : xs.Sublist ys) (ha : Avoids ys) : Avoids xs := by
  rintro ⟨a,b,c,hab,hbc,hm⟩
  exact ha ⟨a,b,c,hab,hbc,hm.imp (·.trans h) (·.trans h)⟩

theorem rawWords_mem (n : Nat) (xs ws : List Nat) (old cap : Nat) (ha : Avoids xs) :
    ws ∈ rawWords n xs old cap ↔ ws.length = n ∧ AscentBounds old cap ws ∧ Avoids (xs ++ ws) := by
  induction n generalizing xs ws old cap with
  | zero => cases ws <;> simp [rawWords, AscentBounds, ha]
  | succ n ih =>
    cases ws with
    | nil => simp [rawWords]
    | cons w ws =>
      simp only [rawWords, List.mem_flatMap, List.mem_map, List.cons.injEq, rawChoices_mem,
        List.length_cons, Nat.add_right_cancel_iff, AscentBounds]
      constructor
      · rintro ⟨v,⟨hc,hn⟩,ys,hy,rfl,rfl⟩
        have hat := (avoids_snoc_iff xs v).mpr ⟨ha,hn⟩
        obtain ⟨hl,hb,haa⟩ := (ih _ _ _ _ hat).mp hy
        exact ⟨hl,⟨hc,hb⟩,by simpa using haa⟩
      · rintro ⟨hl,⟨hc,hb⟩,haa⟩
        have hs : Avoids (xs ++ [w]) := avoids_mono
          (show (xs ++ [w]).Sublist (xs ++ w :: ws) from
            (List.Sublist.refl xs).append ((List.nil_sublist ws).cons_cons w)) haa
        exact ⟨w,⟨hc,((avoids_snoc_iff xs w).mp hs).2⟩,ws,
          (ih _ _ _ _ hs).mpr ⟨hl,hb,by simpa using haa⟩,rfl,rfl⟩

theorem nodup_prefixed_flatMap {vs : List Nat} {f : Nat → List (List Nat)}
    (hl : vs.Nodup) (hf : ∀ v, (f v).Nodup) :
    (vs.flatMap fun v => (f v).map (v :: ·)).Nodup := by
  induction vs with
  | nil => simp
  | cons v vs ih =>
    have ⟨hn,ht⟩ := List.nodup_cons.mp hl
    simp only [List.flatMap_cons, List.nodup_iff_pairwise_ne, List.pairwise_append]
    refine ⟨?_, List.nodup_iff_pairwise_ne.mp (ih ht), ?_⟩
    · apply List.pairwise_map.mpr
      exact (List.nodup_iff_pairwise_ne.mp (hf v)).imp (fun h he => h (List.cons.inj he).2)
    · intro a ha b hb he
      obtain ⟨a',_,rfl⟩ := List.mem_map.mp ha
      obtain ⟨w,hw,hb⟩ := List.mem_flatMap.mp hb
      obtain ⟨b',_,rfl⟩ := List.mem_map.mp hb
      exact hn ((List.cons.inj he).1.symm ▸ hw)

theorem rawWords_nodup (n : Nat) (xs : List Nat) (old cap : Nat) :
    (rawWords n xs old cap).Nodup := by
  induction n generalizing xs old cap with
  | zero => simp [rawWords]
  | succ n ih =>
    unfold rawWords
    apply nodup_prefixed_flatMap
    · exact List.nodup_range.sublist List.filter_sublist
    · intro x; exact ih _ _ _

theorem initial_zero_avoids : Avoids [0] := by
  rintro ⟨a,b,c,_,_,hm | hm⟩
  · have := hm.length_le; simp at this
  · have := hm.length_le; simp at this

/-- The computed coefficient is the length of a duplicate-free, exact
enumeration of every word of length n+1 beginning in zero. -/
theorem exact_enumeration (n : Nat) :
    let W := rawWords n [0] 0 1
    W.length = compressedCount (n+1) ∧ W.Nodup ∧
    ∀ tail, tail ∈ W ↔ tail.length = n ∧ AscentBounds 0 1 tail ∧ Avoids (0::tail) := by
  exact ⟨(rawWords_length ..).trans (compressedCount_exact (n+1)).symm,
    rawWords_nodup ..,fun tail => rawWords_mem _ _ _ _ _ initial_zero_avoids⟩


/-- Number of binary ascents after k changes, starting with zero. -/
def rises (k : Nat) : Nat := (k+1)/2

/-- Apply m binary transitions, summing the value of f over resulting
change counts. A transition either preserves k or increments it. -/
def iter (m : Nat) (f : Nat → Nat) (k : Nat) : Nat :=
  match m with
  | 0 => f k
  | n+1 => iter n f k + iter n f (k+1)

def beforeByChanges : Nat → Nat → Nat
  | 0, _ => 1
  | n+1, k => beforeByChanges n k + beforeByChanges n (k+1) + row (rises k) n

theorem before_changes (n k : Nat) :
    beforeFirstHigh n (k % 2) (rises k) = beforeByChanges n k := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    rw [beforeFirstHigh,beforeByChanges]
    by_cases he : k % 2 = 0
    · have he' : (k+1) % 2 = 1 := by omega
      have hr : rises (k+1) = rises k + 1 := by unfold rises; omega
      simp only [he,Nat.zero_lt_succ,ite_true]
      have h0 := ih k
      have h1 := ih (k+1)
      rw [he] at h0
      rw [he',hr] at h1
      rw [h0,h1]
    · have he₁ : k % 2 = 1 := by omega
      have he' : (k+1) % 2 = 0 := by omega
      have hr : rises (k+1) = rises k := by unfold rises; omega
      simp only [he₁,Nat.lt_irrefl,ite_false]
      have h0 := ih (k+1)
      have h1 := ih k
      rw [he',hr] at h0
      rw [he₁] at h1
      rw [h0,h1,Nat.add_comm (beforeByChanges n (k+1))]

theorem sum_map_add (l : List α) (f g : α → Nat) :
    (l.map (fun a => f a + g a)).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    omega

def contributions (n k : Nat) : Nat :=
  ((List.range n).map (fun m =>
    iter m (fun j => row (rises j) (n-1-m)) k)).sum

theorem contributions_succ (n k : Nat) :
    contributions (n+1) k =
      row (rises k) n + contributions n k + contributions n (k+1) := by
  simp only [contributions,List.range_succ_eq_map,List.map_cons,List.map_map,List.sum_cons,
    Nat.add_sub_cancel, Nat.sub_zero, iter]
  have hsub (m : Nat) : n-m-1 = n-1-m := by omega
  change row (rises k) n + ((List.range n).map (fun m => iter (m+1) (fun j => row (rises j) (n-(m+1))) k)).sum = _
  simp only [Nat.sub_add_eq,hsub,iter]
  rw [sum_map_add]
  omega

theorem before_changes_expansion (n k : Nat) :
    beforeByChanges n k = 2^n + contributions n k := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    rw [beforeByChanges,ih,ih,contributions_succ,Nat.pow_succ]
    omega

theorem exact_coefficient_by_changes (n : Nat) :
    ascentAvoidanceCount (n+1) = 2^n +
      ((List.range n).map (fun m =>
        iter m (fun j => row (rises j) (n-1-m)) 0)).sum := by
  rw [← compressedCount_exact]
  change beforeFirstHigh n 0 0 = 2^n + contributions n 0
  rw [← before_changes_expansion]
  exact before_changes n 0


def delta (j k : Nat) : Nat := if k = j then 1 else 0

/-- Binomial coefficients given by the binomial transform on a delta.
The following zero and Pascal identities identify this as the usual choose. -/
def choose (m j : Nat) : Nat := iter m (delta j) 0

theorem iter_add (m : Nat) (f g : Nat → Nat) (k : Nat) :
    iter m (fun i => f i + g i) k = iter m f k + iter m g k := by
  induction m generalizing k with
  | zero => rfl
  | succ m ih => simp only [iter,ih]; omega

theorem iter_mul (m : Nat) (f : Nat → Nat) (k a : Nat) :
    iter m (fun i => f i * a) k = iter m f k * a := by
  induction m generalizing k with
  | zero => rfl
  | succ m ih => simp [iter,ih,Nat.add_mul]

theorem iter_shift (m : Nat) (f : Nat → Nat) (k a : Nat) :
    iter m (fun i => f (i+a)) k = iter m f (k+a) := by
  induction m generalizing k with
  | zero => rfl
  | succ m ih => simp [iter,ih, show k+1+a = k+a+1 by omega]

theorem iter_ext_range (m k : Nat) (f g : Nat → Nat)
    (h : ∀ s, k ≤ s → s ≤ k+m → f s = g s) : iter m f k = iter m g k := by
  induction m generalizing k with
  | zero => exact h k (by omega) (by omega)
  | succ m ih =>
    simp only [iter]
    rw [ih k (fun _ _ _ => h _ (by omega) (by omega)),
      ih (k+1) (fun _ _ _ => h _ (by omega) (by omega))]

theorem choose_zero (j : Nat) : choose 0 j = delta j 0 := rfl

theorem choose_succ_zero (m : Nat) : choose (m+1) 0 = choose m 0 := by
  change choose m 0 + iter m (delta 0) 1 = choose m 0
  have h : iter m (delta 0) 1 = iter m (fun _ => 0) 1 :=
    iter_ext_range _ _ _ _ (fun s hs _ => by simp [delta,show s ≠ 0 by omega])
  rw [h]
  suffices hh : ∀ k, iter m (fun _ => 0) k = 0 by simp [hh]
  clear h
  induction m with
  | zero => intro _; rfl
  | succ m ih => intro _; simp [iter,ih]

theorem choose_pascal (m j : Nat) :
    choose (m+1) (j+1) = choose m (j+1) + choose m j := by
  change choose m (j+1) + iter m (delta (j+1)) (0+1) = _
  rw [← iter_shift]
  have hd : (fun i => delta (j+1) (i+1)) = delta j := by
    funext i
    simp [delta]
  rw [hd]
  rfl

theorem ascent_multiplicity (m r : Nat) :
    iter m (fun k => if rises k = r then 1 else 0) 0 = choose (m+1) (2*r) := by
  cases r with
  | zero =>
    have he : (fun k => if rises k = 0 then 1 else 0) = delta 0 := by
      funext k
      unfold rises delta
      have hh : (k+1)/2 = 0 ↔ k = 0 := by omega
      simp [hh]
    rw [he, Nat.mul_zero, choose_succ_zero]
    rfl
  | succ r =>
    let j := 2 * r + 1
    have hj : 2 * (r+1) = j+1 := by dsimp [j]; omega
    have he : (fun k => if rises k = r+1 then 1 else 0) =
        fun k => delta (j+1) k + delta j k := by
      funext k
      simp only [rises, delta]
      dsimp [j]
      by_cases h1 : (k+1)/2 = r+1 <;> by_cases h2 : k = 2*r+1+1 <;>
        by_cases h3 : k = 2*r+1 <;> simp [h1,h2,h3] <;> omega
    rw [he, iter_add, hj, choose_pascal]
    rfl

theorem sum_range_indicator (N j : Nat) (f : Nat → Nat) :
    ((List.range N).map (fun i => if i=j then f i else 0)).sum =
      if j<N then f j else 0 := by
  induction N with
  | zero => simp
  | succ N ih =>
    simp only [List.range_succ, List.map_append, List.map_cons, List.map_nil,
      List.sum_append,List.sum_cons,List.sum_nil,Nat.add_zero,ih]
    split <;> split <;> split <;> simp_all <;> omega

theorem iter_sum (m k : Nat) (l : List Nat) (f : Nat → Nat → Nat) :
    iter m (fun j => (l.map (fun i => f i j)).sum) k =
     (l.map (fun i => iter m (f i) k)).sum := by
  induction l with
  | nil =>
    simp only [List.map_nil,List.sum_nil]
    suffices hh : ∀ k, iter m (fun _ => 0) k = 0 by exact hh k
    induction m with
    | zero => intro _; rfl
    | succ m ih => intro _; simp [iter,ih]
  | cons a as ih =>
    simp only [List.map_cons,List.sum_cons]
    rw [iter_add,ih]

theorem iter_row_choose (m q : Nat) :
    iter m (fun j => row (rises j) q) 0 =
      ((List.range (m+1)).map (fun r => choose (m+1) (2*r) * row r q)).sum := by
  calc
    _ = iter m (fun j => ((List.range (m+1)).map
      (fun r => if r = rises j then row r q else 0)).sum) 0 := by
      apply iter_ext_range
      intro s _ hs
      rw [sum_range_indicator]
      have hr : rises s < m+1 := by unfold rises; omega
      simp [hr]
    _ = _ := by
      rw [iter_sum]
      apply congrArg List.sum
      apply List.map_congr_left
      intro r _
      have he : (fun j => if r = rises j then row r q else 0) =
          fun j => (if rises j = r then 1 else 0) * row r q := by
        funext j
        by_cases hr : rises j = r
        · simp [hr]
        · simp [hr,Ne.symm hr]
      rw [he,iter_mul,ascent_multiplicity]

/-- Coefficient form of the ordinary generating function. Here m counts
binary transitions after the initial zero, so the paper's binary-prefix
length is m+1. The inner row is the finite transfer-matrix row sum; r=0
contributes zero and can be left in the sum. -/
theorem ordinaryGenerating_coefficients (n : Nat) :
    ascentAvoidanceCount (n+1) = 2^n +
      ((List.range n).map (fun m =>
        ((List.range (m+1)).map (fun r =>
          choose (m+1) (2*r) * row r (n-1-m))).sum)).sum := by
  simp only [exact_coefficient_by_changes,iter_row_choose]


theorem erase_marks_shorter (l : List Bool) (h : l.any id = true) :
    (l.filter (! ·)).length < l.length := by
  induction l with
  | nil => simp at h
  | cons a as ih =>
    cases a
    · simp only [List.any_cons, id_eq, Bool.false_or] at h
      simpa using ih h
    · have he : (as.filter (! ·)).length ≤ as.length := List.filter_sublist.length_le
      simp
      omega

/-- Every row calculation stays inside the finite size bound used by the
transfer matrix in the paper. -/
theorem step_size_bound (L K : List Bool) (h : K ∈ step L) :
    K.length ≤ L.length := by
  unfold step at h
  obtain ⟨⟨l,a,r⟩,hm,rfl⟩ := List.mem_map.mp h
  rw [mem_cuts.mp hm]
  change (if l.any id then l.filter (! ·) ++ true :: r ++ [false] else l ++ true :: r).length ≤ (l ++ a :: r).length
  split
  · rename_i he
    have hh := erase_marks_shorter l he
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega
  · simp

end SimultaneousPatterns

#print axioms SimultaneousPatterns.exact_enumeration
#print axioms SimultaneousPatterns.ordinaryGenerating_coefficients
