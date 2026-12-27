import DualCritical

set_option autoImplicit false
namespace ParityOrientation
namespace Insertion

abbrev Slot := Bool × Fin 3

variable {V : Type}

def flip (z : Slot) : Slot := (!z.1,z.2)
def removed (side : V → Option Slot) (v u : V) : Bool :=
  match side v with
  | none => false
  | some z => side u == some (flip z)

def internal (z w : Slot) : Bool :=
  ((z.1 == w.1) && !(z.2 == w.2)) || (!(z.1 == w.1) && (z.2 == w.2))

/-- Replace each A-to-B edge in one row by A-X-Y-B, and add both new
triangles. A vertex has side label only if it is in column A or B. -/
def stretched (adj : V → V → Bool) (side : V → Option Slot) :
    Sum V Slot → Sum V Slot → Bool
  | .inl v, .inl u => adj v u && !removed side v u
  | .inl v, .inr z => side v == some z
  | .inr z, .inl v => side v == some z
  | .inr z, .inr w => internal z w

def block : List Slot :=
  [(false,0),(true,0),(true,1),(false,1),(false,2),(true,2)]

def extendPattern (p : V → Bool) : Sum V Slot → Bool
  | .inl v => p v
  | .inr _ => true

def Avoid (side : V → Option Slot) (b : Bool) (l : List V) : Prop :=
  ∀ v ∈ l, ∀ r : Fin 3, side v ≠ some (b,r)

def BeforeCounts (side : V → Option Slot) (l : List V) : Prop :=
  ∀ z : Slot, l.countP (fun v => side v == some z) = if z.1 then 0 else 1

theorem count_block (z : Slot) :
    block.countP (fun w => z == w) = 1 := by
  obtain ⟨b,r⟩ := z
  have hr : r = 0 ∨ r = 1 ∨ r = 2 := by omega
  rcases hr with rfl | rfl | rfl <;> cases b <;> decide +kernel

theorem count_none_or_block (q : Option Slot) :
    block.countP (fun w => q == some w) = if q.isSome then 1 else 0 := by
  cases q with
  | none => decide +kernel
  | some z => exact count_block z

theorem decompose_counts (a b : V → Bool) (l : List V)
    (h : ∀ v ∈ l, b v = true → a v = true) :
    l.countP (fun v => a v && !b v) + l.countP b = l.countP a := by
  induction l with
  | nil => rfl
  | cons v l ih =>
    have ht := ih (fun x hx => h x (by simp [hx]))
    have hh := h v (by simp)
    cases ha : a v <;> cases hb : b v <;> simp [ha, hb] at hh ⊢ <;> omega

theorem removed_of_avoid {side : V → Option Slot} {v u : V} {s : Bool}
    (hv : ∀ r : Fin 3, side v ≠ some (s,r))
    (hu : ∀ r : Fin 3, side u ≠ some (s,r)) :
    removed side v u = false := by
  generalize h : side v = q
  cases q with
  | none => simp [removed, h]
  | some z =>
    obtain ⟨b,r⟩ := z
    have he : b = !s := by cases b <;> cases s <;> simp_all
    have hf : flip (b,r) = (s,r) := by simp [flip, he]
    simp [removed, h, hf, hu]

theorem count_removed_of_avoid {side : V → Option Slot} {v : V} {l : List V} {s : Bool}
    (hv : ∀ r : Fin 3, side v ≠ some (s,r)) (hl : Avoid side s l) :
    l.countP (removed side v) = 0 :=
  List.countP_eq_zero.mpr fun u hu => by simp [removed_of_avoid hv (hl u hu)]

theorem count_removed_early_of_late {side : V → Option Slot} {v : V} {early : List V}
    (hv : ∀ r : Fin 3, side v ≠ some (false,r)) (he : BeforeCounts side early) :
    early.countP (removed side v) = if (side v).isSome then 1 else 0 := by
  generalize h : side v = q
  cases q with
  | none => simp [removed, h]
  | some z =>
    obtain ⟨b,r⟩ := z
    have hb : b = true := by cases b <;> simp_all
    have hfun : removed side v = (fun u => side u == some (false,r)) := by
      funext u
      unfold removed
      rw [h]
      simp [flip, hb]
    rw [hfun]
    exact he (false,r)

theorem legal_split {A : Type} {adj : A → A → Bool} {p : A → Bool}
    {prev l r : List A} :
    Legal adj p prev (l ++ r) ↔
      Legal adj p prev l ∧ Legal adj p (l.reverse ++ prev) r := by
  induction l generalizing prev with
  | nil => simp [Legal]
  | cons a l ih => simp [Legal, ih, List.reverse_cons, List.append_assoc, and_assoc]

theorem early_preserved (adj : V → V → Bool) (side : V → Option Slot) (p : V → Bool)
    {prev l : List V} (hcut : ∀ v u, removed side v u = true → adj v u = true)
    (hp : Avoid side true prev) (hl : Avoid side true l) (h : Legal adj p prev l) :
    Legal (stretched adj side) (extendPattern p) (prev.map Sum.inl) (l.map Sum.inl) := by
  induction l generalizing prev with
  | nil => trivial
  | cons v l ih =>
    have hv : ∀ r : Fin 3, side v ≠ some (true,r) := hl v (by simp)
    have hcnt := decompose_counts (adj v) (removed side v) prev (fun u _ => hcut v u)
    rw [count_removed_of_avoid hv hp, Nat.add_zero] at hcnt
    refine ⟨?_, ih (prev := v::prev) ?_ (fun u hu => hl u (by simp [hu])) h.2⟩
    · simpa [List.countP_map, Function.comp_def, stretched, extendPattern, hcnt] using h.1
    · intro u hu
      rcases List.mem_cons.mp hu with he | he
      · subst u
        exact hv
      · exact hp u he

def newPart : List (Sum V Slot) := block.map Sum.inr

theorem late_preserved (adj : V → V → Bool) (side : V → Option Slot) (p : V → Bool)
    {early prev l : List V} (hcut : ∀ v u, removed side v u = true → adj v u = true)
    (he : BeforeCounts side early) (hp : Avoid side false prev) (hl : Avoid side false l)
    (h : Legal adj p (prev ++ early.reverse) l) :
    Legal (stretched adj side) (extendPattern p)
      (prev.map Sum.inl ++ newPart.reverse ++ early.reverse.map Sum.inl)
      (l.map Sum.inl) := by
  induction l generalizing prev with
  | nil => trivial
  | cons v l ih =>
    have hv : ∀ r : Fin 3, side v ≠ some (false,r) := hl v (by simp)
    have hzero := count_removed_of_avoid hv hp
    have hgone := count_removed_early_of_late hv he
    have hc1 := decompose_counts (adj v) (removed side v) prev (fun u _ => hcut v u)
    have hc2 := decompose_counts (adj v) (removed side v) early (fun u _ => hcut v u)
    rw [hzero, Nat.add_zero] at hc1
    rw [hgone] at hc2
    have hcount :
        (prev.map Sum.inl ++ (newPart (V := V)).reverse ++ early.reverse.map Sum.inl).countP
          (stretched adj side (.inl v)) = (prev ++ early.reverse).countP (adj v) := by
      simp only [List.countP_append, List.countP_map, Function.comp_def, stretched,
        newPart, List.countP_reverse, count_none_or_block]
      omega
    refine ⟨?_, ih (prev := v::prev) ?_ (fun u hu => hl u (by simp [hu])) h.2⟩
    · simpa only [hcount, extendPattern] using h.1
    · intro u hu
      rcases List.mem_cons.mp hu with hh | hh
      · subst u; exact hv
      · exact hp u hh

theorem block_legal (adj : V → V → Bool) (side : V → Option Slot) (p : V → Bool)
    {early : List V} (he : BeforeCounts side early) :
    Legal (stretched adj side) (extendPattern p) (early.reverse.map Sum.inl) newPart := by
  simp only [newPart, block, List.map_cons, List.map_nil, Legal, List.countP_cons,
    List.countP_map, Function.comp_def, List.countP_reverse, stretched, extendPattern]
  rw [he (false,0), he (true,0), he (true,1), he (false,1), he (false,2), he (true,2)]
  simp [internal]

/-- Inserting X₀,Y₀,Y₁,X₁,X₂,Y₂ between the early and late blocks
preserves all old parities and yields odd indegree at all six new vertices. -/
theorem insert_two_columns (adj : V → V → Bool) (side : V → Option Slot) (p : V → Bool)
    {early late : List V}
    (hcut : ∀ v u, removed side v u = true → adj v u = true)
    (hA : Avoid side false late) (hB : Avoid side true early) (he : BeforeCounts side early)
    (h : Legal adj p [] (early ++ late)) :
    Legal (stretched adj side) (extendPattern p) []
      (early.map Sum.inl ++ newPart ++ late.map Sum.inl) := by
  obtain ⟨h₁,h₂⟩ := legal_split.mp h
  have hb := block_legal adj side p he
  have ht := late_preserved (prev := []) adj side p hcut he (by simp [Avoid]) hA (by simpa using h₂)
  rw [List.append_assoc, legal_split]
  refine ⟨early_preserved adj side p hcut (by simp [Avoid]) hB h₁, ?_⟩
  rw [legal_split]
  simp only [List.append_nil, ← List.map_reverse]
  exact ⟨hb, ht⟩

#print axioms insert_two_columns
end Insertion
end ParityOrientation
