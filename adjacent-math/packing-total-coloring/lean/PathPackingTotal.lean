import Std

namespace PathPackingTotal

abbrev Elem (n : Nat) := Fin (n+1) ⊕ Fin n

def idx (x : Elem n) : Fin (2*n+1) :=
  match x with
  | .inl v => ⟨2*v.val, by omega⟩
  | .inr e => ⟨2*e.val+1, by omega⟩

def unidx (p : Fin (2*n+1)) : Elem n :=
  if hp : p.val % 2 = 0 then .inl ⟨p.val / 2, by omega⟩
  else .inr ⟨p.val / 2, by omega⟩

@[simp] theorem idx_unidx (p : Fin (2*n+1)) : idx (unidx p) = p := by
  unfold unidx
  split <;> apply Fin.ext <;> simp only [idx] <;> omega

@[simp] theorem unidx_idx (x : Elem n) : unidx (idx x) = x := by
  cases x with
  | inl x =>
    have h : (idx (.inl x : Elem n)).val % 2 = 0 := by simp only [idx]; omega
    unfold unidx
    rw [dite_eq_left h, Sum.inl.injEq]
    apply Fin.ext
    simp only [idx]
    omega
  | inr x =>
    have h : (idx (.inr x : Elem n)).val % 2 ≠ 0 := by simp only [idx]; omega
    unfold unidx
    rw [dite_eq_right h, Sum.inr.injEq]
    apply Fin.ext
    simp only [idx]
    omega

/-- Actual adjacency in the total graph of the path with n edges:
adjacent underlying vertices, incident vertex/edge, or edges sharing a vertex. -/
def Adj : Elem n → Elem n → Prop
  | .inl a, .inl b => a.val+1 = b.val ∨ b.val+1 = a.val
  | .inl a, .inr b => a.val = b.val ∨ a.val = b.val+1
  | .inr a, .inl b => b.val = a.val ∨ b.val = a.val+1
  | .inr a, .inr b => a.val+1 = b.val ∨ b.val+1 = a.val

theorem adj_iff (a b : Elem n) :
    Adj a b ↔ (idx a).val ≠ (idx b).val ∧
      (idx a).val ≤ (idx b).val+2 ∧ (idx b).val ≤ (idx a).val+2 := by
  cases a <;> cases b <;> simp only [Adj, idx] <;> omega

inductive Walk : Elem n → Elem n → Nat → Prop
  | nil : Walk x x 0
  | cons : Adj x y → Walk y z l → Walk x z (l+1)

theorem walk_bounds {a b : Elem n} {l : Nat} (w : Walk a b l) :
    (idx a).val ≤ (idx b).val + 2*l ∧ (idx b).val ≤ (idx a).val + 2*l := by
  induction w with
  | nil => simp
  | cons h _ ih =>
    have hs := (adj_iff _ _).mp h
    omega

theorem interval_walk (p q : Fin (2*n+1)) (h : p.val ≤ q.val) :
    Walk (unidx p) (unidx q) ((q.val-p.val+1)/2) := by
  by_cases h₀ : p.val = q.val
  · have hEq : p = q := Fin.ext h₀
    subst q
    simpa using (Walk.nil : Walk (unidx p) (unidx p) 0)
  · let j : Fin (2*n+1) := ⟨min (p.val+2) q.val, by omega⟩
    have hj : Adj (unidx p) (unidx j) := by
      rw [adj_iff, idx_unidx, idx_unidx]
      change p.val ≠ min (p.val+2) q.val ∧ _ ≤ min (p.val+2) q.val+2 ∧
        min (p.val+2) q.val ≤ _
      omega
    have hjq : j.val ≤ q.val := by dsimp [j]; omega
    have hlen : (q.val-j.val+1)/2+1 = (q.val-p.val+1)/2 := by dsimp [j]; omega
    rw [← hlen]
    exact Walk.cons hj (interval_walk j q hjq)
termination_by q.val-p.val
decreasing_by omega

/-- Packing constraint expressed by walks: no two distinct same-color
elements are connected by a walk of length at most the color. -/
def Packing (k : Nat) (c : Elem n → Nat) : Prop :=
  (∀ a, 0 < c a ∧ c a ≤ k) ∧
    ∀ a b l, a ≠ b → c a = c b → Walk a b l → c a < l

def Colorable (n k : Nat) : Prop := ∃ c : Elem n → Nat, Packing k c

/-- The ordered total graph interval formulation. -/
def GapPacking (k : Nat) (c : Fin m → Nat) : Prop :=
  (∀ a, 0 < c a ∧ c a ≤ k) ∧
    ∀ a b, a.val < b.val → c a = c b → 2*c a+1 ≤ b.val-a.val

theorem colorable_iff (n k : Nat) :
    Colorable n k ↔ ∃ c : Fin (2*n+1) → Nat, GapPacking k c := by
  constructor
  · rintro ⟨c, hc, hw⟩
    refine ⟨fun a => c (unidx a), fun a => hc _, ?_⟩
    intro a b hab heq
    have hne : unidx a ≠ unidx b := by
      intro he
      have := congrArg idx he
      simp only [idx_unidx] at this
      have := congrArg Fin.val this
      omega
    have hh := hw _ _ _ hne heq (interval_walk a b (Nat.le_of_lt hab))
    change 2*c (unidx a)+1 ≤ b.val-a.val
    omega
  · rintro ⟨c, hc, hg⟩
    refine ⟨fun a => c (idx a), fun a => hc _, ?_⟩
    intro a b l hab heq hw
    change c (idx a) = c (idx b) at heq
    have hh := walk_bounds hw
    have hne : (idx a).val ≠ (idx b).val := by
      intro he
      have := congrArg unidx (Fin.ext he : idx a = idx b)
      simp only [unidx_idx] at this
      exact hab this
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · have := hg (idx a) (idx b) h heq
      change c (idx a) < l
      omega
    · have hh' := hg (idx b) (idx a) h heq.symm
      change c (idx a) < l
      omega

end PathPackingTotal

namespace PathPackingTotal

/-- Newest symbols occur first. A color can be used iff it is absent
from the preceding 2c positions. This represents the same cooldown search,
using a list rather than a memoized state. -/
def search : Nat → List Nat → Bool
  | 0, _ => true
  | n+1, h => [1,2,3,4,5,6,7].any (fun c => !((h.take (2*c)).contains c) && search n (c::h))

def history (c : Nat → Nat) : Nat → List Nat
  | 0 => []
  | n+1 => c n :: history c n

@[simp] theorem history_length (c : Nat → Nat) (n : Nat) : (history c n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [history, List.length_cons, ih]

theorem history_get (c : Nat → Nat) (n i : Nat) (hi : i < (history c n).length) :
    (history c n)[i] = c (n-1-i) := by
  induction n generalizing i with
  | zero => simp at hi
  | succ n ih =>
    cases i with
    | zero => simp [history]
    | succ i =>
      have hhi : i < (history c n).length := by simp at hi ⊢; omega
      rw [show (history c (n+1))[i+1] = (history c n)[i] by simp [history],
        ih i hhi]
      congr 1
      omega

theorem search_complete (c : Nat → Nat) (m : Nat)
    (bounds : ∀ i < m, 0 < c i ∧ c i ≤ 7)
    (gaps : ∀ i j, i < j → j < m → c i = c j → 2*c j+1 ≤ j-i)
    (l n : Nat) (h : n+l ≤ m) : search l (history c n) = true := by
  induction l generalizing n with
  | zero => rfl
  | succ l ih =>
    have hn : n < m := by omega
    have hb := bounds n hn
    unfold search
    apply List.any_eq_true.mpr
    refine ⟨c n, ?_, Bool.and_eq_true_iff.mpr ⟨?_,ih (n+1) (by omega)⟩⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false]
      omega
    · rw [Bool.not_eq_true']
      apply Bool.eq_false_iff.mpr
      intro he
      obtain ⟨j,hj,hjv⟩ := List.getElem_of_mem (List.contains_iff_mem.mp he)
      have hlen := hj
      rw [List.length_take, history_length] at hlen
      have hjn : j < (history c n).length := by simp; omega
      rw [List.getElem_take, history_get c n j hjn] at hjv
      have := gaps (n-1-j) n (by omega) hn hjv
      omega

structure Timers where
  f1 : Nat
  f2 : Nat
  f3 : Nat
  f4 : Nat
  f5 : Nat
  f6 : Nat
  f7 : Nat

def histRemaining (c : Nat) : Nat → List Nat → Nat
  | _, [] => 0
  | n, x::h => if c == x then n else histRemaining c (n-1) h

theorem histRemaining_zero (c : Nat) (h : List Nat) : histRemaining c 0 h = 0 := by
  induction h with
  | nil => rfl
  | cons x h ih => simp [histRemaining, ih]

theorem histRemaining_pred (c n : Nat) (h : List Nat) :
    histRemaining c (n-1) h = histRemaining c n h - 1 := by
  induction h generalizing n with
  | nil => rfl
  | cons x h ih => simp only [histRemaining]; split <;> simp_all

theorem histRemaining_beq (c n : Nat) (h : List Nat) :
    (histRemaining c n h == 0) = !((h.take n).contains c) := by
  induction n generalizing h with
  | zero => simp [histRemaining_zero]
  | succ n ih =>
    cases h with
    | nil => simp [histRemaining]
    | cons x h =>
      simp only [histRemaining, List.take_succ_cons, List.contains_cons, Nat.add_sub_cancel]
      cases hh : c == x <;> simp_all

def Timers.dec (s : Timers) : Timers := ⟨s.f1-1, s.f2-1, s.f3-1, s.f4-1, s.f5-1, s.f6-1, s.f7-1⟩

def Timers.ofHist (h : List Nat) : Timers :=
  ⟨histRemaining 1 2 h, histRemaining 2 4 h, histRemaining 3 6 h, histRemaining 4 8 h, histRemaining 5 10 h, histRemaining 6 12 h, histRemaining 7 14 h⟩

theorem histRemaining_cons_1 (h : List Nat) :
    Timers.ofHist (1::h) = { (Timers.ofHist h).dec with f1 := 2 } := by
  simp [Timers.ofHist, Timers.dec, histRemaining, ← histRemaining_pred]

theorem histRemaining_cons_2 (h : List Nat) :
    Timers.ofHist (2::h) = { (Timers.ofHist h).dec with f2 := 4 } := by
  simp [Timers.ofHist, Timers.dec, histRemaining, ← histRemaining_pred]

theorem histRemaining_cons_3 (h : List Nat) :
    Timers.ofHist (3::h) = { (Timers.ofHist h).dec with f3 := 6 } := by
  simp [Timers.ofHist, Timers.dec, histRemaining, ← histRemaining_pred]

theorem histRemaining_cons_4 (h : List Nat) :
    Timers.ofHist (4::h) = { (Timers.ofHist h).dec with f4 := 8 } := by
  simp [Timers.ofHist, Timers.dec, histRemaining, ← histRemaining_pred]

theorem histRemaining_cons_5 (h : List Nat) :
    Timers.ofHist (5::h) = { (Timers.ofHist h).dec with f5 := 10 } := by
  simp [Timers.ofHist, Timers.dec, histRemaining, ← histRemaining_pred]

theorem histRemaining_cons_6 (h : List Nat) :
    Timers.ofHist (6::h) = { (Timers.ofHist h).dec with f6 := 12 } := by
  simp [Timers.ofHist, Timers.dec, histRemaining, ← histRemaining_pred]

theorem histRemaining_cons_7 (h : List Nat) :
    Timers.ofHist (7::h) = { (Timers.ofHist h).dec with f7 := 14 } := by
  simp [Timers.ofHist, Timers.dec, histRemaining, ← histRemaining_pred]

def timerSearch : Nat → Timers → Bool
  | 0, _ => true
  | n+1, s =>
    let t := s.dec
    ((s.f1 == 0) && timerSearch n { t with f1 := 2 }) ||
    ((s.f2 == 0) && timerSearch n { t with f2 := 4 }) ||
    ((s.f3 == 0) && timerSearch n { t with f3 := 6 }) ||
    ((s.f4 == 0) && timerSearch n { t with f4 := 8 }) ||
    ((s.f5 == 0) && timerSearch n { t with f5 := 10 }) ||
    ((s.f6 == 0) && timerSearch n { t with f6 := 12 }) ||
    ((s.f7 == 0) && timerSearch n { t with f7 := 14 })

theorem timer_eq_search (n : Nat) (h : List Nat) :
    timerSearch n (Timers.ofHist h) = search n h := by
  induction n generalizing h with
  | zero => rfl
  | succ n ih =>
    simp only [timerSearch, search, List.any_cons, List.any_nil, Bool.or_false, Bool.or_assoc,
      ← histRemaining_cons_1, ← histRemaining_cons_2, ← histRemaining_cons_3, ← histRemaining_cons_4, ← histRemaining_cons_5, ← histRemaining_cons_6, ← histRemaining_cons_7, ih]
    simp only [Timers.ofHist, histRemaining_beq]

/-- One period from the repository's explicit length-54 excursion. -/
def periodWord : List Nat :=
  [5,7,1,2,3,4,1,6,2,1,8,3,1,2,4,1,5,7,1,3,2,1,6,4,1,2,3,
    1,8,5,1,2,4,1,3,6,1,2,7,1,5,4,2,1,3,8,1,2,6,1,4,3,2,1]

def period (a : Fin 54) : Nat := periodWord.get ⟨a.val, a.isLt⟩

theorem period_bounds : ∀ a : Fin 54, 0 < period a ∧ period a ≤ 8 := by decide +kernel

/-- A finite wrap-around check sufficient for validity on all intervals. -/
theorem period_local :
    ∀ (a : Fin 54) (j : Fin 17), 0 < j.val →
      j.val ≤ 2*period a →
      period ⟨(a.val+j.val)%54, Nat.mod_lt _ (by decide)⟩ ≠ period a := by
  decide +kernel

theorem gap_eight (m : Nat) : ∃ c : Fin m → Nat, GapPacking 8 c := by
  let c (i : Fin m) := period ⟨i.val%54, Nat.mod_lt _ (by decide)⟩
  refine ⟨c, fun a => period_bounds _, ?_⟩
  intro a b hab he
  apply Classical.byContradiction
  intro hh
  let j : Fin 17 := ⟨b.val-a.val, by
    have := (period_bounds ⟨a.val%54,Nat.mod_lt _ (by decide)⟩).2
    change c a ≤ 8 at this
    omega⟩
  have hj1 : 0 < j.val := by dsimp [j]; omega
  have hj2 : j.val ≤ 2*period ⟨a.val%54, Nat.mod_lt _ (by decide)⟩ := by
    change b.val-a.val ≤ 2*c a
    omega
  have hmod : (a.val%54 + j.val)%54 = b.val%54 := by
    dsimp [j]
    rw [Nat.mod_add_mod]
    congr 1
    omega
  have hfin : (⟨(a.val%54+j.val)%54, Nat.mod_lt _ (by decide)⟩ : Fin 54) =
      ⟨b.val%54, Nat.mod_lt _ (by decide)⟩ := Fin.ext hmod
  have hp := period_local ⟨a.val%54,Nat.mod_lt _ (by decide)⟩ j hj1 hj2
  rw [hfin] at hp
  exact hp he.symm

end PathPackingTotal

namespace PathPackingTotal

set_option maxRecDepth 16384
set_option maxHeartbeats 0
private theorem no_1_2 : search 25 [2,1] = false := by
  rw [← timer_eq_search]
  decide +kernel
private theorem no_1_3 : search 25 [3,1] = false := by
  rw [← timer_eq_search]
  decide +kernel
private theorem no_1_4 : search 25 [4,1] = false := by
  rw [← timer_eq_search]
  decide +kernel
private theorem no_1_5 : search 25 [5,1] = false := by
  rw [← timer_eq_search]
  decide +kernel
private theorem no_1_6 : search 25 [6,1] = false := by
  rw [← timer_eq_search]
  decide +kernel
private theorem no_1_7 : search 25 [7,1] = false := by
  rw [← timer_eq_search]
  decide +kernel
private theorem no_2_1 : search 25 [1,2] = false := by
  rw [← timer_eq_search]
  decide +kernel
private theorem no_2_3 : search 25 [3,2] = false := by
  rw [← timer_eq_search]
  decide +kernel
private theorem no_2_4 : search 25 [4,2] = false := by
  rw [← timer_eq_search]
  decide +kernel
private theorem no_2_5 : search 25 [5,2] = false := by
  rw [← timer_eq_search]
  decide +kernel
private theorem no_2_6 : search 25 [6,2] = false := by
  rw [← timer_eq_search]
  decide +kernel
private theorem no_2_7 : search 25 [7,2] = false := by
  rw [← timer_eq_search]
  decide +kernel
private theorem no_3_1 : search 25 [1,3] = false := by
  rw [← timer_eq_search]
  decide +kernel
private theorem no_3_2 : search 25 [2,3] = false := by
  rw [← timer_eq_search]
  decide +kernel
private theorem no_3_4 : search 25 [4,3] = false := by
  rw [← timer_eq_search]
  decide +kernel
private theorem no_3_5 : search 25 [5,3] = false := by
  rw [← timer_eq_search]
  decide +kernel
private theorem no_3_6 : search 25 [6,3] = false := by
  rw [← timer_eq_search]
  decide +kernel
private theorem no_3_7 : search 25 [7,3] = false := by
  rw [← timer_eq_search]
  decide +kernel
private theorem no_4_1 : search 25 [1,4] = false := by
  rw [← timer_eq_search]
  decide +kernel
private theorem no_4_2 : search 25 [2,4] = false := by
  rw [← timer_eq_search]
  decide +kernel
private theorem no_4_3 : search 25 [3,4] = false := by
  rw [← timer_eq_search]
  decide +kernel
private theorem no_4_5 : search 25 [5,4] = false := by
  rw [← timer_eq_search]
  decide +kernel
private theorem no_4_6 : search 25 [6,4] = false := by
  rw [← timer_eq_search]
  decide +kernel
private theorem no_4_7 : search 25 [7,4] = false := by
  rw [← timer_eq_search]
  decide +kernel
private theorem no_5_1 : search 25 [1,5] = false := by
  rw [← timer_eq_search]
  decide +kernel
private theorem no_5_2 : search 25 [2,5] = false := by
  rw [← timer_eq_search]
  decide +kernel
private theorem no_5_3 : search 25 [3,5] = false := by
  rw [← timer_eq_search]
  decide +kernel
private theorem no_5_4 : search 25 [4,5] = false := by
  rw [← timer_eq_search]
  decide +kernel
private theorem no_5_6 : search 25 [6,5] = false := by
  rw [← timer_eq_search]
  decide +kernel
private theorem no_5_7 : search 25 [7,5] = false := by
  rw [← timer_eq_search]
  decide +kernel
private theorem no_6_1 : search 25 [1,6] = false := by
  rw [← timer_eq_search]
  decide +kernel
private theorem no_6_2 : search 25 [2,6] = false := by
  rw [← timer_eq_search]
  decide +kernel
private theorem no_6_3 : search 25 [3,6] = false := by
  rw [← timer_eq_search]
  decide +kernel
private theorem no_6_4 : search 25 [4,6] = false := by
  rw [← timer_eq_search]
  decide +kernel
private theorem no_6_5 : search 25 [5,6] = false := by
  rw [← timer_eq_search]
  decide +kernel
private theorem no_6_7 : search 25 [7,6] = false := by
  rw [← timer_eq_search]
  decide +kernel
private theorem no_7_1 : search 25 [1,7] = false := by
  rw [← timer_eq_search]
  decide +kernel
private theorem no_7_2 : search 25 [2,7] = false := by
  rw [← timer_eq_search]
  decide +kernel
private theorem no_7_3 : search 25 [3,7] = false := by
  rw [← timer_eq_search]
  decide +kernel
private theorem no_7_4 : search 25 [4,7] = false := by
  rw [← timer_eq_search]
  decide +kernel
private theorem no_7_5 : search 25 [5,7] = false := by
  rw [← timer_eq_search]
  decide +kernel
private theorem no_7_6 : search 25 [6,7] = false := by
  rw [← timer_eq_search]
  decide +kernel
private theorem no_1 : search 26 [1] = false := by
  rw [search]
  simp [no_1_2, no_1_3, no_1_4, no_1_5, no_1_6, no_1_7]
private theorem no_2 : search 26 [2] = false := by
  rw [search]
  simp [no_2_1, no_2_3, no_2_4, no_2_5, no_2_6, no_2_7]
private theorem no_3 : search 26 [3] = false := by
  rw [search]
  simp [no_3_1, no_3_2, no_3_4, no_3_5, no_3_6, no_3_7]
private theorem no_4 : search 26 [4] = false := by
  rw [search]
  simp [no_4_1, no_4_2, no_4_3, no_4_5, no_4_6, no_4_7]
private theorem no_5 : search 26 [5] = false := by
  rw [search]
  simp [no_5_1, no_5_2, no_5_3, no_5_4, no_5_6, no_5_7]
private theorem no_6 : search 26 [6] = false := by
  rw [search]
  simp [no_6_1, no_6_2, no_6_3, no_6_4, no_6_5, no_6_7]
private theorem no_7 : search 26 [7] = false := by
  rw [search]
  simp [no_7_1, no_7_2, no_7_3, no_7_4, no_7_5, no_7_6]
theorem search27_impossible : search 27 [] = false := by
  rw [search]
  simp [no_1,no_2,no_3,no_4,no_5,no_6,no_7]
set_option maxHeartbeats 200000
set_option maxRecDepth 1000

theorem not_gap_seven {m : Nat} (hm : 27 ≤ m) (c : Fin m → Nat) :
    ¬ GapPacking 7 c := by
  rintro ⟨hb, hg⟩
  let d (i : Nat) : Nat := if hi : i < m then c ⟨i,hi⟩ else 0
  have hdb : ∀ i < m, 0 < d i ∧ d i ≤ 7 := by
    intro i hi
    simpa only [d, dite_eq_left hi] using hb ⟨i,hi⟩
  have hdg : ∀ i j, i < j → j < m → d i = d j → 2*d j+1 ≤ j-i := by
    intro i j hi hj he
    have him : i < m := by omega
    simp only [d, dite_eq_left him, dite_eq_left hj] at he ⊢
    have h₁ := hg ⟨i,him⟩ ⟨j,hj⟩ hi he
    change 2*c ⟨i,him⟩+1 ≤ j-i at h₁
    simpa only [he] using h₁
  have hyes := search_complete d m hdb hdg 27 0 (by omega)
  change search 27 [] = true at hyes
  exact Bool.noConfusion (search27_impossible.symm.trans hyes)

def word26 : List Nat :=
  [2,1,3,4,1,2,6,5,1,3,2,1,4,7,1,2,3,1,5,6,2,1,4,3,1,2]

def shortWord (i : Fin 26) : Nat := word26.get ⟨i.val,i.isLt⟩

theorem short_bounds : ∀ i : Fin 26, 0 < shortWord i ∧ shortWord i ≤ 7 := by decide +kernel

theorem short_gaps : ∀ i j : Fin 26, i.val < j.val → shortWord i = shortWord j →
    2*shortWord i+1 ≤ j.val-i.val := by decide +kernel

theorem gap_seven_short {m : Nat} (hm : m ≤ 26) :
    ∃ c : Fin m → Nat, GapPacking 7 c := by
  let lift (i : Fin m) : Fin 26 := ⟨i.val, Nat.lt_of_lt_of_le i.isLt hm⟩
  exact ⟨shortWord ∘ lift, fun i => short_bounds (lift i),
    fun a b h he => short_gaps (lift a) (lift b) h he⟩

theorem colorable_eight (n : Nat) : Colorable n 8 :=
  (colorable_iff n 8).mpr (gap_eight (2*n+1))

theorem colorable_seven_iff (n : Nat) : Colorable n 7 ↔ n < 13 := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro h'
    obtain ⟨c,hc⟩ := (colorable_iff n 7).mp h
    exact not_gap_seven (by omega) c hc
  · intro h
    exact (colorable_iff n 7).mpr (gap_seven_short (by omega))

/-- A path with n edges has n+1 vertices. At 14 or more vertices, the
packing total chromatic number is exactly eight. -/
theorem paths_from_fourteen (n : Nat) (hn : 14 ≤ n+1) :
    Colorable n 8 ∧ ∀ k, k < 8 → ¬ Colorable n k := by
  refine ⟨colorable_eight n, ?_⟩
  intro k hk hc
  obtain ⟨c,hc,hw⟩ := hc
  have hh : Colorable n 7 := ⟨c, fun a => ⟨(hc a).1, by have := (hc a).2; omega⟩, hw⟩
  have hlt := (colorable_seven_iff n).mp hh
  omega

#print axioms colorable_iff
#print axioms paths_from_fourteen


def searchSmall (k : Nat) : Nat → List Nat → Bool
  | 0, _ => true
  | n+1, h => (List.range' 1 k).any (fun c => !((h.take (2*c)).contains c) && searchSmall k n (c::h))

theorem search_small_complete (k : Nat) (c : Nat → Nat) (m : Nat)
    (bounds : ∀ i < m, 0 < c i ∧ c i ≤ k)
    (gaps : ∀ i j, i < j → j < m → c i = c j → 2*c j+1 ≤ j-i)
    (l n : Nat) (h : n+l ≤ m) : searchSmall k l (history c n) = true := by
  induction l generalizing n with
  | zero => rfl
  | succ l ih =>
    have hn : n < m := by omega
    have hb := bounds n hn
    unfold searchSmall
    apply List.any_eq_true.mpr
    refine ⟨c n, ?_, Bool.and_eq_true_iff.mpr ⟨?_,ih (n+1) (by omega)⟩⟩
    · rw [List.mem_range'_1]
      omega
    · rw [Bool.not_eq_true']
      apply Bool.eq_false_iff.mpr
      intro he
      obtain ⟨j,hj,hjv⟩ := List.getElem_of_mem (List.contains_iff_mem.mp he)
      have hlen := hj
      rw [List.length_take, history_length] at hlen
      have hjn : j < (history c n).length := by simp; omega
      rw [List.getElem_take, history_get c n j hjn] at hjv
      have := gaps (n-1-j) n (by omega) hn hjv
      omega



def smallWord (k : Fin 7) : List Nat :=
  match k.val with
  | 1 => [1]
  | 2 => [1,2]
  | 3 => [1,2,3,1]
  | 4 => [2,1,3,4,1,2]
  | 5 => [1,3,2,1,4,5,1,2,3,1]
  | 6 => [1,2,3,4,1,5,2,1,6,3,1,2,4,1]
  | _ => []

def smallColor (k : Fin 7) (i : Fin (smallWord k).length) : Nat := (smallWord k).get i

theorem small_bounds : ∀ k : Fin 7, ∀ i : Fin (smallWord k).length,
    0 < smallColor k i ∧ smallColor k i ≤ k.val := by decide +kernel

theorem small_gaps : ∀ k : Fin 7, ∀ a b : Fin (smallWord k).length,
    a.val < b.val → smallColor k a = smallColor k b →
    2*smallColor k a+1 ≤ b.val-a.val := by decide +kernel

private theorem range6 : List.range' 1 6 = [1,2,3,4,5,6] := rfl
private theorem empty6_1_2 : searchSmall 6 13 [2,1] = false := by decide +kernel
private theorem empty6_1_3 : searchSmall 6 13 [3,1] = false := by decide +kernel
private theorem empty6_1_4 : searchSmall 6 13 [4,1] = false := by decide +kernel
private theorem empty6_1_5 : searchSmall 6 13 [5,1] = false := by decide +kernel
private theorem empty6_1_6 : searchSmall 6 13 [6,1] = false := by decide +kernel
private theorem empty6_2_1 : searchSmall 6 13 [1,2] = false := by decide +kernel
private theorem empty6_2_3 : searchSmall 6 13 [3,2] = false := by decide +kernel
private theorem empty6_2_4 : searchSmall 6 13 [4,2] = false := by decide +kernel
private theorem empty6_2_5 : searchSmall 6 13 [5,2] = false := by decide +kernel
private theorem empty6_2_6 : searchSmall 6 13 [6,2] = false := by decide +kernel
private theorem empty6_3_1 : searchSmall 6 13 [1,3] = false := by decide +kernel
private theorem empty6_3_2 : searchSmall 6 13 [2,3] = false := by decide +kernel
private theorem empty6_3_4 : searchSmall 6 13 [4,3] = false := by decide +kernel
private theorem empty6_3_5 : searchSmall 6 13 [5,3] = false := by decide +kernel
private theorem empty6_3_6 : searchSmall 6 13 [6,3] = false := by decide +kernel
private theorem empty6_4_1 : searchSmall 6 13 [1,4] = false := by decide +kernel
private theorem empty6_4_2 : searchSmall 6 13 [2,4] = false := by decide +kernel
private theorem empty6_4_3 : searchSmall 6 13 [3,4] = false := by decide +kernel
private theorem empty6_4_5 : searchSmall 6 13 [5,4] = false := by decide +kernel
private theorem empty6_4_6 : searchSmall 6 13 [6,4] = false := by decide +kernel
private theorem empty6_5_1 : searchSmall 6 13 [1,5] = false := by decide +kernel
private theorem empty6_5_2 : searchSmall 6 13 [2,5] = false := by decide +kernel
private theorem empty6_5_3 : searchSmall 6 13 [3,5] = false := by decide +kernel
private theorem empty6_5_4 : searchSmall 6 13 [4,5] = false := by decide +kernel
private theorem empty6_5_6 : searchSmall 6 13 [6,5] = false := by decide +kernel
private theorem empty6_6_1 : searchSmall 6 13 [1,6] = false := by decide +kernel
private theorem empty6_6_2 : searchSmall 6 13 [2,6] = false := by decide +kernel
private theorem empty6_6_3 : searchSmall 6 13 [3,6] = false := by decide +kernel
private theorem empty6_6_4 : searchSmall 6 13 [4,6] = false := by decide +kernel
private theorem empty6_6_5 : searchSmall 6 13 [5,6] = false := by decide +kernel

private theorem empty6_1 : searchSmall 6 14 [1] = false := by
  rw [searchSmall, range6]
  simp [empty6_1_2, empty6_1_3, empty6_1_4, empty6_1_5, empty6_1_6]
private theorem empty6_2 : searchSmall 6 14 [2] = false := by
  rw [searchSmall, range6]
  simp [empty6_2_1, empty6_2_3, empty6_2_4, empty6_2_5, empty6_2_6]
private theorem empty6_3 : searchSmall 6 14 [3] = false := by
  rw [searchSmall, range6]
  simp [empty6_3_1, empty6_3_2, empty6_3_4, empty6_3_5, empty6_3_6]
private theorem empty6_4 : searchSmall 6 14 [4] = false := by
  rw [searchSmall, range6]
  simp [empty6_4_1, empty6_4_2, empty6_4_3, empty6_4_5, empty6_4_6]
private theorem empty6_5 : searchSmall 6 14 [5] = false := by
  rw [searchSmall, range6]
  simp [empty6_5_1, empty6_5_2, empty6_5_3, empty6_5_4, empty6_5_6]
private theorem empty6_6 : searchSmall 6 14 [6] = false := by
  rw [searchSmall, range6]
  simp [empty6_6_1, empty6_6_2, empty6_6_3, empty6_6_4, empty6_6_5]
private theorem empty6 : searchSmall 6 15 [] = false := by
  rw [searchSmall, range6]
  simp [empty6_1,empty6_2,empty6_3,empty6_4,empty6_5,empty6_6]

theorem small_empty (k : Fin 7) :
    searchSmall k.val ((smallWord k).length+1) [] = false := by
  have h : k.val = 0 ∨ k.val = 1 ∨ k.val = 2 ∨ k.val = 3 ∨ k.val = 4 ∨ k.val = 5 ∨ k.val = 6 := by omega
  rcases h with h|h|h|h|h|h|h
  · rw [show k = ⟨0, by decide⟩ from Fin.ext h]
    decide +kernel
  · rw [show k = ⟨1, by decide⟩ from Fin.ext h]
    decide +kernel
  · rw [show k = ⟨2, by decide⟩ from Fin.ext h]
    decide +kernel
  · rw [show k = ⟨3, by decide⟩ from Fin.ext h]
    decide +kernel
  · rw [show k = ⟨4, by decide⟩ from Fin.ext h]
    decide +kernel
  · rw [show k = ⟨5, by decide⟩ from Fin.ext h]
    decide +kernel
  · rw [show k = ⟨6, by decide⟩ from Fin.ext h]
    exact empty6

theorem small_iff {m : Nat} (k : Fin 7) :
    (∃ c : Fin m → Nat, GapPacking k.val c) ↔ m ≤ (smallWord k).length := by
  constructor
  · rintro ⟨c,hb,hg⟩
    apply Classical.byContradiction
    intro hm
    let d (i : Nat) : Nat := if hi : i < m then c ⟨i,hi⟩ else 0
    have hdb : ∀ i < m, 0 < d i ∧ d i ≤ k.val := by
      intro i hi
      simpa only [d, dite_eq_left hi] using hb ⟨i,hi⟩
    have hdg : ∀ i j, i < j → j < m → d i = d j → 2*d j+1 ≤ j-i := by
      intro i j hi hj he
      have him : i < m := by omega
      simp only [d, dite_eq_left him, dite_eq_left hj] at he ⊢
      have h₁ := hg ⟨i,him⟩ ⟨j,hj⟩ hi he
      change 2*c ⟨i,him⟩+1 ≤ j-i at h₁
      simpa only [he] using h₁
    have hyes := search_small_complete k.val d m hdb hdg ((smallWord k).length+1) 0 (by omega)
    change searchSmall k.val ((smallWord k).length+1) [] = true at hyes
    exact Bool.noConfusion ((small_empty k).symm.trans hyes)
  · intro h
    let lift (i : Fin m) : Fin (smallWord k).length := ⟨i.val,Nat.lt_of_lt_of_le i.isLt h⟩
    exact ⟨smallColor k ∘ lift, fun i => small_bounds k (lift i),
      fun a b h he => small_gaps k (lift a) (lift b) h he⟩

theorem colorable_small_iff (n : Nat) (k : Fin 7) :
    Colorable n k.val ↔ 2*n+1 ≤ (smallWord k).length :=
  (colorable_iff n k.val).trans (small_iff k)

#print axioms colorable_small_iff
/-- For at most seven colors this is the largest admissible number of total-graph
positions: 0, 1, 2, 4, 6, 10, 14, 26. Larger palettes color every path. -/
def wordLimit (k : Nat) : Nat :=
  if hk : k < 7 then (smallWord ⟨k,hk⟩).length else 26

theorem colorable_mono {n k l : Nat} (hkl : k ≤ l) (hc : Colorable n k) :
    Colorable n l := by
  obtain ⟨c,hb,hg⟩ := hc
  exact ⟨c,fun a => ⟨(hb a).1,Nat.le_trans (hb a).2 hkl⟩,hg⟩

/-- An exact classification of packing total colorability of every finite
path, for every palette size. The path has n edges and n+1 vertices. -/
theorem colorable_classification (n k : Nat) :
    Colorable n k ↔ 8 ≤ k ∨ 2*n+1 ≤ wordLimit k := by
  by_cases hk : 8 ≤ k
  · have h := colorable_mono hk (colorable_eight n)
    simp [h,hk]
  · by_cases hk' : k < 7
    · have h := colorable_small_iff n (⟨k,hk'⟩ : Fin 7)
      simpa only [hk, false_or, wordLimit, dite_eq_left hk'] using h
    · have h7 : k = 7 := by omega
      subst k
      rw [colorable_seven_iff]
      simp only [hk, false_or, wordLimit, dite_eq_right hk']
      omega

#print axioms colorable_classification

/-- Packing total chromatic number, as a function of the number of path edges. -/
def chromaticNumber (n : Nat) : Nat :=
  if n = 0 then 1
  else if n = 1 then 3
  else if n = 2 then 4
  else if n ≤ 4 then 5
  else if n ≤ 6 then 6
  else if n ≤ 12 then 7
  else 8

theorem colorable_iff_chromaticNumber (n k : Nat) :
    Colorable n k ↔ chromaticNumber n ≤ k := by
  rw [colorable_classification]
  by_cases hk : 8 ≤ k
  · simp only [hk,true_or,true_iff]
    unfold chromaticNumber
    repeat' first | omega | split
  · have hcases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
    rcases hcases with h|h|h|h|h|h|h|h <;> subst k <;>
      simp [wordLimit,smallWord,chromaticNumber] <;>
      repeat' first | omega | split

/-- Given a path with n edges, this computes its exact smallest palette. -/
theorem chromaticNumber_exact (n : Nat) :
    Colorable n (chromaticNumber n) ∧ ∀ k, k < chromaticNumber n → ¬ Colorable n k := by
  refine ⟨(colorable_iff_chromaticNumber n _).mpr (Nat.le_refl _), ?_⟩
  intro k hk h
  have := (colorable_iff_chromaticNumber n k).mp h
  omega

#print axioms chromaticNumber_exact

end PathPackingTotal
