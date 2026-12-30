import Std

/-! Otto's independent prefix-code translucent-word automaton. We use
the returning, maximal-prefix semantics: every deletion restarts at
the beginning of the remaining word. -/

namespace Otto

inductive Sym where | a | b | c | d | mark deriving DecidableEq, Repr
inductive State where | q0 | s | A | B0 | B | e deriving DecidableEq, Repr
open Sym State

abbrev Word := List Sym

def alphabet : List Sym := [a,b,c,d,mark]

def code : State → List Word
  | q0 => [[a,b],[c,d]] ++ alphabet.map (fun x => [mark,x])
  | A => [[b,a,b]]
  | B => [[a,b]]
  | _ => []

def delta : State → Sym → Option State
  | q0,mark => some s
  | s,a => some A
  | A,a => some A
  | A,c => some B0
  | A,b => some e
  | B0,b => some B
  | B,b => some B
  | B,d => some s
  | _,_ => none

def NoStart (q : State) (r : Word) : Prop :=
  ∀ tok ∈ code q, ∀ v, r ≠ tok ++ v

-- Concatenating the skipped tokens and stopping precisely where no other
-- token matches is global maximal-prefix skipping for a prefix code.
inductive Scan (q : State) : Word → Word → Word → Prop where
  | stop (r : Word) (h : NoStart q r) : Scan q r [] r
  | skip (tok w p r : Word) (ht : tok ∈ code q) (h : Scan q w p r) :
      Scan q (tok++w) (tok++p) r

theorem code_length (q : State) (p t : Word) (hp : p ∈ code q) (ht : t ∈ code q) :
    p.length = t.length := by
  cases q <;> simp [code,alphabet] at hp ht ⊢
  · rcases hp with h|h|h|h|h|h|h <;> rcases ht with h'|h'|h'|h'|h'|h'|h' <;> subst p <;> subst t <;> rfl
  · rw [hp,ht]
  · rw [hp,ht]

theorem code_nonempty (q : State) (p : Word) (hp : p ∈ code q) : p ≠ [] := by
  cases q <;> simp [code,alphabet] at hp ⊢
  · rcases hp with h|h|h|h|h|h|h <;> simp [h]
  · simp [hp]
  · simp [hp]

-- Equal-length tokens sharing a prefix position must coincide. Together
-- with nonemptiness this proves that every code is a finite prefix code.
theorem prefix_code (q : State) (p t suffix : Word)
    (hp : p ∈ code q) (ht : t ∈ code q) (h : t = p ++ suffix) : p = t := by
  have hl := code_length q p t hp ht
  rw [h,List.length_append] at hl
  have hs : suffix = [] := List.length_eq_zero_iff.mp (by omega)
  simp [h,hs]

theorem Scan.decomp {q : State} {w p r : Word} (h : Scan q w p r) : w = p++r := by
  induction h with
  | stop => rfl
  | skip tok w p r _ _ ih => simp [ih,List.append_assoc]

theorem Scan.noStart {q : State} {w p r : Word} (h : Scan q w p r) : NoStart q r := by
  induction h with
  | stop r h => exact h
  | skip tok w p r ht hh ih => exact ih

private theorem same_initial_token {q : State} {p t w v : Word}
    (hp : p ∈ code q) (ht : t ∈ code q) (h : p++w = t++v) :
    p = t ∧ w = v := by
  have hl := code_length q p t hp ht
  have he : p = t := by
    have h' := congrArg (List.take p.length) h
    rw [List.take_append_of_le_length (Nat.le_refl _),List.take_length,
      List.take_append_of_le_length (by omega : p.length ≤ t.length),
      List.take_of_length_le (by omega : t.length ≤ p.length)] at h'
    exact h'
  subst t
  exact ⟨rfl,List.append_cancel_left h⟩

private theorem Scan.unique_gen {q : State} {w v p r p' r' : Word}
    (h : Scan q w p r) (h' : Scan q v p' r') (he : w = v) : p = p' ∧ r = r' := by
  induction h generalizing v p' r' with
  | stop r h =>
    cases h' with
    | stop => exact ⟨rfl,he⟩
    | skip tok w p r' ht hh => exact False.elim (h tok ht w he)
  | skip tok w p r ht hh ih =>
    cases h' with
    | stop _ h => exact False.elim (h tok ht w he.symm)
    | skip tok' w' p' r' ht' hh' =>
      obtain ⟨h1,h2⟩ := same_initial_token ht ht' he
      subst tok'
      subst w'
      obtain ⟨h3,h4⟩ := ih hh' rfl
      exact ⟨congrArg (tok++·) h3,h4⟩

theorem Scan.unique {q : State} {w p r p' r' : Word}
    (h : Scan q w p r) (h' : Scan q w p' r') : p = p' ∧ r = r' :=
  Scan.unique_gen h h' rfl

-- Only state e accepts at the sentinel and its translucency code is empty.
inductive Accept : State → Word → Prop where
  | finish : Accept e []
  | step {q q' : State} {w p r : Word} {x : Sym}
      (hs : Scan q w p (x::r)) (hd : delta q x = some q')
      (h : Accept q' (p++r)) : Accept q w

theorem accept_e (w : Word) : Accept e w ↔ w = [] := by
  constructor
  · intro h
    cases h with
    | finish => rfl
    | step hs hd _ => simp [delta] at hd
  · rintro rfl
    exact Accept.finish

theorem accept_step {q q' : State} {w p r : Word} {x : Sym}
    (hs : Scan q w p (x::r)) (hd : delta q x = some q') :
    Accept q w ↔ Accept q' (p++r) := by
  constructor
  · intro h
    cases h with
    | finish =>
      have he := hs.decomp
      simp at he
    | step hs' hd' hh =>
      obtain ⟨hp,hr⟩ := hs.unique hs'
      have hx := List.cons.inj hr
      rcases hx with ⟨rfl,rfl⟩
      rw [hd] at hd'
      cases hd'
      simpa only [hp] using hh
  · exact Accept.step hs hd

theorem reject_read {q : State} {w p r : Word} {x : Sym}
    (hs : Scan q w p (x::r)) (hd : delta q x = none) : ¬ Accept q w := by
  intro h
  cases h with
  | finish => have he := hs.decomp; simp at he
  | step hs' hd' _ =>
    obtain ⟨_,hr⟩ := hs.unique hs'
    rcases List.cons.inj hr with ⟨rfl,rfl⟩
    rw [hd] at hd'
    contradiction

theorem reject_sentinel {q : State} {w p : Word} (hs : Scan q w p []) (he : q ≠ e) :
    ¬ Accept q w := by
  intro h
  cases h with
  | finish => exact he rfl
  | step hs' _ _ =>
    have h := (hs.unique hs').2
    contradiction


def pow (tok : Word) : Nat → Word
  | 0 => []
  | n+1 => tok ++ pow tok n

@[simp] theorem pow_zero (w : Word) : pow w 0 = [] := rfl
@[simp] theorem pow_succ (w : Word) (n : Nat) : pow w (n+1) = w ++ pow w n := rfl

theorem pow_snoc (w : Word) (n : Nat) : pow w n ++ w = pow w (n+1) := by
  induction n with
  | zero => simp
  | succ n ih => simp only [pow_succ,List.append_assoc,ih]

theorem pow_length (w : Word) (n : Nat) : (pow w n).length = n*w.length := by
  induction n with
  | zero => simp
  | succ n ih => simp [Nat.succ_mul,ih,Nat.add_comm]

abbrev ab (n : Nat) := pow [a,b] n
abbrev bab (n : Nat) := pow [b,a,b] n

private theorem noStart_nil (q : State) : NoStart q [] := by
  intro tok ht v h
  have he := congrArg List.length h
  simp at he
  exact code_nonempty q tok ht (List.length_eq_zero_iff.mp (by omega))

private theorem noStart_A_a (w : Word) : NoStart A (a::w) := by simp [NoStart,code]
private theorem noStart_A_c (w : Word) : NoStart A (c::w) := by simp [NoStart,code]
private theorem noStart_A_bnil : NoStart A [b] := by simp [NoStart,code]
private theorem noStart_A_bc (w : Word) : NoStart A (b::c::w) := by simp [NoStart,code]
private theorem noStart_B_b (w : Word) : NoStart B (b::w) := by simp [NoStart,code]
private theorem noStart_B_d (w : Word) : NoStart B (d::w) := by simp [NoStart,code]
private theorem noStart_s (w : Word) : NoStart s w := by simp [NoStart,code]
private theorem noStart_B0 (w : Word) : NoStart B0 w := by simp [NoStart,code]

private theorem scan_pow {q : State} (tok : Word) (n : Nat) (r : Word)
    (ht : tok ∈ code q) (h : NoStart q r) :
    Scan q (pow tok n ++ r) (pow tok n) r := by
  induction n with
  | zero => simpa using Scan.stop r h
  | succ n ih =>
    simpa [List.append_assoc] using Scan.skip tok _ _ _ ht ih

-- The A-loop consumes an a from each remaining pair of ab-blocks.
theorem A_add_two (j m : Nat) (tail : Word) :
    Accept A (bab j ++ ab (m+2) ++ tail) ↔
      Accept A (bab (j+1) ++ ab m ++ tail) := by
  have hs : Scan A (bab j ++ ab (m+2) ++ tail) (bab j) (a::b::a::b::(ab m++tail)) := by
    simpa [List.append_assoc] using scan_pow [b,a,b] j (a::b::a::b::(ab m++tail))
      (by simp [code]) (noStart_A_a _)
  rw [accept_step hs (by rfl : delta A a = some A)]
  have he : bab j ++ b::a::b::(ab m++tail) = bab (j+1) ++ ab m ++ tail := by
    change pow [b,a,b] j ++ b::a::b::(ab m++tail) = pow [b,a,b] (j+1) ++ ab m ++ tail
    rw [← pow_snoc [b,a,b] j]
    simp [List.append_assoc]
  rw [he]

theorem A_even (j h : Nat) (tail : Word) :
    Accept A (bab j ++ ab (2*h) ++ tail) ↔ Accept A (bab (j+h) ++ tail) := by
  induction h generalizing j with
  | zero => simp
  | succ h ih =>
    rw [show 2*(h+1) = 2*h+2 by omega,A_add_two,ih]
    rw [show j+1+h = j+(h+1) by omega]

theorem A_odd (j h : Nat) (tail : Word) :
    Accept A (bab j ++ ab (2*h+1) ++ tail) ↔ Accept A (bab (j+h) ++ ab 1 ++ tail) := by
  induction h generalizing j with
  | zero => simp
  | succ h ih =>
    rw [show 2*(h+1)+1 = (2*h+1)+2 by omega,A_add_two,ih]
    rw [show j+1+h = j+(h+1) by omega]

private theorem A_one (j : Nat) (tail : Word) (ht : tail = [] ∨ ∃ u, tail = c::d::u) :
    Accept A (bab j ++ ab 1 ++ tail) ↔ Accept e (bab j ++ tail) := by
  have hs := scan_pow (q := A) [b,a,b] j (a::b::tail) (by simp [code]) (noStart_A_a _)
  have hs' : Scan A (bab j ++ ab 1 ++ tail) (bab j) (a::b::tail) := by simpa [List.append_assoc] using hs
  rw [accept_step hs' (by rfl : delta A a = some A)]
  have hn : NoStart A (b::tail) := by
    rcases ht with he | ⟨u,he⟩
    · rw [he]; exact noStart_A_bnil
    · rw [he]; exact noStart_A_bc _
  exact accept_step (scan_pow [b,a,b] j (b::tail) (by simp [code]) hn) (by rfl)

-- On the B sweep one bab block becomes ab per deletion, then d is read.
theorem B_sweep (t h : Nat) (u : Word) :
    Accept B (ab t ++ bab h ++ d::u) ↔ Accept s (ab (t+h) ++ u) := by
  induction h generalizing t with
  | zero =>
    have hs := scan_pow (q := B) [a,b] t (d::u) (by simp [code]) (noStart_B_d _)
    simpa using accept_step hs (by rfl : delta B d = some s)
  | succ h ih =>
    have hs := scan_pow (q := B) [a,b] t (b::a::b::(bab h++d::u))
      (by simp [code]) (noStart_B_b _)
    have hs' : Scan B (ab t ++ bab (h+1) ++ d::u) (ab t) (b::a::b::(bab h++d::u)) := by
      simpa [List.append_assoc] using hs
    rw [accept_step hs' (by rfl : delta B b = some B)]
    have he : ab t ++ a::b::(bab h++d::u) = ab (t+1) ++ bab h ++ d::u := by
      change pow [a,b] t ++ a::b::(bab h++d::u) = pow [a,b] (t+1) ++ bab h ++ d::u
      rw [← pow_snoc [a,b] t]
      simp [List.append_assoc]
    rw [he,ih,show t+1+h = t+(h+1) by omega]

private theorem B0_sweep (j : Nat) (u : Word) :
    Accept B0 (bab (j+1) ++ d::u) ↔ Accept s (ab (j+1) ++ u) := by
  have hs : Scan B0 (bab (j+1) ++ d::u) [] (b::a::b::(bab j++d::u)) := by
    simpa [List.append_assoc] using Scan.stop _ (noStart_B0 (b::a::b::(bab j++d::u)))
  rw [accept_step hs (by rfl : delta B0 b = some B)]
  simpa [List.append_assoc,Nat.add_comm] using B_sweep 1 j u

private theorem A_fuel (j : Nat) (u : Word) :
    Accept A (bab j ++ c::d::u) ↔ Accept B0 (bab j ++ d::u) :=
  accept_step (scan_pow [b,a,b] j (c::d::u) (by simp [code]) (noStart_A_c _)) (by rfl)

private theorem A_empty (j : Nat) : ¬ Accept A (bab j) := by
  have hs := scan_pow (q := A) [b,a,b] j [] (by simp [code]) (noStart_nil A)
  exact reject_sentinel (by simpa using hs) (by decide)

private theorem s_pair (m : Nat) (tail : Word) :
    Accept s (ab (m+2) ++ tail) ↔ Accept A (bab 1 ++ ab m ++ tail) := by
  have hs : Scan s (ab (m+2) ++ tail) [] (a::b::a::b::(ab m++tail)) := by
    simpa [List.append_assoc] using Scan.stop _ (noStart_s (a::b::a::b::(ab m++tail)))
  simpa [List.append_assoc] using accept_step hs (by rfl : delta s a = some A)

private theorem s_one (tail : Word) (ht : tail = [] ∨ ∃ u, tail = c::d::u) :
    Accept s (ab 1 ++ tail) ↔ Accept e tail := by
  have hs : Scan s (ab 1 ++ tail) [] (a::b::tail) := by
    simpa using Scan.stop _ (noStart_s (a::b::tail))
  rw [accept_step hs (by rfl : delta s a = some A)]
  simp only [List.nil_append]
  have hn : NoStart A (b::tail) := by
    rcases ht with he | ⟨u,he⟩
    · rw [he]; exact noStart_A_bnil
    · rw [he]; exact noStart_A_bc _
  exact accept_step (Scan.stop _ hn) (by rfl)

theorem round_even (h : Nat) (u : Word) :
    Accept s (ab (2*(h+1)) ++ c::d::u) ↔ Accept s (ab (h+1) ++ u) := by
  rw [show 2*(h+1) = 2*h+2 by omega,s_pair,A_even,A_fuel]
  rw [show 1+h = h+1 by omega,B0_sweep]

theorem round_odd (h : Nat) (u : Word) :
    ¬ Accept s (ab (2*h+1) ++ c::d::u) := by
  cases h with
  | zero =>
    change ¬ Accept s (ab 1 ++ c::d::u)
    rw [s_one _ (Or.inr ⟨u,rfl⟩),accept_e]
    simp
  | succ h =>
    rw [show 2*(h+1)+1 = (2*h+1)+2 by omega,s_pair,A_odd,A_one _ _ (Or.inr ⟨u,rfl⟩),accept_e]
    simp

theorem final_round (n : Nat) : Accept s (ab n) ↔ n = 1 := by
  have hcases : n = 2*(n/2) ∨ n = 2*(n/2)+1 := by omega
  rcases hcases with h | h
  · have he : n ≠ 1 := by omega
    by_cases h0 : n/2 = 0
    · have hn : n = 0 := by omega
      subst n
      constructor
      · exact fun h => False.elim (reject_sentinel (Scan.stop [] (noStart_s [])) (by decide) h)
      · intro he; omega
    · have hn : n = 2*(n/2-1)+2 := by omega
      have hf : ¬ Accept s (ab n) := by
        have heq : ab n = ab (2*(n/2-1)+2) ++ [] := by rw [List.append_nil,← hn]
        rw [heq,s_pair,A_even,List.append_nil]
        exact A_empty _
      simp [hf,he]
  · by_cases hn : n = 1
    · subst n
      have hp := s_one [] (Or.inl rfl)
      simpa [accept_e] using hp
    · have hn' : n = (2*(n/2-1)+1)+2 := by omega
      have hf : ¬Accept s (ab n) := by
        have heq : ab n = ab ((2*(n/2-1)+1)+2) ++ [] := by rw [List.append_nil,← hn']
        rw [heq,s_pair,A_odd,A_one _ _ (Or.inl rfl),accept_e]
        intro he
        have hz := congrArg List.length he
        simp [bab, pow_length] at hz
        omega
      simp [hf,hn]


inductive Pair where | active | fuel deriving DecidableEq
open Pair

def encode : List Pair → Word
  | [] => []
  | active::u => a::b::encode u
  | fuel::u => c::d::encode u

theorem encode_append (u v : List Pair) : encode (u++v) = encode u ++ encode v := by
  induction u with
  | nil => rfl
  | cons p u ih => cases p <;> simp [encode,ih]

theorem encode_active (n : Nat) : encode (List.replicate n active) = ab n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ,encode,ih]

def N (L : List Pair) : Nat := L.countP (fun p => decide (p = active))
def K (L : List Pair) : Nat := L.countP (fun p => decide (p = fuel))

@[simp] theorem N_append (u v : List Pair) : N (u++v) = N u+N v := List.countP_append
@[simp] theorem K_append (u v : List Pair) : K (u++v) = K u+K v := List.countP_append
@[simp] theorem N_active (n : Nat) : N (List.replicate n active) = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [N,List.replicate_succ] at ih ⊢; omega
@[simp] theorem K_active (n : Nat) : K (List.replicate n active) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [K,List.replicate_succ] at ih ⊢
@[simp] theorem N_fuel_cons (u : List Pair) : N (fuel::u) = N u := by simp [N]
@[simp] theorem K_fuel_cons (u : List Pair) : K (fuel::u) = K u+1 := by simp [K]
@[simp] theorem N_fuel (n : Nat) : N (List.replicate n fuel) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ,N_fuel_cons,ih]
@[simp] theorem K_fuel (n : Nat) : K (List.replicate n fuel) = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ,K_fuel_cons,ih]

private theorem first_fuel (L : List Pair) :
    ∃ n, L = List.replicate n active ∨ ∃ u, L = List.replicate n active ++ fuel::u := by
  induction L with
  | nil => exact ⟨0,Or.inl rfl⟩
  | cons p L ih =>
    cases p with
    | fuel => exact ⟨0,Or.inr ⟨L,rfl⟩⟩
    | active =>
      obtain ⟨n,h|⟨u,h⟩⟩ := ih
      · exact ⟨n+1,Or.inl (by rw [h,List.replicate_succ])⟩
      · exact ⟨n+1,Or.inr ⟨u,by rw [h,List.replicate_succ]; rfl⟩⟩

theorem accepted_bound (L : List Pair) (h : Accept s (encode L)) : N L ≤ 2^(K L) := by
  generalize hl : L.length = l
  induction l using Nat.strongRecOn generalizing L with
  | ind l ih =>
    obtain ⟨m,hm|⟨u,hm⟩⟩ := first_fuel L
    · rw [hm,encode_active] at h
      have he := (final_round m).mp h
      rw [hm,N_active,K_active,he]
      decide
    · rw [hm,encode_append,encode_active] at h
      change Accept s (ab m ++ c::d::encode u) at h
      have hm0 : m ≠ 0 := by
        intro he
        subst m
        have hs := Scan.stop (c::d::encode u) (noStart_s _)
        exact reject_read hs (by rfl : delta s c = none) h
      have hcases : m = 2*(m/2) ∨ m = 2*(m/2)+1 := by omega
      rcases hcases with he|he
      · let j := m/2-1
        have hj : m = 2*(j+1) := by dsimp [j]; omega
        rw [hj] at h
        have h' := (round_even j (encode u)).mp h
        let L' := List.replicate (j+1) active ++ u
        have hL' : Accept s (encode L') := by simpa [L',encode_append,encode_active] using h'
        have hl' : L'.length < l := by
          rw [← hl,hm]
          simp [L',List.length_replicate]
          omega
        have hh := ih L'.length hl' L' hL' rfl
        simp [L'] at hh
        rw [hm,N_append,N_active,N_fuel_cons,K_append,K_active,K_fuel_cons,Nat.zero_add,Nat.pow_succ]
        omega
      · rw [he] at h
        exact False.elim (round_odd (m/2) _ h)

theorem accepted_powers (k : Nat) :
    Accept s (encode (List.replicate (2^k) active ++ List.replicate k fuel)) := by
  induction k with
  | zero => exact (final_round 1).mpr rfl
  | succ k ih =>
    rw [encode_append,encode_active,List.replicate_succ]
    change Accept s (ab (2^(k+1)) ++ c::d::encode (List.replicate k fuel))
    have hp : 0 < 2^k := Nat.pow_pos (by decide)
    rw [Nat.pow_succ,show 2^k*2 = 2*(2^k-1+1) by omega,round_even]
    rw [show 2^k-1+1 = 2^k by omega]
    simpa [encode_append,encode_active] using ih

def count (x : Sym) (w : Word) : Nat := w.countP (fun y => decide (y = x))

@[simp] theorem count_append (x : Sym) (u v : Word) : count x (u++v) = count x u+count x v :=
  List.countP_append

private theorem mark_prefix (w p r : Word) (hs : Scan q0 w p r) (hm : count mark p = 0) :
    ∃ L, p = encode L := by
  induction hs with
  | stop => exact ⟨[],rfl⟩
  | skip tok w p r ht hh ih =>
    rw [count_append] at hm
    have htok : count mark tok = 0 := by omega
    obtain ⟨L,hL⟩ := ih (by omega)
    simp [code,alphabet] at ht
    rcases ht with h|h|h|h|h|h|h <;> subst tok
    · exact ⟨active::L,by rw [hL]; rfl⟩
    · exact ⟨fuel::L,by rw [hL]; rfl⟩
    all_goals simp [count] at htok

private theorem mark_stop : NoStart q0 [mark] := by
  intro tok ht v h
  have hl : tok.length = 2 := code_length q0 tok [a,b] ht (by simp [code])
  have hc := congrArg List.length h
  simp at hc
  omega

private theorem scan_initial (L : List Pair) :
    Scan q0 (encode L++[mark]) (encode L) [mark] := by
  induction L with
  | nil => exact Scan.stop _ mark_stop
  | cons p L ih =>
    cases p
    · simpa [encode] using Scan.skip [a,b] _ _ _ (by simp [code]) ih
    · simpa [encode] using Scan.skip [c,d] _ _ _ (by simp [code]) ih

theorem initial_accept (L : List Pair) :
    Accept q0 (encode L++[mark]) ↔ Accept s (encode L) := by
  simpa using accept_step (scan_initial L) (by rfl : delta q0 mark = some s)

theorem one_mark_section {w : Word} (h : Accept q0 w) (hm : count mark w = 1) :
    ∃ L, w = encode L++[mark] ∧ Accept s (encode L) := by
  cases h with
  | step hs hd hh =>
    rename_i q' p r x
    have hx : x = mark := by cases x <;> simp [delta] at hd ⊢
    subst x
    have hq : q' = s := by simpa [delta] using hd.symm
    subst q'
    have hr : r = [] := by
      cases r with
      | nil => rfl
      | cons x r =>
        have ht : [mark,x] ∈ code q0 := by
          cases x <;> simp [code,alphabet]
        exact False.elim (hs.noStart _ ht r rfl)
    subst r
    have he := hs.decomp
    rw [he] at hm
    rw [count_append] at hm
    have hmark : count mark [mark] = 1 := by decide
    have hp : count mark p = 0 := by omega
    obtain ⟨L,hL⟩ := mark_prefix _ _ _ hs hp
    exact ⟨L,by rw [he,hL],by simpa [hL] using hh⟩

theorem encode_N (L : List Pair) : count a (encode L) = N L := by
  induction L with
  | nil => rfl
  | cons p L ih => cases p <;> simp [encode,count,N,count] at ih ⊢ <;> omega

theorem encode_K (L : List Pair) : count c (encode L) = K L := by
  induction L with
  | nil => rfl
  | cons p L ih => cases p <;> simp [encode,count,K,count] at ih ⊢ <;> omega

theorem encode_mark (L : List Pair) : count mark (encode L) = 0 := by
  induction L with
  | nil => rfl
  | cons p L ih => cases p <;> simp [encode,count] at ih ⊢ <;> exact ih

theorem one_mark_bound {w : Word} (h : Accept q0 w) (hm : count mark w = 1) :
    count a w ≤ 2^(count c w) := by
  obtain ⟨L,hL,hacc⟩ := one_mark_section h hm
  have hb := accepted_bound L hacc
  rw [hL,count_append,count_append,encode_N,encode_K]
  change N L + 0 ≤ 2^(K L+0)
  simp [hb]

def witness (k : Nat) : Word := encode (List.replicate (2^k) active ++ List.replicate k fuel)++[mark]

theorem witness_spec (k : Nat) :
    Accept q0 (witness k) ∧ count mark (witness k) = 1 ∧ count c (witness k) = k ∧
    count a (witness k) = 2^k := by
  refine ⟨(initial_accept _).mpr (accepted_powers k),?_⟩
  unfold witness
  rw [count_append,count_append,count_append,encode_mark,encode_K,encode_N]
  rw [show count mark [mark] = 1 by decide,show count c [mark] = 0 by decide,show count a [mark] = 0 by decide]
  simp


/-- Concatenations of code words. -/
inductive Star (q : State) : Word → Prop where
  | nil : Star q []
  | cons {tok w : Word} : tok ∈ code q → Star q w → Star q (tok++w)

theorem Scan.star {q : State} {w p r : Word} (h : Scan q w p r) : Star q p := by
  induction h with
  | stop => exact Star.nil
  | skip tok w p r ht hh ih => exact Star.cons ht ih

/-- The scanner actually skips a longest prefix in the code-star language. -/
theorem Scan.maximal {q : State} {w p r : Word} (h : Scan q w p r)
    (t u : Word) (ht : Star q t) (he : w = t++u) : t.length ≤ p.length := by
  induction h generalizing t u with
  | stop r hn =>
    cases ht with
    | nil => simp
    | cons ht hstar => exact False.elim (hn _ ht _ (by simpa [List.append_assoc] using he))
  | skip tok w p r htok hs ih =>
    cases ht with
    | nil => simp
    | @cons t s ht hstar =>
      have he' : tok++w = t++(s++u) := by simpa [List.append_assoc] using he
      have ⟨h1,h2⟩ := same_initial_token htok ht he'
      subst t
      have h := ih s u hstar h2
      simp [List.length_append]
      omega

theorem scan_exists (q : State) (w : Word) : ∃ p r, Scan q w p r := by
  classical
  generalize hl : w.length = l
  induction l using Nat.strongRecOn generalizing w with
  | ind l ih =>
    by_cases h : ∃ tok ∈ code q, ∃ r, w = tok++r
    · obtain ⟨tok,ht,r,he⟩ := h
      have hlen : r.length < l := by
        have hn : 0 < tok.length := by
          by_cases he : tok.length = 0
          · exact False.elim (code_nonempty q tok ht (List.length_eq_zero_iff.mp he))
          · omega
        rw [he,List.length_append] at hl
        omega
      obtain ⟨p,s,hs⟩ := ih r.length hlen r rfl
      exact ⟨tok++p,s,he ▸ Scan.skip tok r p s ht hs⟩
    · exact ⟨[],w,Scan.stop w (fun tok ht r he => h ⟨tok,ht,r,he⟩)⟩

/-! Semilinearity: the contradiction is proved directly for a finite union
of linear Parikh components, so no closure theorem is taken as an axiom. -/

abbrev Vector := Sym → Nat

def vadd (p q : Vector) : Vector := fun x => p x+q x
def vmul (k : Nat) (p : Vector) : Vector := fun x => k*p x

inductive Combination (periods : List Vector) : Vector → Prop where
  | zero : Combination periods (fun _ => 0)
  | add {r g : Vector} : g ∈ periods → Combination periods r → Combination periods (vadd r g)

structure Component where
  base : Vector
  periods : List Vector

def InComponent (C : Component) (p : Vector) : Prop :=
  ∃ r, Combination C.periods r ∧ p = vadd C.base r

def Parikh (p : Vector) : Prop := ∃ w, Accept q0 w ∧ p = fun x => count x w

def Semilinear : Prop :=
  ∃ L : List Component, ∀ p, Parikh p ↔ ∃ C ∈ L, InComponent C p

private theorem combination_repeat {periods : List Vector} {r g : Vector}
    (hr : Combination periods r) (hg : g ∈ periods) (t : Nat) :
    Combination periods (vadd r (vmul t g)) := by
  induction t with
  | zero =>
    have he : vadd r (vmul 0 g) = r := by funext x; simp [vadd,vmul]
    rw [he]; exact hr
  | succ t ih =>
    have he : vadd r (vmul (t+1) g) = vadd (vadd r (vmul t g)) g := by
      funext x
      simp [vadd,vmul,Nat.succ_mul,Nat.add_assoc]
    rw [he]
    exact Combination.add hg ih

private theorem component_repeat {C : Component} {p g : Vector}
    (hp : InComponent C p) (hg : g ∈ C.periods) (t : Nat) :
    InComponent C (vadd p (vmul t g)) := by
  obtain ⟨r,hr,he⟩ := hp
  refine ⟨vadd r (vmul t g),combination_repeat hr hg t,?_⟩
  rw [he]
  funext x
  simp [vadd,Nat.add_assoc]

private theorem parikh_bound {p : Vector} (hp : Parikh p) (hm : p mark = 1) :
    p a ≤ 2^(p c) := by
  obtain ⟨w,h,he⟩ := hp
  rw [he] at hm ⊢
  exact one_mark_bound h hm

private theorem parikh_powers (k : Nat) :
    ∃ p, Parikh p ∧ p mark = 1 ∧ p c = k ∧ p a = 2^k := by
  obtain ⟨h,hm,hc,ha⟩ := witness_spec k
  exact ⟨fun x => count x (witness k),⟨witness k,h,rfl⟩,hm,hc,ha⟩

-- Any linear component meeting the one-separator slice cannot have a
-- positive vertical period with zero separator and zero fuel coordinates.
private theorem no_vertical {L : List Component} (h : ∀ p, Parikh p ↔ ∃ C ∈ L, InComponent C p)
    {C : Component} (hC : C ∈ L) {p : Vector} (hp : InComponent C p) (hm : p mark = 1)
    (g : Vector) (hg : g ∈ C.periods) (hgm : g mark = 0) (hgc : g c = 0) : g a = 0 := by
  by_cases hga : g a = 0
  · exact hga
  · exfalso
    let t := 2^(p c)+1
    let q := vadd p (vmul t g)
    have hq : Parikh q := (h q).mpr ⟨C,hC,component_repeat hp hg t⟩
    have hqm : q mark = 1 := by simp [q,vadd,vmul,hgm,hm]
    have hf := parikh_bound hq hqm
    have hqc : q c = p c := by simp [q,vadd,vmul,hgc]
    rw [hqc] at hf
    have hge : t ≤ t*g a := by
      have hg' : 1 ≤ g a := by omega
      simpa using Nat.mul_le_mul_left t hg'
    change p a+t*g a ≤ 2^(p c) at hf
    have ht : t = 2^(p c)+1 := rfl
    omega

private theorem list_bound {T : Type} (L : List T) (f : T → Nat) :
    ∃ M, ∀ x ∈ L, f x ≤ M := by
  induction L with
  | nil => exact ⟨0,by simp⟩
  | cons a L ih =>
    obtain ⟨m,hm⟩ := ih
    exact ⟨max (f a) m,fun x hx => (List.mem_cons.mp hx).elim
      (fun he => he ▸ Nat.le_max_left ..)
      (fun he => Nat.le_trans (hm x he) (Nat.le_max_right ..))⟩

private theorem components_bound (L : List Component) :
    ∃ M, ∀ C ∈ L, C.base a ≤ M ∧ ∀ g ∈ C.periods, g a ≤ M := by
  induction L with
  | nil => exact ⟨0,by simp⟩
  | cons C L ih =>
    obtain ⟨M,hM⟩ := ih
    obtain ⟨m,hm⟩ := list_bound C.periods (fun g => g a)
    refine ⟨max (max (C.base a) m) M,?_⟩
    intro X hx
    rcases List.mem_cons.mp hx with he | he
    · subst X
      exact ⟨Nat.le_trans (Nat.le_max_left ..) (Nat.le_max_left ..),
        fun g hg => Nat.le_trans (hm g hg) (Nat.le_trans (Nat.le_max_right ..) (Nat.le_max_left ..))⟩
    · exact ⟨Nat.le_trans (hM X he).1 (Nat.le_max_right ..),
        fun g hg => Nat.le_trans ((hM X he).2 g hg) (Nat.le_max_right ..)⟩

private theorem combination_bound {periods : List Vector} {M : Nat}
    (h : ∀ g ∈ periods, g a ≤ M*g c+M*g mark) {r : Vector} (hr : Combination periods r) :
    r a ≤ M*r c + M*r mark := by
  induction hr with
  | zero => simp
  | add hg hh ih =>
    have he := h _ hg
    simp only [vadd,Nat.mul_add]
    omega

/-- A semilinear Parikh image with bounded marker-one fibers would
have a linear upper bound on the active coordinate at marker one. -/
theorem semilinear_linear_bound (h : Semilinear) :
    ∃ M, ∀ p, Parikh p → p mark = 1 → p a ≤ M*p c + 2*M := by
  obtain ⟨L,hL⟩ := h
  obtain ⟨M,hM⟩ := components_bound L
  refine ⟨M,?_⟩
  intro p hp hm
  obtain ⟨C,hC,hPC⟩ := (hL p).mp hp
  have hperiod (g : Vector) (hg : g ∈ C.periods) : g a ≤ M*g c+M*g mark := by
    have hga := (hM C hC).2 g hg
    by_cases hgc : g c = 0
    · by_cases hgm : g mark = 0
      · rw [no_vertical hL hC hPC hm g hg hgm hgc]
        exact Nat.zero_le _
      · have h' : M ≤ M*g mark := by
          have hg' : 1 ≤ g mark := by omega
          simpa using Nat.mul_le_mul_left M hg'
        omega
    · have h' : M ≤ M*g c := by
        have hg' : 1 ≤ g c := by omega
        simpa using Nat.mul_le_mul_left M hg'
      omega
  obtain ⟨r,hr,he⟩ := hPC
  have hb := combination_bound hperiod hr
  have ha := (hM C hC).1
  rw [he] at hm ⊢
  simp only [vadd] at hm ⊢
  have hk : M*r c ≤ M*(C.base c+r c) := Nat.mul_le_mul_left M (by omega)
  have hk' : M*r mark ≤ M := by
    simpa using Nat.mul_le_mul_left M (by omega : r mark ≤ 1)
  omega

private theorem two_pow_ge_twice (n : Nat) (hn : 1 ≤ n) : 2^n ≥ 2*n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : n = 0
    · subst n; decide
    · have h' := ih (by omega)
      rw [Nat.pow_succ]
      omega

private theorem exp_not_linear (M : Nat) : ∃ k, M*k+2*M < 2^k := by
  let m := M+2
  let k := 2*m
  have hm : 1 ≤ m := by dsimp [m]; omega
  have hk : 0 < k := by dsimp [k]; omega
  have he : 2^k = 2^m*2^m := by
    rw [show k = m+m by dsimp [k]; omega,Nat.pow_add]
  have hpow : k ≤ 2^m := two_pow_ge_twice m hm
  have hsq := Nat.mul_le_mul hpow hpow
  have h1 : M*k+2*M ≤ M*(2*k) := by
    have hk2 : 2 ≤ k := by dsimp [k,m]; omega
    have h' := Nat.mul_le_mul_left M (by omega : k+2 ≤ 2*k)
    rw [Nat.mul_add,show M*2 = 2*M by omega] at h'
    exact h'
  have h2 : M*(2*k) = (2*M)*k := by ac_rfl
  have h3 : (2*M)*k < k*k := Nat.mul_lt_mul_of_pos_right (by dsimp [k,m]; omega) hk
  exact ⟨k,by rw [he]; omega⟩

/-- Full counterexample to universal semilinearity in the ordinary returning
independent prefix-code global-mode class. -/
theorem not_semilinear : ¬ Semilinear := by
  intro h
  obtain ⟨M,hM⟩ := semilinear_linear_bound h
  obtain ⟨k,hk⟩ := exp_not_linear M
  obtain ⟨p,hp,hm,hc,ha⟩ := parikh_powers k
  have h' := hM p hp hm
  rw [hc,ha] at h'
  omega


/-- One ordinary returning transition, in the exact global-prefix semantics. -/
def Step (q : State) (w : Word) (q' : State) (w' : Word) : Prop :=
  ∃ p r x, Scan q w p (x::r) ∧ delta q x = some q' ∧ w' = p++r

theorem step_deterministic {q : State} {w : Word} {q₁ q₂ : State} {w₁ w₂ : Word}
    (h₁ : Step q w q₁ w₁) (h₂ : Step q w q₂ w₂) : q₁ = q₂ ∧ w₁ = w₂ := by
  obtain ⟨p,r,x,hs,hd,hw⟩ := h₁
  obtain ⟨p',r',x',hs',hd',hw'⟩ := h₂
  obtain ⟨hp,hr⟩ := hs.unique hs'
  obtain ⟨hx,hr⟩ := List.cons.inj hr
  subst p'
  subst r'
  subst x'
  rw [hd] at hd'
  cases hd'
  exact ⟨rfl,hw.trans hw'.symm⟩

theorem step_deletes_one {q q' : State} {w w' : Word} (h : Step q w q' w') :
    w.length = w'.length+1 := by
  obtain ⟨p,r,x,hs,_,he⟩ := h
  rw [hs.decomp,he]
  simp
  omega

/-- The explicit finite machine is prefix-code restricted, deterministic
in global mode, deletes one letter per ordinary step, and its language is
not semilinear. This is the negative witness required by Problem 3.1(b). -/
theorem problem_3_1b_counterexample :
    (∀ q tok, tok ∈ code q → tok ≠ []) ∧
    (∀ q p t suffix, p ∈ code q → t ∈ code q → t = p++suffix → p = t) ∧
    (∀ q w q₁ w₁ q₂ w₂, Step q w q₁ w₁ → Step q w q₂ w₂ → q₁ = q₂ ∧ w₁ = w₂) ∧
    (∀ q w q' w', Step q w q' w' → w.length = w'.length+1) ∧
    ¬ Semilinear :=
  ⟨code_nonempty,prefix_code,fun _ _ _ _ _ _ => step_deterministic,
    fun _ _ _ _ => step_deletes_one,not_semilinear⟩

#print axioms Scan.maximal
#print axioms scan_exists
#print axioms one_mark_bound
#print axioms witness_spec
#print axioms not_semilinear
#print axioms problem_3_1b_counterexample

end Otto
