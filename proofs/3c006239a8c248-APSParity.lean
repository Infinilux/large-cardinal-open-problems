import Lean

/-!
# Kumasaka–Kurahashi, Problem 7.13(2), (3)

Source: arXiv:2608.29914v2, §2, §3.2, Definition 7.6 and
Problem 7.13. This development checks the two non-refutability
subquestions, not the existence question in part (1).

The structure below includes the stated partial-order, meet-semilattice,
and APS conditions (C1)–(C5) and (C3*). In particular, `bot` is NOT
assumed to be the least element. The two results need only (C1)–(C5).
-/

namespace APSParity

universe u

structure MeetAPS (L : Type u) where
  le : L → L → Prop
  refl : ∀ a, le a a
  trans : ∀ {a b c}, le a b → le b c → le a c
  antisymm : ∀ {a b}, le a b → le b a → a = b
  top : L
  bot : L
  box : L → L
  refute : L → L
  meet : L → L → L
  meet_left : ∀ a b, le (meet a b) a
  meet_right : ∀ a b, le (meet a b) b
  meet_intro : ∀ {a b c}, le a b → le a c → le a (meet b c)
  -- (C1)
  box_mono : ∀ {a b}, le a b → le (box a) (box b)
  refute_anti : ∀ {a b}, le a b → le (refute b) (refute a)
  -- (C2)
  c2 : le top (refute bot)
  -- (C3)
  c3 : ∀ {x y}, le x (box y) → le x (refute y) → le x (refute top)
  -- (C4)
  c4 : ∀ x, le (refute x) (box (refute x))
  -- (C5), the standing hypothesis from §3.2
  c5 : ∀ x, le x top
  -- (C3*)
  c3star : ∀ {x y z}, le x (box y) → le x (refute (meet y z)) → le x (refute z)

inductive Term : Type where
  | var
  | box (t : Term)
  | refute (t : Term)
  | meet (a b : Term)

namespace Term

-- Source Definition 7.6: the degree is the maximum along meet branches.
def degree : Term → Nat
  | var => 0
  | box t => degree t
  | refute t => degree t + 1
  | meet a b => max (degree a) (degree b)

def Even (t : Term) : Prop := t.degree % 2 = 0
def Odd (t : Term) : Prop := t.degree % 2 = 1

-- The hypothesis is required at EVERY meet-subterm, not just the root.
def UniformParity : Term → Prop
  | var => True
  | box t => t.UniformParity
  | refute t => t.UniformParity
  | meet a b =>
      a.UniformParity ∧ b.UniformParity ∧ a.degree % 2 = b.degree % 2

theorem even_refute_odd (t : Term) (h : (refute t).Even) : t.Odd := by
  simp only [Even, Odd, degree] at *
  omega

theorem odd_refute_even (t : Term) (h : (refute t).Odd) : t.Even := by
  simp only [Even, Odd, degree] at *
  omega

theorem even_meet_children (a b : Term) (hU : (meet a b).UniformParity)
    (h : (meet a b).Even) : a.Even ∧ b.Even := by
  obtain ⟨_, _, hp⟩ := hU
  simp only [Even, degree] at h ⊢
  by_cases hab : a.degree ≤ b.degree
  · rw [Nat.max_eq_right hab] at h
    exact ⟨hp.trans h, h⟩
  · have hba : b.degree ≤ a.degree := by omega
    rw [Nat.max_eq_left hba] at h
    exact ⟨h, hp.symm.trans h⟩

theorem odd_meet_children (a b : Term) (hU : (meet a b).UniformParity)
    (h : (meet a b).Odd) : a.Odd ∧ b.Odd := by
  obtain ⟨_, _, hp⟩ := hU
  simp only [Odd, degree] at h ⊢
  by_cases hab : a.degree ≤ b.degree
  · rw [Nat.max_eq_right hab] at h
    exact ⟨hp.trans h, h⟩
  · have hba : b.degree ≤ a.degree := by omega
    rw [Nat.max_eq_left hba] at h
    exact ⟨h, hp.symm.trans h⟩

end Term

namespace MeetAPS

variable {L : Type u} (s : MeetAPS L)

def c : L := s.refute s.top

def eval (s : MeetAPS L) (t : Term) (p : L) : L :=
  match t with
  | .var => p
  | .box t => s.box (eval s t p)
  | .refute t => s.refute (eval s t p)
  | .meet a b => s.meet (eval s a p) (eval s b p)

-- Source Definition 2.2(2)–(3).
def Consistent : Prop := ¬ s.le s.top s.bot
def Refutable (x : L) : Prop := s.le x s.bot

theorem meet_eq_left {a b : L} (h : s.le a b) : s.meet a b = a :=
  s.antisymm (s.meet_left a b) (s.meet_intro (s.refl a) h)

theorem meet_eq_right {a b : L} (h : s.le b a) : s.meet a b = b :=
  s.antisymm (s.meet_right a b) (s.meet_intro h (s.refl b))

theorem refute_bot : s.refute s.bot = s.top :=
  s.antisymm (s.c5 _) s.c2

theorem box_top : s.box s.top = s.top := by
  apply s.antisymm (s.c5 _)
  have h := s.c4 s.bot
  rw [s.refute_bot] at h
  exact h

theorem c_le_refute (x : L) : s.le s.c (s.refute x) :=
  s.refute_anti (s.c5 x)

theorem c_le_box_c : s.le s.c (s.box s.c) := s.c4 s.top

theorem refute_c_of_refutable (h : s.Refutable s.c) : s.refute s.c = s.top := by
  apply s.antisymm (s.c5 _)
  have h' := s.refute_anti h
  rw [s.refute_bot] at h'
  exact h'

theorem box_c_of_refutable (h : s.Refutable s.c) : s.box s.c = s.c := by
  apply s.antisymm _ s.c_le_box_c
  apply s.c3 (y := s.c) (s.refl _)
  rw [s.refute_c_of_refutable h]
  exact s.c5 _

-- Extra interval identity used in the solution of part (3). It does not
-- assert that bot is the least element.
theorem box_bot_of_refutable (h : s.Refutable s.c) : s.box s.bot = s.c := by
  apply s.antisymm
  · apply s.c3 (y := s.bot) (s.refl _)
    rw [s.refute_bot]
    exact s.c5 _
  · have h' := s.box_mono h
    rw [s.box_c_of_refutable h] at h'
    exact h'

theorem box_interval (hc : s.Refutable s.c) {p : L}
    (hl : s.le s.c p) (hh : s.le p s.bot) : s.box p = s.c := by
  have h1 := s.box_mono hl
  have h2 := s.box_mono hh
  rw [s.box_c_of_refutable hc] at h1
  rw [s.box_bot_of_refutable hc] at h2
  exact s.antisymm h2 h1

theorem refute_interval {p : L} (hh : s.le p s.bot) : s.refute p = s.top := by
  apply s.antisymm (s.c5 _)
  have h := s.refute_anti hh
  rw [s.refute_bot] at h
  exact h

-- Every term evaluated at top is above refutation of top.
theorem eval_top_lower (t : Term) : s.le s.c (s.eval t s.top) := by
  induction t with
  | var => exact s.c5 _
  | box t ih =>
      exact s.trans s.c_le_box_c (s.box_mono ih)
  | refute t ih => exact s.c_le_refute _
  | meet a b iha ihb => exact s.meet_intro iha ihb

-- Odd parity at every meet guarantees that every evaluation is above c.
theorem eval_odd_lower (t : Term) (hU : t.UniformParity)
    (hO : t.Odd) (p : L) : s.le s.c (s.eval t p) := by
  induction t with
  | var => simp [Term.Odd, Term.degree] at hO
  | box t ih =>
      exact s.trans s.c_le_box_c (s.box_mono (ih hU hO))
  | refute t ih => exact s.c_le_refute _
  | meet a b iha ihb =>
      obtain ⟨hoa, hob⟩ := Term.odd_meet_children a b hU hO
      obtain ⟨ha, hb, _⟩ := hU
      exact s.meet_intro (iha ha hoa) (ihb hb hob)

theorem eval_top_parities (hc : s.Refutable s.c) (t : Term)
    (hU : t.UniformParity) :
    (t.Even → s.eval t s.top = s.top) ∧
    (t.Odd → s.eval t s.top = s.c) := by
  induction t with
  | var =>
      constructor
      · intro _; rfl
      · intro h; simp [Term.Odd, Term.degree] at h
  | box t ih =>
      obtain ⟨he, ho⟩ := ih hU
      constructor
      · intro h
        change s.box (s.eval t s.top) = s.top
        rw [he h, s.box_top]
      · intro h
        change s.box (s.eval t s.top) = s.c
        rw [ho h, s.box_c_of_refutable hc]
  | refute t ih =>
      obtain ⟨he, ho⟩ := ih hU
      constructor
      · intro h
        change s.refute (s.eval t s.top) = s.top
        rw [ho (Term.even_refute_odd t h), s.refute_c_of_refutable hc]
      · intro h
        change s.refute (s.eval t s.top) = s.c
        rw [he (Term.odd_refute_even t h)]
        rfl
  | meet a b iha ihb =>
      have hua : a.UniformParity := hU.1
      have hub : b.UniformParity := hU.2.1
      obtain ⟨hea, hoa⟩ := iha hua
      obtain ⟨heb, hob⟩ := ihb hub
      constructor
      · intro h
        obtain ⟨ha, hb⟩ := Term.even_meet_children a b hU h
        change s.meet (s.eval a s.top) (s.eval b s.top) = s.top
        rw [hea ha, heb hb]
        exact s.meet_eq_left (s.refl _)
      · intro h
        obtain ⟨ha, hb⟩ := Term.odd_meet_children a b hU h
        change s.meet (s.eval a s.top) (s.eval b s.top) = s.c
        rw [hoa ha, hob hb]
        exact s.meet_eq_left (s.refl _)

-- On [c,bot], even terms stay in {p,c} and odd terms evaluate to top.
theorem eval_interval_parities (hc : s.Refutable s.c) (p : L)
    (hl : s.le s.c p) (hh : s.le p s.bot) (t : Term)
    (hU : t.UniformParity) :
    (t.Even → s.eval t p = p ∨ s.eval t p = s.c) ∧
    (t.Odd → s.eval t p = s.top) := by
  induction t with
  | var =>
      constructor
      · intro _; exact Or.inl rfl
      · intro h; simp [Term.Odd, Term.degree] at h
  | box t ih =>
      obtain ⟨he, ho⟩ := ih hU
      constructor
      · intro h
        apply Or.inr
        change s.box (s.eval t p) = s.c
        rcases he h with hp | hp
        · rw [hp, s.box_interval hc hl hh]
        · rw [hp, s.box_c_of_refutable hc]
      · intro h
        change s.box (s.eval t p) = s.top
        rw [ho h, s.box_top]
  | refute t ih =>
      obtain ⟨he, ho⟩ := ih hU
      constructor
      · intro h
        apply Or.inr
        change s.refute (s.eval t p) = s.c
        rw [ho (Term.even_refute_odd t h)]
        rfl
      · intro h
        change s.refute (s.eval t p) = s.top
        rcases he (Term.odd_refute_even t h) with hp | hp
        · rw [hp, s.refute_interval hh]
        · rw [hp, s.refute_c_of_refutable hc]
  | meet a b iha ihb =>
      have hua : a.UniformParity := hU.1
      have hub : b.UniformParity := hU.2.1
      obtain ⟨hea, hoa⟩ := iha hua
      obtain ⟨heb, hob⟩ := ihb hub
      constructor
      · intro h
        obtain ⟨ha, hb⟩ := Term.even_meet_children a b hU h
        change s.meet (s.eval a p) (s.eval b p) = p ∨
          s.meet (s.eval a p) (s.eval b p) = s.c
        rcases hea ha with ha' | ha' <;> rcases heb hb with hb' | hb'
        · rw [ha', hb']
          exact Or.inl (s.meet_eq_left (s.refl _))
        · rw [ha', hb']
          exact Or.inr (s.meet_eq_right hl)
        · rw [ha', hb']
          exact Or.inr (s.meet_eq_left hl)
        · rw [ha', hb']
          exact Or.inr (s.meet_eq_left (s.refl _))
      · intro h
        obtain ⟨ha, hb⟩ := Term.odd_meet_children a b hU h
        change s.meet (s.eval a p) (s.eval b p) = s.top
        rw [hoa ha, hob hb]
        exact s.meet_eq_left (s.refl _)

/-- Exact P7.13(2): for a consistent meet APS satisfying (C3*) and a
parity-uniform even term, its value at top is not refutable. -/
theorem problem_7_13_2 (hcon : s.Consistent) (t : Term)
    (hU : t.UniformParity) (hE : t.Even) :
    ¬ s.Refutable (s.eval t s.top) := by
  intro href
  have hc : s.Refutable s.c := s.trans (s.eval_top_lower t) href
  have he := (s.eval_top_parities hc t hU).1 hE
  apply hcon
  change s.le (s.eval t s.top) s.bot at href
  rw [he] at href
  exact href

/-- Exact P7.13(3): for a consistent meet APS satisfying (C3*) and a
parity-uniform odd term, each of its fixed points is not refutable. -/
theorem problem_7_13_3 (hcon : s.Consistent) (t : Term)
    (hU : t.UniformParity) (hO : t.Odd) (p : L)
    (hfixed : p = s.eval t p) :
    ¬ s.Refutable p := by
  intro href
  have hl : s.le s.c p := by
    rw [hfixed]
    exact s.eval_odd_lower t hU hO p
  have hc : s.Refutable s.c := s.trans hl href
  have ho := (s.eval_interval_parities hc p hl href t hU).2 hO
  have hpt : p = s.top := hfixed.trans ho
  apply hcon
  change s.le p s.bot at href
  rw [hpt] at href
  exact href

end MeetAPS

#print axioms MeetAPS.problem_7_13_2
#print axioms MeetAPS.problem_7_13_3

end APSParity
