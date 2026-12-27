import Std

namespace ClockMortality

structure Params where
  /-- The reservoir size is `r+1`. -/
  r : Nat
  periods : List Nat
  nonempty : periods ≠ []
  period_min : ∀ p ∈ periods, 2 ≤ p
  coprime : periods.Pairwise Nat.Coprime

variable (X : Params)

abbrev R := Fin (X.r+1)
abbrev I := Fin X.periods.length
def M := X.r+1
def P := X.periods.prod
def p (i : I X) : Nat := X.periods.get i

theorem p_min (i : I X) : 2 ≤ p X i :=
  X.period_min _ (List.get_mem _ _)

def firstCycle : I X :=
  ⟨0, List.length_pos_iff.mpr X.nonempty⟩

def zeroR : R X := ⟨0,by omega⟩
def lastR : R X := ⟨X.r,by omega⟩

def rot (x : R X) : R X :=
  if h : x.val = 0 then lastR X else ⟨x.val-1, by have := x.isLt; omega⟩

theorem rot_zero : rot X (zeroR X) = lastR X := by simp [rot,zeroR]

theorem rot_val_of_nonzero {x : R X} (h : x ≠ zeroR X) : (rot X x).val = x.val-1 := by
  have h' : x.val ≠ 0 := fun q => h (Fin.ext q)
  simp [rot,h']

theorem rot_eq_last {x : R X} : rot X x = lastR X ↔ x = zeroR X := by
  constructor
  · intro he
    by_cases h : x = zeroR X
    · exact h
    · have hv := rot_val_of_nonzero X h
      rw [he] at hv
      have hx : x.val ≠ 0 := fun q => h (Fin.ext q)
      have hx' := x.isLt
      change X.r = x.val-1 at hv
      omega
  · intro h; simpa only [h] using rot_zero X

theorem rot_injective : Function.Injective (rot X) := by
  intro a b he
  by_cases ha : a = zeroR X
  · rw [ha,rot_zero] at he
    exact ha.trans ((rot_eq_last X).mp he.symm).symm
  by_cases hb : b = zeroR X
  · rw [hb,rot_zero] at he
    exact ((rot_eq_last X).mp he).trans hb.symm
  apply Fin.ext
  have h1 := rot_val_of_nonzero X ha
  have h2 := rot_val_of_nonzero X hb
  have h3 : a.val ≠ 0 := fun h => ha (Fin.ext h)
  have h4 : b.val ≠ 0 := fun h => hb (Fin.ext h)
  rw [he] at h1
  omega

inductive State where
  | res : R X → State
  | clk : (i : I X) → Fin (p X i) → State

inductive Letter where
  | advance | test | reset
deriving DecidableEq

def pos (i : I X) (h : Nat) : Fin (p X i) :=
  ⟨h % p X i, Nat.mod_lt _ (by have := p_min X i; omega)⟩

theorem pos_zero (i : I X) : (pos X i 0).val = 0 := by simp [pos]

theorem pos_succ (i : I X) (h : Nat) :
    pos X i ((pos X i h).val+1) = pos X i (h+1) := by
  apply Fin.ext
  change (h%p X i + 1)%p X i = (h+1)%p X i
  rw [Nat.add_mod h 1 (p X i)]
  have hh : 1 < p X i := by have := p_min X i; omega
  rw [Nat.mod_eq_of_lt hh]

def step : Letter → State X → State X → Prop
  | .advance, .res j, q => q = .res j
  | .advance, .clk i j, q => q = .clk i (pos X i (j.val+1))
  | .test, .res j, q => q = .res (rot X j)
  | .test, .clk i j, q => j.val + 1 < p X i ∧ q = .res (lastR X)
  | .reset, .res j, q => if j = zeroR X then ∃ i, q = .clk i (pos X i 0)
      else q = .res j
  | .reset, .clk i _, q => q = .clk i (pos X i 0)

def Img (a : Letter) (s : State X → Prop) : State X → Prop :=
  fun q => ∃ v, s v ∧ step X a v q

def Run : List Letter → (State X → Prop) → State X → Prop
  | [], s => s
  | a :: w, s => Run w (Img X a s)

def Mortal (w : List Letter) : Prop := ∀ q, ¬ Run X w (fun _ => True) q

theorem run_append (w v : List Letter) (s : State X → Prop) :
    Run X (w ++ v) s = Run X v (Run X w s) := by
  induction w generalizing s with
  | nil => rfl
  | cons a w ih => exact ih _

theorem run_mono {s t : State X → Prop} (h : ∀ q, s q → t q) (w : List Letter) :
    ∀ q, Run X w s q → Run X w t q := by
  induction w generalizing s t with
  | nil => exact h
  | cons a w ih =>
    apply ih
    rintro q ⟨v,hv,hq⟩
    exact ⟨v,h v hv,hq⟩

private theorem prodDvd {l : List Nat} (hc : l.Pairwise Nat.Coprime) {n : Nat}
    (hd : ∀ x ∈ l, x ∣ n) : l.prod ∣ n := by
  induction l with
  | nil => simp
  | cons a r ih =>
    have hc' := List.pairwise_cons.mp hc
    have hprod (s : List Nat) (hs : ∀ x ∈ s, a.Coprime x) : a.Coprime s.prod := by
      induction s with
      | nil => simp
      | cons b r ih =>
        rw [List.prod_cons]
        exact (hs b (by simp)).mul_right (ih (fun x hx => hs x (by simp [hx])))
    rw [List.prod_cons]
    exact (hprod r hc'.1).mul_dvd_of_dvd_of_dvd (hd a (by simp))
      (ih hc'.2 (fun x hx => hd x (by simp [hx])))

private theorem memDvdProd {l : List Nat} {x : Nat} (h : x ∈ l) : x ∣ l.prod := by
  induction l with
  | nil => cases h
  | cons a r ih =>
    rw [List.prod_cons]
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.dvd_mul_right _ _
    · exact Nat.dvd_mul_left_of_dvd (ih h) _

theorem P_pos : 0 < P X := by
  unfold P
  have aux (l : List Nat) (h : ∀ x ∈ l, 2 ≤ x) : 0 < l.prod := by
    induction l with
    | nil => decide
    | cons a r ih =>
      rw [List.prod_cons]
      exact Nat.mul_pos (Nat.lt_of_lt_of_le (by decide) (h a (by simp)))
        (ih (fun x hx => h x (by simp [hx])))
  exact aux X.periods X.period_min

def LastAll (h : Nat) : Prop := ∀ i, (pos X i h).val + 1 = p X i

private theorem mod_last_iff {p h : Nat} (hp : 2 ≤ p) : h%p+1 = p ↔ p ∣ h+1 := by
  rw [Nat.dvd_iff_mod_eq_zero,Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < p)]
  have hx := Nat.mod_lt h (by omega : 0 < p)
  have hxy : h%p+1 ≤ p := by omega
  by_cases he : h%p+1 = p
  · simp [he]
  · have hl : h%p+1 < p := by omega
    rw [Nat.mod_eq_of_lt hl]
    omega

theorem lastAll_iff (h : Nat) : LastAll X h ↔ P X ∣ h+1 := by
  constructor
  · intro H
    apply prodDvd X.coprime
    intro a ha
    obtain ⟨i, hi⟩ := List.get_of_mem ha
    exact hi ▸ (mod_last_iff (p_min X i)).mp (H i)
  · intro H i
    exact (mod_last_iff (p_min X i)).mpr (Nat.dvd_trans (memDvdProd (List.get_mem _ i)) H)

theorem lastAll_at_P : LastAll X (P X-1) := by
  apply (lastAll_iff X _).mpr
  have h := P_pos X
  rw [show P X-1+1 = P X by omega]
  exact Nat.dvd_refl _

theorem lastAll_lower {h : Nat} (hl : LastAll X h) : P X ≤ h+1 :=
  Nat.le_of_dvd (by omega) ((lastAll_iff X h).mp hl)

/-- A symbolic reachable subset: reservoir membership and the age of an
    optional synchronized clock token. -/
structure Config where
  reservoir : List (R X)
  age : Option Nat

def Interpret (s : Config X) : State X → Prop
  | .res j => j ∈ s.reservoir
  | .clk i j => ∃ h, s.age = some h ∧ j = pos X i h

def Good (s : Config X) : Prop :=
  s.reservoir.Nodup ∧ ∀ h, s.age = some h → zeroR X ∉ s.reservoir

noncomputable def testList (s : Config X) : List (R X) := by
  classical
  exact match s.age with
  | none => s.reservoir.map (rot X)
  | some h => if LastAll X h then s.reservoir.map (rot X)
      else lastR X :: s.reservoir.map (rot X)

noncomputable def update (l : Letter) (s : Config X) : Config X :=
  match l with
  | .advance => ⟨s.reservoir,s.age.map (·+1)⟩
  | .reset => ⟨s.reservoir.erase (zeroR X),
      if zeroR X ∈ s.reservoir ∨ s.age.isSome then some 0 else none⟩
  | .test => ⟨testList X s,none⟩

private theorem stateExists {q : State X → Prop} :
    (∃ a, q a) ↔ (∃ j, q (.res j)) ∨ (∃ i z, q (.clk i z)) := by
  constructor
  · rintro ⟨a,ha⟩
    cases a with
    | res j => exact Or.inl ⟨j,ha⟩
    | clk i z => exact Or.inr ⟨i,z,ha⟩
  · rintro (⟨j,h⟩ | ⟨i,z,h⟩)
    · exact ⟨.res j,h⟩
    · exact ⟨.clk i z,h⟩

private theorem clkExt {i k : I X} {j : Fin (p X i)} {z : Fin (p X k)}
    (h : State.clk i j = State.clk k z) : i = k := by cases h; rfl

private theorem clkInj {i : I X} {j z : Fin (p X i)}
    (h : State.clk i j = State.clk i z) : j = z := by cases h; rfl

private theorem clock_advance {s : Config X} {i : I X} {j : Fin (p X i)} :
    Img X .advance (Interpret X s) (.clk i j) ↔
      ∃ h, s.age.map (·+1) = some h ∧ j = pos X i h := by
  constructor
  · rintro ⟨a,ha,hs⟩
    cases a with
    | res r => simp [step] at hs
    | clk k z =>
      have hs' : State.clk i j = State.clk k (pos X k (z.val+1)) := hs
      have hk := clkExt X hs'
      subst k
      obtain ⟨h,hh,hz⟩ := ha
      refine ⟨h+1,by simp [hh],?_⟩
      rw [clkInj X hs',hz,pos_succ]
  · rintro ⟨h,hh,hj⟩
    cases he : s.age with
    | none => simp [he] at hh
    | some e =>
      simp only [he,Option.map_some,Option.some.injEq] at hh
      refine ⟨.clk i (pos X i e),⟨e,he,rfl⟩,?_⟩
      exact congrArg (State.clk i) (by rw [pos_succ,hj,hh])

private theorem res_advance {s : Config X} {j : R X} :
    Img X .advance (Interpret X s) (.res j) ↔ j ∈ s.reservoir := by
  constructor
  · rintro ⟨a,ha,hs⟩
    cases a with
    | res k => simp only [step,State.res.injEq] at hs; subst k; exact ha
    | clk i z => simp [step] at hs
  · intro hj
    exact ⟨.res j,hj,rfl⟩

private theorem res_reset {s : Config X} (hg : Good X s) {j : R X} :
    Img X .reset (Interpret X s) (.res j) ↔ j ∈ s.reservoir.erase (zeroR X) := by
  constructor
  · rintro ⟨a,ha,hs⟩
    cases a with
    | res k =>
      by_cases h : k = zeroR X
      · simp [step,h] at hs
      · simp only [step,ite_eq_right h,State.res.injEq] at hs
        exact (List.mem_erase_of_ne (hs ▸ h)).mpr (hs ▸ ha)
    | clk i z => simp [step] at hs
  · intro hj
    have hn : j ≠ zeroR X := by
      intro h; subst j
      exact hg.1.not_mem_erase hj
    exact ⟨.res j,List.mem_of_mem_erase hj,by simp [step,hn]⟩

private theorem clock_reset {s : Config X} {i : I X} {j : Fin (p X i)} :
    Img X .reset (Interpret X s) (.clk i j) ↔
      (zeroR X ∈ s.reservoir ∨ s.age.isSome) ∧ j = pos X i 0 := by
  constructor
  · rintro ⟨a,ha,hs⟩
    cases a with
    | res k =>
      by_cases h : k = zeroR X
      · rcases (show ∃ i', State.clk i j = State.clk i' (pos X i' 0)
             from by simpa [step,h] using hs) with ⟨i',he⟩
        have hi := clkExt X he
        subst i'
        exact ⟨Or.inl (h ▸ ha), clkInj X he⟩
      · simp [step,h] at hs
    | clk k z =>
      have he : State.clk i j = State.clk k (pos X k 0) := hs
      have hi := clkExt X he
      subst k
      obtain ⟨h,hh,_⟩ := ha
      exact ⟨Or.inr (by simp [hh]),clkInj X he⟩
  · rintro ⟨hc,hj⟩
    rcases hc with hr | ht
    · exact ⟨.res (zeroR X), hr, by simp [step,hj]⟩
    · cases hh : s.age with
      | none => simp [hh] at ht
      | some h =>
        exact ⟨.clk i (pos X i h), ⟨h,hh,rfl⟩, congrArg (State.clk i) hj⟩

private theorem test_clk {s : Config X} {i : I X} {j : Fin (p X i)} :
    ¬ Img X .test (Interpret X s) (.clk i j) := by
  rintro ⟨a,_,hs⟩
  cases a <;> simp [step] at hs

private theorem test_res {s : Config X} {j : R X} :
    Img X .test (Interpret X s) (.res j) ↔
      (∃ k ∈ s.reservoir, rot X k = j) ∨
      (j = lastR X ∧ ∃ h, s.age = some h ∧ ¬ LastAll X h) := by
  classical
  constructor
  · rintro ⟨a,ha,hs⟩
    cases a with
    | res k =>
      have he : j = rot X k := State.res.inj hs
      exact Or.inl ⟨k,ha,he.symm⟩
    | clk i z =>
      have he : z.val+1 < p X i ∧ State.res j = State.res (lastR X) := hs
      obtain ⟨h,hh,hz⟩ := ha
      refine Or.inr ⟨State.res.inj he.2,h,hh,?_⟩
      intro hLast
      have hi := hLast i
      rw [hz] at he
      omega
  · rintro (⟨k,hk,hj⟩ | ⟨he,h,hh,hl⟩)
    · exact ⟨.res k,hk,congrArg State.res hj.symm⟩
    · obtain ⟨i,hi⟩ := Classical.not_forall.mp hl
      have hi' := (pos X i h).isLt
      exact ⟨.clk i (pos X i h),⟨h,hh,rfl⟩,show _ ∧ _ from
        ⟨by omega,congrArg State.res he⟩⟩

private theorem test_res_mem {s : Config X} {j : R X} :
    Img X .test (Interpret X s) (.res j) ↔ j ∈ testList X s := by
  classical
  rw [test_res]
  cases he : s.age with
  | none => simp [testList,he,List.mem_map]
  | some h =>
    by_cases hl : LastAll X h
    · simp [testList,he,hl,List.mem_map]
    · simp [testList,he,hl,List.mem_map,or_comm]

theorem update_semantics (l : Letter) (s : Config X) (hg : Good X s) :
    Img X l (Interpret X s) = Interpret X (update X l s) := by
  classical
  funext q
  apply propext
  cases l with
  | advance =>
    cases q with
    | res j => exact res_advance X
    | clk i j => exact clock_advance X
  | test =>
    cases q with
    | res j => exact test_res_mem X
    | clk i j =>
      exact ⟨fun h => False.elim (test_clk X h),by simp [Interpret,update]⟩
  | reset =>
    cases q with
    | res j => exact res_reset X hg
    | clk i j =>
      rw [clock_reset]
      by_cases h : zeroR X ∈ s.reservoir ∨ s.age.isSome <;> simp [update,Interpret,h]

private theorem rot_nodup {l : List (R X)} (h : l.Nodup) :
    (l.map (rot X)).Nodup := by
  rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
  exact (List.nodup_iff_pairwise_ne.mp h).imp (fun hn he => hn (rot_injective X he))

private theorem last_not_in_rot {s : Config X} {h : Nat}
    (hg : Good X s) (ha : s.age = some h) :
    lastR X ∉ s.reservoir.map (rot X) := by
  intro he
  obtain ⟨x,hx,hr⟩ := List.mem_map.mp he
  have hxz := (rot_eq_last X).mp hr
  exact hg.2 h ha (hxz ▸ hx)

theorem update_good (l : Letter) (s : Config X) (hg : Good X s) :
    Good X (update X l s) := by
  classical
  cases l with
  | advance =>
    refine ⟨hg.1,?_⟩
    intro h hh
    cases he : s.age with
    | none => simp [update,he] at hh
    | some e => exact hg.2 e he
  | reset =>
    exact ⟨hg.1.erase _,fun _ _ => hg.1.not_mem_erase⟩
  | test =>
    refine ⟨?_,by simp [update]⟩
    change (testList X s).Nodup
    cases ha : s.age with
    | none => simpa only [testList,ha] using rot_nodup X hg.1
    | some h =>
      by_cases hd : LastAll X h
      · simpa only [testList,ha,ite_eq_left hd] using rot_nodup X hg.1
      · simpa only [testList,ha,ite_eq_right hd] using
          (List.nodup_cons.mpr ⟨last_not_in_rot X hg ha,rot_nodup X hg.1⟩)

def tokenCount (s : Config X) : Nat :=
  s.reservoir.length + match s.age with
  | none => 0
  | some _ => 1

def credit (s : Config X) : Nat :=
  match s.age with
  | none => 0
  | some h => h+1

theorem update_budget (l : Letter) (s : Config X) (hg : Good X s) :
    tokenCount X s * (P X+1) + credit X (update X l s) ≤
      1 + tokenCount X (update X l s) * (P X+1) + credit X s := by
  classical
  cases l with
  | advance =>
    cases h : s.age <;> simp only [tokenCount,credit,update,h,Option.map_none,
      Option.map_some,Nat.add_zero] <;> omega
  | reset =>
    by_cases h : zeroR X ∈ s.reservoir
    · have hl := List.length_pos_of_mem h
      have hh : s.age = none := by
        cases he : s.age with
        | none => rfl
        | some a => exact False.elim (hg.2 a he h)
      simp only [tokenCount,credit,update,h,hh,true_or,ite_true,
        List.length_erase_of_mem h,Nat.add_zero]
      have he : s.reservoir.length-1+1 = s.reservoir.length := by omega
      rw [he]
      omega
    · cases hh : s.age <;> simp only [tokenCount,credit,update,h,hh,false_or,
        List.erase_of_not_mem h,Option.isSome_none,Option.isSome_some,
        Bool.false_eq_true,ite_false,ite_true,Nat.add_zero] <;> omega
  | test =>
    cases h : s.age with
    | none =>
      simp only [tokenCount, credit, update, testList, h,List.length_map,Nat.add_zero]
      omega
    | some a =>
      by_cases hl : LastAll X a
      · have hp := lastAll_lower X hl
        simp only [tokenCount,credit,update,testList,h,ite_eq_left hl,List.length_map,
          Nat.add_zero,Nat.add_mul,Nat.one_mul]
        omega
      · simp only [tokenCount,credit,update,testList,h,ite_eq_right hl,List.length_map,
          List.length_cons,Nat.add_zero]
        omega

noncomputable def trace : List Letter → Config X → Config X
  | [], s => s
  | a::w, s => trace w (update X a s)

theorem trace_good (w : List Letter) (s : Config X) (hg : Good X s) :
    Good X (trace X w s) := by
  induction w generalizing s with
  | nil => exact hg
  | cons a w ih => exact ih _ (update_good X a s hg)

theorem trace_semantics (w : List Letter) (s : Config X) (hg : Good X s) :
    Run X w (Interpret X s) = Interpret X (trace X w s) := by
  induction w generalizing s with
  | nil => rfl
  | cons a w ih =>
    change Run X w (Img X a (Interpret X s)) = Interpret X (trace X w (update X a s))
    rw [update_semantics X a s hg]
    exact ih _ (update_good X a s hg)

theorem trace_budget (w : List Letter) (s : Config X) (hg : Good X s) :
    tokenCount X s * (P X+1) + credit X (trace X w s) ≤
      w.length + tokenCount X (trace X w s) * (P X+1) + credit X s := by
  induction w generalizing s with
  | nil => simp [trace]
  | cons a w ih =>
    have h := update_budget X a s hg
    have ht := ih _ (update_good X a s hg)
    change _ + credit X (trace X w (update X a s)) ≤
      _ + tokenCount X (trace X w (update X a s)) * (P X+1) + _
    rw [List.length_cons]
    omega

def initial : Config X := ⟨List.finRange (M X),none⟩

theorem initial_good : Good X (initial X) :=
  ⟨List.nodup_finRange _,by simp [initial]⟩

theorem empty_count {s : Config X} (h : ∀ q, ¬ Interpret X s q) :
    tokenCount X s = 0 ∧ credit X s = 0 := by
  have hr : s.reservoir = [] := by
    cases he : s.reservoir with
    | nil => rfl
    | cons a r => exact False.elim (h (.res a) (by simp [Interpret,he]))
  have ha : s.age = none := by
    cases he : s.age with
    | none => rfl
    | some a => exact False.elim (h (.clk (firstCycle X) (pos X (firstCycle X) a)) ⟨a,he,rfl⟩)
  simp [tokenCount,credit,hr,ha]

/-- All mortal words have the claimed lower bound; no length cutoff is used. -/
theorem mortality_lower {w : List Letter} (hm : Mortal X w) :
    M X * (P X+1) ≤ w.length := by
  have hkill (q : State X) : ¬ Interpret X (trace X w (initial X)) q := by
    rw [← trace_semantics X w _ (initial_good X)]
    intro h
    exact hm q (run_mono X (fun _ _ => True.intro) w q h)
  obtain ⟨h₁,h₂⟩ := empty_count X hkill
  have h := trace_budget X w _ (initial_good X)
  rw [h₁,h₂] at h
  change (List.finRange (M X)).length * (P X+1) + 0 ≤ w.length + 0*(P X+1)+0 at h
  rw [List.length_finRange] at h
  simpa only [Nat.zero_mul,Nat.add_zero] using h

theorem trace_append (w v : List Letter) (s : Config X) :
    trace X (w ++ v) s = trace X v (trace X w s) := by
  induction w generalizing s with
  | nil => rfl
  | cons a w ih => exact ih _

theorem trace_advance (h : Nat) (s : Config X) :
    trace X (List.replicate h .advance) s = ⟨s.reservoir,s.age.map (·+h)⟩ := by
  induction h generalizing s with
  | zero =>
    cases s with
    | mk l a => cases a <;> rfl
  | succ h ih =>
    rw [List.replicate_succ]
    change trace X (List.replicate h .advance) (update X .advance s) = _
    rw [ih]
    cases s with
    | mk l a =>
      cases a with
      | none => rfl
      | some e =>
        have hsum : e+1+h = e+(h+1) := by omega
        simp only [update,Option.map_some,hsum]

def block : List Letter := .reset :: List.replicate (P X-1) .advance ++ [.test]

def repeatedBlock : Nat → List Letter
  | 0 => []
  | j+1 => block X ++ repeatedBlock j

theorem block_length : (block X).length = P X+1 := by
  have h := P_pos X
  simp only [block,List.length_cons,List.length_append,List.length_replicate,List.length_nil]
  omega

theorem repeatedBlock_length (j : Nat) :
    (repeatedBlock X j).length = j * (P X+1) := by
  induction j with
  | zero => simp [repeatedBlock]
  | succ j ih =>
    rw [repeatedBlock,List.length_append,block_length,ih,Nat.succ_mul,Nat.add_comm]

def Prefix (l : Nat) (s : Config X) : Prop :=
  s.age = none ∧ (∀ j : R X, j ∈ s.reservoir ↔ j.val < l)

theorem prefix_block {s : Config X} {l : Nat} (hpos : 0 < l) (hN : l ≤ M X)
    (hp : Prefix X l s) (hg : Good X s) :
    Prefix X (l-1) (trace X (block X) s) := by
  classical
  have hmem := (hp.2 (zeroR X)).mpr hpos
  have hs : update X .reset s = ⟨s.reservoir.erase (zeroR X),some 0⟩ := by
    simp [update,hmem]
  have he : trace X (block X) s =
      ⟨(s.reservoir.erase (zeroR X)).map (rot X),none⟩ := by
    unfold block
    change trace X (List.replicate (P X-1) .advance ++ [.test]) (update X .reset s) = _
    rw [trace_append,trace_advance,hs]
    simp [trace,update,testList,lastAll_at_P]
  rw [he]
  refine ⟨rfl,?_⟩
  intro j
  simp only [List.mem_map]
  constructor
  · rintro ⟨x,hx,hj⟩
    have hx' := (hp.2 x).mp (List.mem_of_mem_erase hx)
    have hne : x ≠ zeroR X := by
      intro hn
      subst x
      exact hg.1.not_mem_erase hx
    have hver := rot_val_of_nonzero X hne
    rw [hj] at hver
    have hn : x.val ≠ 0 := fun h => hne (Fin.ext h)
    omega
  · intro hj
    have hr : j.val+1 < M X := by omega
    let x : R X := ⟨j.val+1,hr⟩
    have hne : x ≠ zeroR X := by
      intro h
      have hv := congrArg Fin.val h
      change j.val+1 = 0 at hv
      omega
    have hxr := (hp.2 x).mpr (show j.val+1 < l by omega)
    refine ⟨x,(List.mem_erase_of_ne hne).mpr hxr,?_⟩
    apply Fin.ext
    have hv := rot_val_of_nonzero X hne
    change (rot X x).val = j.val
    exact hv.trans (show (j.val+1)-1 = j.val by omega)

private theorem initial_prefix : Prefix X (M X) (initial X) :=
  ⟨rfl,fun j => ⟨fun _ => j.isLt,fun _ => List.mem_finRange j⟩⟩

theorem repeat_kills_prefix {s : Config X} {l : Nat} (hm : l ≤ M X)
    (hp : Prefix X l s) (hg : Good X s) :
    ∀ q, ¬ Run X (repeatedBlock X l) (Interpret X s) q := by
  induction l generalizing s with
  | zero =>
    intro q hq
    cases q with
    | res j => exact Nat.not_lt_zero _ ((hp.2 j).mp hq)
    | clk i j =>
      have h : ∃ h, s.age = some h ∧ j = pos X i h := hq
      simp [hp.1] at h
  | succ l ih =>
    rw [repeatedBlock,run_append,trace_semantics X _ _ hg]
    exact ih (by omega) (prefix_block X (by omega) hm hp hg)
      (trace_good X _ _ hg)

theorem full_reset :
    Img X .reset (fun _ => True) = Img X .reset (Interpret X (initial X)) := by
  funext q
  apply propext
  constructor
  · rintro ⟨a,_,ha⟩
    cases a with
    | res j => exact ⟨.res j,List.mem_finRange j,ha⟩
    | clk i j =>
      exact ⟨.res (zeroR X),List.mem_finRange _,by
        simp only [step]; exact ⟨i,ha⟩⟩
  · rintro ⟨a,_,ha⟩
    exact ⟨a,True.intro,ha⟩

theorem mortality_upper : Mortal X (repeatedBlock X (M X)) := by
  have h := repeat_kills_prefix X (Nat.le_refl _) (initial_prefix X) (initial_good X)
  have hEq : Run X (repeatedBlock X (M X)) (fun _ => True) =
    Run X (repeatedBlock X (M X)) (Interpret X (initial X)) := by
    change Run X _ (Img X .reset (fun _ => True)) =
      Run X _ (Img X .reset (Interpret X (initial X)))
    rw [full_reset]
  intro q hq
  exact h q (hEq ▸ hq)

theorem shortest_mortality :
    (∃ w, Mortal X w ∧ w.length = M X * (P X+1)) ∧
      ∀ w, Mortal X w → M X * (P X+1) ≤ w.length :=
  ⟨⟨_,mortality_upper X,repeatedBlock_length X _⟩, fun _ => mortality_lower X⟩

def Single (q : State X) : State X → Prop := fun v => v = q

def Sync (h : Nat) : State X → Prop := Interpret X ⟨[],some h⟩

private theorem no_img (l : Letter) :
    Img X l (fun _ => False) = (fun _ => False) := by
  funext q
  apply propext
  exact ⟨fun ⟨_,h,_⟩ => h,False.elim⟩

theorem image_single (l : Letter) (q : State X) :
    Img X l (Single X q) = step X l q := by
  funext v
  apply propext
  exact ⟨fun ⟨x,h,hs⟩ => show _ from (show x = q from h) ▸ hs,fun h => ⟨q,rfl,h⟩⟩

private theorem sync_clk (h : Nat) (i : I X) (j : Fin (p X i)) :
    Sync X h (.clk i j) ↔ j = pos X i h := by simp [Sync,Interpret]

private theorem sync_membership (h : Nat) (q : State X) :
    Sync X h q ↔ ∃ i, q = .clk i (pos X i h) := by
  constructor
  · intro hq
    cases q with
    | res j => simp [Sync,Interpret] at hq
    | clk i j => exact ⟨i,congrArg (State.clk i) ((sync_clk X h i j).mp hq)⟩
  · rintro ⟨i,rfl⟩
    exact (sync_clk X h i _).mpr rfl

private theorem single_res_config (j : R X) :
    Interpret X ⟨[j],none⟩ = Single X (.res j) := by
  funext q
  apply propext
  cases q <;> simp [Interpret,Single]

private theorem empty_config :
    Interpret X ⟨[],none⟩ = (fun _ => False) := by
  funext q
  apply propext
  cases q <;> simp [Interpret]

inductive ImageShape : (State X → Prop) → Prop where
  | empty : ImageShape (fun _ => False)
  | single (q : State X) : ImageShape (Single X q)
  | sync (h : Nat) : ImageShape (Sync X h)

theorem singleton_shape_step (l : Letter) {s : State X → Prop}
    (h : ImageShape X s) : ImageShape X (Img X l s) := by
  classical
  cases h with
  | empty => rw [no_img]; exact .empty
  | single q =>
    rw [image_single]
    cases l with
    | advance =>
      cases q with
      | res j => exact .single _
      | clk i j => exact .single _
    | test =>
      cases q with
      | res j => exact .single _
      | clk i j =>
        by_cases he : j.val+1 < p X i
        · have hh : step X .test (.clk i j) = Single X (.res (lastR X)) := by
            funext q; simp [step,he,Single]
          rw [hh]; exact .single _
        · have hh : step X .test (.clk i j) = (fun _ => False) := by
            funext q; simp [step,he]
          rw [hh]; exact .empty
    | reset =>
      cases q with
      | clk i j => exact .single _
      | res j =>
        by_cases he : j = zeroR X
        · have hh : step X .reset (.res j) = Sync X 0 := by
            funext q; exact propext (by simpa [step,he] using (sync_membership X 0 q).symm)
          rw [hh]; exact .sync _
        · have hh : step X .reset (.res j) = Single X (.res j) := by
            funext q; simp [step,he,Single]
          rw [hh]; exact .single _
  | sync e =>
    have hg : Good X (⟨[],some e⟩ : Config X) := by simp [Good]
    change ImageShape X (Img X l (Interpret X ⟨[],some e⟩))
    rw [update_semantics X l _ hg]
    cases l with
    | advance => exact .sync _
    | reset =>
      have h : update X .reset ⟨[],some e⟩ = ⟨[],some 0⟩ := by simp [update]
      rw [h]; exact .sync _
    | test =>
      by_cases hl : LastAll X e
      · have h : update X .test ⟨[],some e⟩ = ⟨[],none⟩ := by
          simp [update,testList,hl]
        rw [h,empty_config]; exact .empty
      · have h : update X .test ⟨[],some e⟩ = ⟨[lastR X],none⟩ := by
          simp [update,testList,hl]
        rw [h,single_res_config]; exact .single _

theorem run_shape (w : List Letter) {s : State X → Prop} (h : ImageShape X s) :
    ImageShape X (Run X w s) := by
  induction w generalizing s with
  | nil => exact h
  | cons a w ih => exact ih (singleton_shape_step X a h)

/-- Every singleton image has an explicitly covering list of at most k distinct states. -/
theorem image_bounded (w : List Letter) (q : State X) :
    ∃ l : List (State X), l.Nodup ∧ l.length ≤ X.periods.length ∧
      ∀ v, Run X w (Single X q) v ↔ v ∈ l := by
  have hk : 0 < X.periods.length := List.length_pos_iff.mpr X.nonempty
  have h := run_shape X w (.single q)
  generalize hs : Run X w (Single X q) = s at h
  cases h with
  | empty => exact ⟨[],by simp⟩
  | single v =>
    exact ⟨[v], by simp [Single,show 1 ≤ X.periods.length by omega]⟩
  | sync h =>
    let f (i : I X) := State.clk i (pos X i h)
    let l := (List.finRange X.periods.length).map f
    have hN : l.Nodup := by
      unfold l
      rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
      exact (List.nodup_iff_pairwise_ne.mp (List.nodup_finRange _)).imp
        (fun hne he => hne (clkExt X he))
    have hL : l.length = X.periods.length := by simp [l]
    refine ⟨l,hN,by omega,?_⟩
    intro v
    rw [sync_membership]
    constructor
    · rintro ⟨i,rfl⟩
      exact List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩
    · intro hv
      obtain ⟨i,_,hi⟩ := List.mem_map.mp hv
      exact ⟨i,hi.symm⟩

/-- Standard reachability of states, over any finite word. -/
def Link (u v : State X) : Prop := ∃ w, Run X w (Single X u) v

theorem link_refl (u : State X) : Link X u u := ⟨[],rfl⟩

theorem link_step {l : Letter} {u v : State X} (h : step X l u v) : Link X u v := by
  refine ⟨[l],?_⟩
  change Img X l (Single X u) v
  rwa [image_single]

theorem link_trans {u v w : State X} (h₁ : Link X u v) (h₂ : Link X v w) :
    Link X u w := by
  obtain ⟨a,ha⟩ := h₁
  obtain ⟨b,hb⟩ := h₂
  refine ⟨a++b,?_⟩
  rw [run_append]
  exact run_mono X (fun q hq => (show q = v from hq) ▸ ha) b w hb

private theorem reservoir_descend {x y : R X} (h : y.val ≤ x.val) :
    Link X (.res x) (.res y) := by
  generalize he : x.val-y.val = a
  induction a generalizing x with
  | zero =>
    have hx : x = y := Fin.ext (by omega)
    exact hx ▸ link_refl X (.res x)
  | succ a ih =>
    have hne : x ≠ zeroR X := by
      intro hx
      have e := congrArg Fin.val hx
      change x.val = 0 at e
      omega
    have hr := rot_val_of_nonzero X hne
    have h₁ : Link X (.res x) (.res (rot X x)) :=
      link_step X (l := .test) rfl
    exact link_trans X h₁ (ih (by omega) (by omega))

private theorem zero_to_res (j : R X) : Link X (.res (zeroR X)) (.res j) := by
  have h₁ : Link X (.res (zeroR X)) (.res (lastR X)) :=
    link_step X (l := .test) (congrArg State.res (rot_zero X).symm)
  have hj := j.isLt
  exact link_trans X h₁ (reservoir_descend X (show j.val ≤ X.r by omega))

private theorem clk_to_zero (i : I X) (j : Fin (p X i)) :
    Link X (.clk i j) (.res (zeroR X)) := by
  have hP := p_min X i
  have hL : Link X (.res (lastR X)) (.res (zeroR X)) :=
    reservoir_descend X (by exact Nat.zero_le _)
  by_cases h : j.val+1 < p X i
  · exact link_trans X (link_step X (l := .test) ⟨h,rfl⟩) hL
  · have he : j.val+1 = p X i := by have hh := j.isLt; omega
    have hf : pos X i (j.val+1) = pos X i 0 := by
      apply Fin.ext
      simp [pos,he]
    have h₁ : Link X (.clk i j) (.clk i (pos X i 0)) :=
      link_step X (l := .advance) (congrArg (State.clk i) hf.symm)
    have h₂ : Link X (.clk i (pos X i 0)) (.res (lastR X)) :=
      link_step X (l := .test) ⟨by rw [pos_zero]; omega,rfl⟩
    exact link_trans X h₁ (link_trans X h₂ hL)

private theorem zero_to_clk (i : I X) (j : Fin (p X i)) :
    Link X (.res (zeroR X)) (.clk i j) := by
  have h₁ : Link X (.res (zeroR X)) (.clk i (pos X i 0)) :=
    link_step X (l := .reset) (by simp only [step]; exact ⟨i,rfl⟩)
  have h₂ (h : Nat) : Link X (.clk i (pos X i 0)) (.clk i (pos X i h)) := by
    induction h with
    | zero => exact link_refl X _
    | succ h ih =>
      apply link_trans X ih
      exact link_step X (l := .advance) (congrArg (State.clk i) (pos_succ X i h).symm)
  have h₃ : pos X i j.val = j := Fin.ext (Nat.mod_eq_of_lt j.isLt)
  exact link_trans X h₁ (h₃ ▸ h₂ j.val)

theorem strongly_connected (u v : State X) : Link X u v := by
  have h₁ : Link X u (.res (zeroR X)) := by
    cases u with
    | res j => exact reservoir_descend X (Nat.zero_le _)
    | clk i j => exact clk_to_zero X i j
  have h₂ : Link X (.res (zeroR X)) v := by
    cases v with
    | res j => exact zero_to_res X j
    | clk i j => exact zero_to_clk X i j
  exact link_trans X h₁ h₂

#print axioms image_bounded
#print axioms strongly_connected
#print axioms shortest_mortality

end ClockMortality
