import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic

/-! Ramanujan, arXiv:2612.32231v1, Problem 6.1.
Actual node-consuming, two-component t-mode rewrite system on ranked
trees. We compute the maximal blocks, and establish a nonrecognizable
language using the distinct-state obstruction for finite bottom-up automata.
-/
namespace TwoComponentTMode

inductive Tree where
  | z
  | g : Tree → Tree
  | f : Tree → Tree → Tree
deriving DecidableEq

inductive State where
  | q0 | q1 | F | P
deriving DecidableEq

inductive Config where
  | z
  | state : State → Config
  | g : Config → Config
  | f : Config → Config → Config
deriving DecidableEq

inductive Component where
  | A | B
deriving DecidableEq

open State Component

def start : Tree → Config
  | .z => .z
  | .g t => .g (start t)
  | .f s t => .f (start s) (start t)

/-- Exactly the five specified local rules, closed under tree contexts.
Every rule consumes one input node, not a state-to-state transition. -/
inductive Step : Component → Config → Config → Prop
  | leaf : Step A .z (.state q0)
  | unaryA : Step A (.g (.state q1)) (.state q0)
  | unaryB : Step B (.g (.state q0)) (.state q1)
  | rootA : Step A (.f (.state q0) (.state q1)) (.state F)
  | rootB : Step B (.f (.state q0) (.state q1)) (.state P)
  | unary {c u v} : Step c u v → Step c (.g u) (.g v)
  | left {c u v w} : Step c u v → Step c (.f u w) (.f v w)
  | right {c u v w} : Step c u v → Step c (.f w u) (.f w v)

inductive Steps (c : Component) : Config → Config → Prop
  | refl (u) : Steps c u u
  | cons {u v w} : Step c u v → Steps c v w → Steps c u w

theorem Steps.trans {c u v w} (h : Steps c u v) (h' : Steps c v w) : Steps c u w := by
  induction h with
  | refl => exact h'
  | cons h _ ih => exact .cons h (ih h')

theorem Steps.unary {c u v} (h : Steps c u v) : Steps c (.g u) (.g v) := by
  induction h with
  | refl => exact .refl _
  | cons h _ ih => exact .cons (.unary h) ih

theorem Steps.left {c u v} (w : Config) (h : Steps c u v) :
    Steps c (.f u w) (.f v w) := by
  induction h with
  | refl => exact .refl _
  | cons h _ ih => exact .cons (.left h) ih

theorem Steps.right {c u v} (w : Config) (h : Steps c u v) :
    Steps c (.f w u) (.f w v) := by
  induction h with
  | refl => exact .refl _
  | cons h _ ih => exact .cons (.right h) ih

def reduceG : Component → Config → Config
  | A,.state q1 => .state q0
  | B,.state q0 => .state q1
  | _,u => .g u

def reduceF : Component → Config → Config → Config
  | A,.state q0,.state q1 => .state F
  | B,.state q0,.state q1 => .state P
  | _,u,v => .f u v

/-- Normal form of one maximal component block. -/
def nf (c : Component) : Config → Config
  | .z => match c with | A => .state q0 | B => .z
  | .state q => .state q
  | .g u => reduceG c (nf c u)
  | .f u v => reduceF c (nf c u) (nf c v)

theorem step_nf {c u v} (h : Step c u v) : nf c u = nf c v := by
  induction h with
  | leaf => rfl
  | unaryA => rfl
  | unaryB => rfl
  | rootA => rfl
  | rootB => rfl
  | unary h ih => simp [nf,ih]
  | left h ih => simp [nf,ih]
  | right h ih => simp [nf,ih]

theorem steps_nf {c u v} (h : Steps c u v) : nf c u = nf c v := by
  induction h with
  | refl => rfl
  | cons h _ ih => exact (step_nf h).trans ih

theorem state_stuck (c : Component) (q : State) : ¬ ∃ v, Step c (.state q) v := by
  rintro ⟨v,h⟩
  cases h

theorem reduceG_steps (c : Component) (u : Config) : Steps c (.g u) (reduceG c u) := by
  cases c <;> cases u <;> try exact .refl _
  all_goals rename_i q; cases q <;> try exact .refl _
  · exact .cons .unaryA (.refl _)
  · exact .cons .unaryB (.refl _)

theorem reduceF_steps (c : Component) (u v : Config) : Steps c (.f u v) (reduceF c u v) := by
  cases c <;> cases u <;> cases v
  all_goals try (casesm* State)
  all_goals first | exact .refl _ | exact .cons .rootA (.refl _) | exact .cons .rootB (.refl _)

theorem reach_nf (c : Component) (u : Config) : Steps c u (nf c u) := by
  induction u with
  | z => cases c; exact .cons .leaf (.refl _); exact .refl _
  | state => exact .refl _
  | g u ih => exact ih.unary.trans (reduceG_steps c _)
  | f u v ihu ihv => exact (ihu.left v).trans ((ihv.right (nf c u)).trans (reduceF_steps c _ _))

theorem nf_stuck (c : Component) (u : Config) : ¬ ∃ v, Step c (nf c u) v := by
  induction u with
  | z => cases c <;> rintro ⟨v,h⟩ <;> cases h
  | state q => exact state_stuck c q
  | g u ih =>
    change ¬ ∃ v, Step c (reduceG c (nf c u)) v
    generalize he : nf c u = w at ih ⊢
    cases c <;> cases w
    all_goals try (casesm* State)
    all_goals simp only [reduceG]; rintro ⟨v,h⟩; cases h
    all_goals exact ih ⟨_,by assumption⟩
  | f u v ihu ihv =>
    change ¬ ∃ w, Step c (reduceF c (nf c u) (nf c v)) w
    generalize he : nf c u = x at ihu ⊢
    generalize hf : nf c v = y at ihv ⊢
    cases c <;> cases x <;> cases y
    all_goals try (casesm* State)
    all_goals simp only [reduceF]; rintro ⟨w,h⟩; cases h <;> first | exact ihu ⟨_,by assumption⟩ | exact ihv ⟨_,by assumption⟩

theorem steps_eq_or {c u v} (h : Steps c u v) :
    u = v ∨ ∃ w, Step c u w ∧ Steps c w v := by
  cases h with
  | refl => exact Or.inl rfl
  | cons hs hr => exact Or.inr ⟨_,hs,hr⟩

theorem stuck_eq_nf {c u} (h : ¬ ∃ v, Step c u v) : nf c u = u := by
  rcases steps_eq_or (reach_nf c u) with he | ⟨w,hw,_⟩
  · exact he.symm
  · exact False.elim (h ⟨w,hw⟩)

def Block (c : Component) (u v : Config) : Prop :=
  (∃ w, Step c u w ∧ Steps c w v) ∧ ¬ ∃ w, Step c v w

theorem block_iff (c : Component) (u v : Config) :
    Block c u v ↔ v = nf c u ∧ v ≠ u := by
  constructor
  · rintro ⟨⟨w,hs,hr⟩,hstuck⟩
    have he := steps_nf (Steps.cons hs hr)
    rw [stuck_eq_nf hstuck] at he
    exact ⟨he.symm,fun huv => hstuck ⟨w,huv.symm ▸ hs⟩⟩
  · rintro ⟨rfl,h⟩
    refine ⟨?_,nf_stuck c u⟩
    rcases steps_eq_or (reach_nf c u) with he | hh
    · exact False.elim (h he.symm)
    · exact hh

/-- Finite sequence of complete nonempty t-blocks. Final state is
necessarily stuck in either component. -/
inductive TRun : Config → Config → Prop
  | refl (u) : TRun u u
  | cons {c u v w} : Block c u v → TRun v w → TRun u w

def Accepts (t : Tree) : Prop := TRun (start t) (.state F)

def chain : ℕ → Config → Config
  | 0,u => u
  | n+1,u => .g (chain n u)

def treeChain : ℕ → Tree
  | 0 => .z
  | n+1 => .g (treeChain n)

@[simp] theorem start_chain (n : ℕ) : start (treeChain n) = chain n .z := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [treeChain,chain,start,ih]

@[simp] theorem nf_chain_blocked (c : Component) (q : State)
    (h : reduceG c (.state q) = .g (.state q)) (n : ℕ) :
    nf c (chain n (.state q)) = chain n (.state q) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change reduceG c (nf c (chain n (.state q))) = .g (chain n (.state q))
    rw [ih]
    cases n with
    | zero => exact h
    | succ n => cases c <;> rfl

theorem nf_chain_enabled (c : Component) (q r : State)
    (h : reduceG c (.state q) = .state r)
    (h' : reduceG c (.state r) = .g (.state r)) (n : ℕ) :
    nf c (chain (n+1) (.state q)) = chain n (.state r) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    change reduceG c (nf c (chain (n+1) (.state q))) = .g (chain n (.state r))
    rw [ih]
    cases n with
    | zero => exact h'
    | succ n => cases c <;> rfl

theorem nf_initialA (n : ℕ) : nf A (chain n .z) = chain n (.state q0) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change reduceG A (nf A (chain n .z)) = .g (chain n (.state q0))
    rw [ih]
    cases n <;> rfl

theorem nf_initialB (n : ℕ) : nf B (chain n .z) = chain n .z := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change reduceG B (nf B (chain n .z)) = .g (chain n .z)
    rw [ih]
    cases n <;> rfl

def parityState (k : ℕ) : State := if k % 2 = 0 then q0 else q1
def active (k : ℕ) : Component := if k % 2 = 0 then B else A
def inactive (k : ℕ) : Component := if k % 2 = 0 then A else B

def branch (length k : ℕ) : Config :=
  chain (length-k) (.state (parityState (min length k)))

def phase (n m k : ℕ) : Config :=
  .f (branch (2*n) k) (branch (2*m+1) k)

def terminal (n m : ℕ) : State := if m < n then F else P

theorem branch_active (l k : ℕ) : nf (active k) (branch l k) = branch l (k+1) := by
  by_cases hk : k < l
  · have hmin : min l k = k := min_eq_right hk.le
    have hmin' : min l (k+1) = k+1 := min_eq_right (by omega)
    unfold branch
    rw [hmin,hmin',show l-k = (l-(k+1))+1 by omega]
    by_cases hp : k % 2 = 0
    · have hp' : (k+1)%2 ≠ 0 := by omega
      simp only [active,parityState,hp,hp',ite_true,ite_false]
      exact nf_chain_enabled B q0 q1 rfl rfl _
    · have hp' : (k+1)%2 = 0 := by omega
      simp only [active,parityState,hp,hp',ite_true,ite_false]
      exact nf_chain_enabled A q1 q0 rfl rfl _
  · have h1 : min l k = l := min_eq_left (by omega)
    have h2 : min l (k+1) = l := min_eq_left (by omega)
    simp [branch,h1,h2,show l-k=0 by omega,show l-(k+1)=0 by omega,chain,nf]

theorem branch_inactive (l k : ℕ) : nf (inactive k) (branch l k) = branch l k := by
  by_cases hk : k < l
  · unfold branch
    rw [min_eq_right hk.le]
    by_cases hp : k % 2 = 0
    · simp only [inactive,parityState,hp,ite_true]
      exact nf_chain_blocked A q0 rfl _
    · simp only [inactive,parityState,hp,ite_false]
      exact nf_chain_blocked B q1 rfl _
  · simp [branch,min_eq_left (show l≤k by omega),show l-k=0 by omega,chain,nf]

theorem branch_finished (l k : ℕ) (h : l ≤ k) :
    branch l k = .state (parityState l) := by
  simp [branch,min_eq_left h,show l-k=0 by omega,chain]

theorem branch_active_shape (l k : ℕ) (h : k < l) : ∃ u, branch l k = .g u := by
  unfold branch
  rw [show l-k=(l-k-1)+1 by omega]
  exact ⟨_,rfl⟩

theorem reduceF_unfinished (c : Component) (n m k : ℕ)
    (hk : k < max (2*n) (2*m+1)) :
    reduceF c (branch (2*n) k) (branch (2*m+1) k) = phase n m k := by
  unfold phase
  by_cases hl : k < 2*n
  · obtain ⟨u,hu⟩ := branch_active_shape _ _ hl
    rw [hu]
    cases c <;> rfl
  · have hr : k < 2*m+1 := by omega
    obtain ⟨v,hv⟩ := branch_active_shape _ _ hr
    rw [hv]
    cases c <;> cases (branch (2*n) k) <;> try casesm* State
    all_goals rfl

theorem phase_inactive (n m k : ℕ) (hk : k < max (2*n) (2*m+1)) :
    nf (inactive k) (phase n m k) = phase n m k := by
  change reduceF _ (nf _ (branch (2*n) k)) (nf _ (branch (2*m+1) k)) = _
  rw [branch_inactive,branch_inactive]
  exact reduceF_unfinished _ _ _ _ hk

theorem phase_next (n m k : ℕ) (hk : k+1 < max (2*n) (2*m+1)) :
    nf (active k) (phase n m k) = phase n m (k+1) := by
  change reduceF _ (nf _ (branch (2*n) k)) (nf _ (branch (2*m+1) k)) = _
  rw [branch_active,branch_active]
  exact reduceF_unfinished _ _ _ _ hk

theorem phase_final (n m k : ℕ) (hk : k+1 = max (2*n) (2*m+1)) :
    nf (active k) (phase n m k) = .state (terminal n m) := by
  change reduceF _ (nf _ (branch (2*n) k)) (nf _ (branch (2*m+1) k)) = _
  rw [branch_active,branch_active,branch_finished _ _ (by omega),branch_finished _ _ (by omega)]
  have h0 : (2*n)%2=0 := by omega
  have h1 : (2*m+1)%2≠0 := by omega
  simp only [parityState,h0,h1,ite_true,ite_false]
  by_cases h : m<n
  · have hk' : k%2≠0 := by omega
    simp [active,terminal,h,hk',reduceF]
  · have hk' : k%2=0 := by omega
    simp [active,terminal,h,hk',reduceF]

def countNodes : Config → ℕ
  | .z => 1
  | .state _ => 0
  | .g u => countNodes u + 1
  | .f u v => countNodes u + countNodes v + 1

theorem count_chain (n : ℕ) (u : Config) : countNodes (chain n u) = n + countNodes u := by
  induction n with
  | zero => simp [chain]
  | succ n ih =>
    change countNodes (chain n u)+1 = n+1+countNodes u
    rw [ih]
    omega

theorem count_phase (n m k : ℕ) : countNodes (phase n m k) =
    (2*n-k)+(2*m+1-k)+1 := by
  simp [phase,branch,countNodes,count_chain]

theorem phase_changed (n m k : ℕ) (hk : k < max (2*n) (2*m+1)) :
    nf (active k) (phase n m k) ≠ phase n m k := by
  intro he
  have hh := congrArg countNodes he
  by_cases h : k+1 < max (2*n) (2*m+1)
  · rw [phase_next _ _ _ h,count_phase,count_phase] at hh
    omega
  · rw [phase_final _ _ _ (by omega),count_phase] at hh
    simp [countNodes] at hh

theorem active_or_inactive (c : Component) (k : ℕ) : c = active k ∨ c = inactive k := by
  unfold active inactive
  by_cases h : k%2=0 <;> cases c <;> simp [h]

theorem run_eq_or {u v} (h : TRun u v) :
    u = v ∨ ∃ c w, Block c u w ∧ TRun w v := by
  cases h with
  | refl => exact .inl rfl
  | cons h hr => exact .inr ⟨_,_,h,hr⟩

theorem run_state (q r : State) : TRun (.state q) (.state r) ↔ q=r := by
  constructor
  · intro h
    rcases run_eq_or h with he | ⟨c,w,⟨⟨v,hv,_⟩,_⟩,_⟩
    · cases he; rfl
    · exact False.elim (state_stuck c q ⟨v,hv⟩)
  · rintro rfl
    exact .refl _

theorem run_phase (n m k : ℕ) (hk : k < max (2*n) (2*m+1)) (r : State) :
    TRun (phase n m k) (.state r) ↔ terminal n m = r := by
  have hb : Block (active k) (phase n m k) (nf (active k) (phase n m k)) :=
    (block_iff _ _ _).mpr ⟨rfl,phase_changed n m k hk⟩
  have he : TRun (phase n m k) (.state r) ↔ TRun (nf (active k) (phase n m k)) (.state r) := by
    constructor
    · intro h
      rcases run_eq_or h with he | ⟨c,w,hb',hr⟩
      · contradiction
      · rcases active_or_inactive c k with hc | hc
        · subst c
          rw [(block_iff _ _ _).mp hb' |>.1] at hr
          exact hr
        · subst c
          obtain ⟨hw,hn⟩ := (block_iff _ _ _).mp hb'
          rw [phase_inactive n m k hk] at hw
          exact False.elim (hn hw)
    · exact TRun.cons hb
  rw [he]
  by_cases h : k+1 < max (2*n) (2*m+1)
  · rw [phase_next n m k h]
    exact run_phase n m (k+1) h r
  · rw [phase_final n m k (by omega)]
    exact run_state _ _
termination_by max (2*n) (2*m+1) - k
decreasing_by omega

def input (n m : ℕ) : Tree := .f (treeChain (2*n)) (treeChain (2*m+1))

theorem initial_nfA (n m : ℕ) : nf A (start (input n m)) = phase n m 0 := by
  change reduceF A (nf A (start (treeChain (2*n)))) (nf A (start (treeChain (2*m+1)))) = _
  rw [start_chain,start_chain,nf_initialA,nf_initialA]
  have h : branch (2*n) 0 = chain (2*n) (.state q0) := by simp [branch,parityState]
  have h' : branch (2*m+1) 0 = chain (2*m+1) (.state q0) := by simp [branch,parityState]
  rw [← h,← h']
  exact reduceF_unfinished _ _ _ _ (by omega)

theorem initial_nfB (n m : ℕ) : nf B (start (input n m)) = start (input n m) := by
  change reduceF B (nf B (start (treeChain (2*n)))) (nf B (start (treeChain (2*m+1)))) =
    .f (start (treeChain (2*n))) (start (treeChain (2*m+1)))
  rw [start_chain,start_chain,nf_initialB,nf_initialB]
  change reduceF B _ (.g _) = _
  cases 2*n <;> rfl

theorem initial_changed (n m : ℕ) : phase n m 0 ≠ start (input n m) := by
  intro h
  have he := congrArg countNodes h
  change countNodes (phase n m 0) = countNodes (.f (start (treeChain (2*n))) (start (treeChain (2*m+1)))) at he
  rw [count_phase,start_chain,start_chain] at he
  simp [countNodes,count_chain] at he
  omega

theorem accepts_iff (n m : ℕ) : Accepts (input n m) ↔ m<n := by
  have hb : Block A (start (input n m)) (phase n m 0) :=
    (block_iff _ _ _).mpr ⟨(initial_nfA n m).symm,initial_changed n m⟩
  have he : Accepts (input n m) ↔ TRun (phase n m 0) (.state F) := by
    constructor
    · intro h
      rcases run_eq_or h with he | ⟨c,w,hb',hr⟩
      · contradiction
      · cases c
        · have hh := (block_iff _ _ _).mp hb'
          rw [initial_nfA] at hh
          exact hh.1 ▸ hr
        · have hh := (block_iff _ _ _).mp hb'
          rw [initial_nfB] at hh
          exact False.elim (hh.2 hh.1)
    · exact TRun.cons hb
  rw [he,run_phase n m 0 (by omega)]
  unfold terminal
  split <;> simp_all

structure BottomUp (Q : Type*) where
  z : Q
  g : Q → Q
  f : Q → Q → Q
  final : Q → Prop

def BottomUp.eval {Q : Type*} (D : BottomUp Q) : Tree → Q
  | .z => D.z
  | .g t => D.g (D.eval t)
  | .f s t => D.f (D.eval s) (D.eval t)

def Recognizable (language : Tree → Prop) : Prop :=
  ∃ Q : Type, ∃ _ : Fintype Q, ∃ D : BottomUp Q,
    ∀ t, language t ↔ D.final (D.eval t)

theorem problem_6_1 : ¬ Recognizable Accepts := by
  rintro ⟨Q,inst,D,hD⟩
  let f : ℕ → Q := fun n => D.eval (treeChain (2*n))
  obtain ⟨u,v,hne,he⟩ := Finite.exists_ne_map_eq_of_infinite f
  wlog huv : u < v generalizing u v
  · exact this v u (Ne.symm hne) he.symm (by omega)
  have hr : Accepts (input v u) := (accepts_iff v u).mpr huv
  have ha := (hD _).mp hr
  have he' : D.eval (input u u) = D.eval (input v u) := by
    change D.f (f u) (D.eval (treeChain (2*u+1))) =
      D.f (f v) (D.eval (treeChain (2*u+1)))
    rw [he]
  have ha' : D.final (D.eval (input u u)) := he'.symm ▸ ha
  have hc := (accepts_iff u u).mp ((hD _).mpr ha')
  omega

/-- Nondeterministic bottom-up finite-tree-automaton semantics. -/
structure NBottomUp (Q : Type*) where
  z : Q → Prop
  g : Q → Q → Prop
  f : Q → Q → Q → Prop
  final : Q → Prop

def NBottomUp.reaches {Q : Type*} (D : NBottomUp Q) : Tree → Q → Prop
  | .z, q => D.z q
  | .g t, q => ∃ p, D.reaches t p ∧ D.g p q
  | .f s t, q => ∃ a b, D.reaches s a ∧ D.reaches t b ∧ D.f a b q

def NRecognizable (language : Tree → Prop) : Prop :=
  ∃ Q : Type, ∃ _ : Fintype Q, ∃ D : NBottomUp Q,
    ∀ t, language t ↔ ∃ q, D.reaches t q ∧ D.final q

noncomputable def determinize {Q : Type*} [Fintype Q] (D : NBottomUp Q) :
    BottomUp (Finset Q) := by
  classical
  exact ⟨Finset.univ.filter D.z,
    fun P => Finset.univ.filter fun q => ∃ p ∈ P, D.g p q,
    fun P R => Finset.univ.filter fun q => ∃ a ∈ P, ∃ b ∈ R, D.f a b q,
    fun P => ∃ q ∈ P, D.final q⟩

theorem determinize_correct {Q : Type*} [Fintype Q] (D : NBottomUp Q)
    (t : Tree) (q : Q) : q ∈ (determinize D).eval t ↔ D.reaches t q := by
  classical
  induction t generalizing q with
  | z => simp [determinize,BottomUp.eval,NBottomUp.reaches]
  | g t ih =>
    change q ∈ Finset.univ.filter (fun q => ∃ p ∈ (determinize D).eval t, D.g p q) ↔ _
    simp [NBottomUp.reaches,ih]
  | f s t ihs iht =>
    change q ∈ Finset.univ.filter (fun q => ∃ a ∈ (determinize D).eval s,
      ∃ b ∈ (determinize D).eval t, D.f a b q) ↔ _
    simp [NBottomUp.reaches,ihs,iht]

theorem nondet_regular_implies_regular {language : Tree → Prop}
    (h : NRecognizable language) : Recognizable language := by
  classical
  obtain ⟨Q,iq,D,hD⟩ := h
  refine ⟨Finset Q,inferInstance,determinize D,fun t => ?_⟩
  rw [hD]
  change (∃ q, D.reaches t q ∧ D.final q) ↔
    ∃ q ∈ (determinize D).eval t, D.final q
  simp only [determinize_correct]

/-- The nonregularity holds for arbitrary nondeterministic finite bottom-up
tree automata, not just deterministic ones. Together with the elementary
REC inclusion already established in the source, this answers Problem 6.1. -/
theorem problem_6_1_nondeterministic : ¬ NRecognizable Accepts :=
  fun h => problem_6_1 (nondet_regular_implies_regular h)

#print axioms problem_6_1_nondeterministic
#print axioms block_iff
#print axioms accepts_iff
#print axioms problem_6_1

end TwoComponentTMode
