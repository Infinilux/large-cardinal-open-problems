import ParseTreeSize

namespace ParseTreeSize

/-- Complete deterministic bottom-up finite tree recognizer over the fixed
ranked alphabet. Exhaustive listing permits states of arbitrary finite type. -/
structure Algebra (Q : Type) where
  a : Q
  b : Q
  f : Q → Q → Q
  pair : Q → Q → Q
  t : Q → Q
  l : Q → Q
  r : Q → Q

def Algebra.eval {Q : Type} (A : Algebra Q) : Term → Q
  | .a => A.a
  | .b => A.b
  | .f u v => A.f (A.eval u) (A.eval v)
  | .pair u v => A.pair (A.eval u) (A.eval v)
  | .t u => A.t (A.eval u)
  | .l u => A.l (A.eval u)
  | .r u => A.r (A.eval u)

def finiteStates (Q : Type) : Prop := ∃ xs : List Q, ∀ q : Q, q ∈ xs

def Regular (p : Term → Bool) : Prop :=
  ∃ (Q : Type) (A : Algebra Q) (out : Q → Bool),
    finiteStates Q ∧ ∀ t, out (A.eval t) = p t

theorem finite_bool : finiteStates Bool := ⟨[false,true], fun b => by cases b <;> simp⟩

theorem finite_prod {Q R : Type} (hq : finiteStates Q) (hr : finiteStates R) :
    finiteStates (Q × R) := by
  obtain ⟨xs,hx⟩ := hq
  obtain ⟨ys,hy⟩ := hr
  refine ⟨xs.flatMap fun x => ys.map (Prod.mk x), ?_⟩
  rintro ⟨x,y⟩
  exact List.mem_flatMap.mpr ⟨x,hx x,List.mem_map.mpr ⟨y,hy y,rfl⟩⟩

def noBAlg : Algebra Bool where
  a := true
  b := false
  f := (· && ·)
  pair := (· && ·)
  t := id
  l := id
  r := id

theorem noB_eval (t : Term) : noBAlg.eval t = noB t := by
  induction t <;> simp_all [Algebra.eval, noBAlg, noB]

theorem noB_regular : Regular noB :=
  ⟨Bool,noBAlg,id,finite_bool,noB_eval⟩

/-- Remember b, a possibly-empty all-b comb, and a nonempty all-b comb. -/
def lowAlg : Algebra (Bool × Bool × Bool) where
  a := (false,true,false)
  b := (true,false,false)
  f := fun u v => (false,u.1 && v.2.1,u.1 && v.2.1)
  pair := fun _ _ => (false,false,false)
  t := fun _ => (false,false,false)
  l := fun _ => (false,false,false)
  r := fun _ => (false,false,false)

theorem low_eval (t : Term) :
    lowAlg.eval t = (decide (t = .b), allLow t, nonemptyLow t) := by
  induction t with
  | f u v hu hv => cases u <;> simp_all [Algebra.eval,lowAlg,allLow,nonemptyLow]
  | a | b | pair | t | l | r => rfl

theorem nonemptyLow_regular : Regular nonemptyLow := by
  refine ⟨Bool × Bool × Bool, lowAlg, fun s => s.2.2,
    finite_prod finite_bool (finite_prod finite_bool finite_bool), ?_⟩
  intro t; rw [low_eval]

/-- Product automata permit Boolean combinations of regular tests. -/
def Algebra.prod {Q R : Type} (A : Algebra Q) (B : Algebra R) : Algebra (Q × R) where
  a := (A.a,B.a)
  b := (A.b,B.b)
  f := fun u v => (A.f u.1 v.1,B.f u.2 v.2)
  pair := fun u v => (A.pair u.1 v.1,B.pair u.2 v.2)
  t := fun u => (A.t u.1,B.t u.2)
  l := fun u => (A.l u.1,B.l u.2)
  r := fun u => (A.r u.1,B.r u.2)

theorem Algebra.prod_eval {Q R : Type} (A : Algebra Q) (B : Algebra R) (t : Term) :
    (A.prod B).eval t = (A.eval t,B.eval t) := by
  induction t <;> simp_all [Algebra.eval, Algebra.prod]

theorem regular_or {p q : Term → Bool} (hp : Regular p) (hq : Regular q) :
    Regular (fun t => p t || q t) := by
  obtain ⟨Q,A,out,hf,ha⟩ := hp
  obtain ⟨R,B,out',hg,hb⟩ := hq
  refine ⟨Q × R,A.prod B,fun s => out s.1 || out' s.2,finite_prod hf hg,?_⟩
  intro t; rw [Algebra.prod_eval]; simp [ha,hb]

/-- Add a bit recording a one-level wrapper around a subtree satisfying p. -/
def Algebra.wrapBit {Q : Type} (A : Algebra Q) (out : Q → Bool)
    (onT onL onR : Bool) : Algebra (Q × Bool) where
  a := (A.a,false)
  b := (A.b,false)
  f := fun u v => (A.f u.1 v.1,false)
  pair := fun u v => (A.pair u.1 v.1,false)
  t := fun u => (A.t u.1,onT && out u.1)
  l := fun u => (A.l u.1,onL && out u.1)
  r := fun u => (A.r u.1,onR && out u.1)

def wrapPred (p : Term → Bool) (onT onL onR : Bool) : Term → Bool
  | .t u => onT && p u
  | .l u => onL && p u
  | .r u => onR && p u
  | _ => false

theorem Algebra.wrapBit_eval {Q : Type} (A : Algebra Q) (out : Q → Bool)
    (onT onL onR : Bool) (u : Term) :
    (A.wrapBit out onT onL onR).eval u =
      (A.eval u,wrapPred (fun t => out (A.eval t)) onT onL onR u) := by
  induction u <;> simp_all [Algebra.eval, Algebra.wrapBit,wrapPred]

theorem regular_wrap {p : Term → Bool} (hp : Regular p) (onT onL onR : Bool) :
    Regular (wrapPred p onT onL onR) := by
  obtain ⟨Q,A,out,hf,ha⟩ := hp
  refine ⟨Q × Bool,A.wrapBit out onT onL onR,Prod.snd,finite_prod hf finite_bool,?_⟩
  intro t; rw [Algebra.wrapBit_eval]
  cases t <;> simp [wrapPred,ha]

theorem tagged_regular (j : Nat) (s : Bool) (p : Term → Bool) (h : Regular p) :
    Regular (tagged j s p) := by
  induction j with
  | zero =>
    have e : tagged 0 s p = wrapPred p false s (!s) := by
      funext t; cases t <;> rfl
    rw [e]; exact regular_wrap h false s (!s)
  | succ j ih =>
    have e : tagged (j+1) s p = wrapPred (tagged j s p) true false false := by
      funext t; cases t <;> rfl
    rw [e]; exact regular_wrap ih true false false

theorem Class.accept_regular (c : Class) : Regular c.accept := by
  cases c
  · exact noB_regular
  · exact nonemptyLow_regular

theorem test_regular (cs : List Comparison) (i : Fin cs.length) (s : Bool) :
    Regular (test cs i s) :=
  tagged_regular _ _ _ (Class.accept_regular _)

theorem train_regular (cs : List Comparison) (i : Fin cs.length) :
    Regular (train cs i) :=
  regular_or (test_regular cs i true) (test_regular cs i false)


/-- An explicit serialization of the two independently varying production
right-hand sides. The reference to Z is encoded by a, and pair is used
as a syntax constructor (not evaluated as an object-language terminal).
The fixed productions for Z and S are implicit in this serialization. -/
def variableCode (n : Nat) : Term := .pair .b (comb n .a)
def grammarCode (n m : Nat) : Term := .pair (variableCode n) (variableCode m)

def equalGrammarSolutions (α β : Nat) (u : Term) : Prop :=
  ∃ n m : Nat, 0 < n ∧ 0 < m ∧ u = grammarCode n m ∧
    ∀ (i : Fin ([eqCmp n m] : List Comparison).length) (s : Bool),
      solved α β [eqCmp n m] i s

theorem comb_injective {n m : Nat} (h : comb n .a = comb m .a) : n = m := by
  have e := congrArg nodes h
  simp only [nodes_comb, nodes] at e
  omega

theorem grammarCode_injective {n m n' m' : Nat}
    (h : grammarCode n m = grammarCode n' m') : n=n' ∧ m=m' := by
  simp only [grammarCode, variableCode, Term.pair.injEq, true_and] at h
  exact ⟨comb_injective h.1, comb_injective h.2⟩

theorem equal_grammar_iff {α β : Nat} (hα : 0 < α) {n m : Nat}
    (hn : 0 < n) (hm : 0 < m) :
    equalGrammarSolutions α β (grammarCode n m) ↔ n=m := by
  have hv : (eqCmp n m).valid := ⟨trivial,trivial⟩
  let i : Fin ([eqCmp n m] : List Comparison).length := ⟨0,by simp⟩
  constructor
  · rintro ⟨n',m',_,_,he,hs⟩
    obtain ⟨rfl,rfl⟩ := grammarCode_injective he
    exact (eqCmp_iff hα n m).mp ((both_solved_iff α β [eqCmp n m] i hv).mp
      ⟨hs i true,hs i false⟩)
  · intro h
    refine ⟨n,m,hn,hm,rfl,?_⟩
    intro j s
    have he : j = i := Fin.ext (by change j.val = 0; have hj : j.val < 1 := j.isLt; omega)
    subst j
    have hh := (both_solved_iff α β [eqCmp n m] i hv).mpr ((eqCmp_iff hα n m).mpr h)
    cases s
    · exact hh.2
    · exact hh.1

theorem finite_collision {Q : Type} (hf : finiteStates Q) (f : Nat → Q) :
    ∃ i j, 0 < i ∧ 0 < j ∧ i ≠ j ∧ f i = f j := by
  obtain ⟨xs,hx⟩ := hf
  classical
  by_cases h : ∃ i j, 0 < i ∧ 0 < j ∧ i ≠ j ∧ f i = f j
  · exact h
  exfalso
  let ys := List.ofFn fun i : Fin (xs.length+1) => f (i.val+1)
  have hy : ys.Nodup := by
    apply List.nodup_iff_eq_of_getElem_eq.mpr
    intro i j hi hj he
    simp only [ys,List.getElem_ofFn] at he
    by_cases e : i = j
    · exact e
    · exact False.elim (h ⟨i+1,j+1,by omega,by omega,by omega,he⟩)
  have hl := hy.length_le_of_subset (fun a _ => hx a)
  simp [ys] at hl
  omega

/-- The actual solution set on the variable grammar code is not recognized
by *any* finite complete deterministic bottom-up tree automaton. In fact
it suffices that the automaton be correct on the admissible codes. -/
theorem equality_nonregular {α β : Nat} (hα : 0 < α) :
    ¬ ∃ (Q : Type) (A : Algebra Q) (out : Q → Bool),
      finiteStates Q ∧ ∀ n m : Nat, 0 < n → 0 < m →
        (out (A.eval (grammarCode n m)) = true ↔
          equalGrammarSolutions α β (grammarCode n m)) := by
  rintro ⟨Q,A,out,hf,h⟩
  obtain ⟨n,m,hn,hm,hnm,he⟩ := finite_collision hf (fun k => A.eval (variableCode k))
  have hr : A.eval (grammarCode n n) = A.eval (grammarCode m n) := by
    simp only [grammarCode,Algebra.eval,he]
  have yes := (h n n hn hn).mpr ((equal_grammar_iff hα hn hn).mpr rfl)
  rw [hr] at yes
  exact hnm ((equal_grammar_iff hα hm hn).mp ((h m n hm hn).mp yes)).symm

/-- Six finite-state flags suffice to recognize the admissible grammar
encodings (independent positive comb lengths). -/
abbrev CodeState := Bool × Bool × Bool × Bool × Bool × Bool

def codeAlg : Algebra CodeState where
  a := (true,false,true,false,false,false)
  b := (false,true,false,false,false,false)
  f := fun u v =>
    (false,false,u.1 && v.2.2.1,u.1 && v.2.2.1,false,false)
  pair := fun u v => (false,false,false,false,u.2.1 && v.2.2.2.1,
    u.2.2.2.2.1 && v.2.2.2.2.1)
  t := fun _ => (false,false,false,false,false,false)
  l := fun _ => (false,false,false,false,false,false)
  r := fun _ => (false,false,false,false,false,false)

def isComb : Term → Bool
  | .a => true
  | .f .a v => isComb v
  | _ => false

def posComb : Term → Bool
  | .f .a v => isComb v
  | _ => false

def isVarCode : Term → Bool
  | .pair .b v => posComb v
  | _ => false

def isGrammarCode : Term → Bool
  | .pair u v => isVarCode u && isVarCode v
  | _ => false

theorem code_eval (t : Term) : codeAlg.eval t =
    (decide (t = .a),decide (t = .b),isComb t,posComb t,isVarCode t,isGrammarCode t) := by
  induction t with
  | f u v hu hv => cases u <;> simp_all [Algebra.eval,codeAlg,isComb,posComb,isVarCode,isGrammarCode]
  | pair u v hu hv =>
    cases u <;> simp_all [Algebra.eval,codeAlg,isComb,posComb,isVarCode,isGrammarCode]
  | a | b | t | l | r => rfl

theorem isComb_iff (t : Term) : isComb t = true ↔ ∃ n, t = comb n .a := by
  constructor
  · induction t with
    | a => exact fun _ => ⟨0,rfl⟩
    | f u v _ ih =>
      cases u <;> simp [isComb] at *
      intro h
      obtain ⟨n,rfl⟩ := ih h
      exact ⟨n+1,rfl⟩
    | b | t | l | r | pair => simp [isComb]
  · rintro ⟨n,rfl⟩
    induction n with
    | zero => rfl
    | succ n ih => exact ih

theorem posComb_iff (t : Term) : posComb t = true ↔ ∃ n, 0 < n ∧ t = comb n .a := by
  constructor
  · cases t with
    | f u v =>
      cases u <;> simp [posComb]
      intro h
      obtain ⟨n,rfl⟩ := (isComb_iff v).mp h
      exact ⟨n+1,by omega,rfl⟩
    | a | b | pair | t | l | r => simp [posComb]
  · rintro ⟨n,hn,rfl⟩
    cases n with
    | zero => omega
    | succ n => exact (isComb_iff _).mpr ⟨n,rfl⟩

theorem isVarCode_iff (t : Term) :
    isVarCode t = true ↔ ∃ n, 0 < n ∧ t = variableCode n := by
  constructor
  · cases t with
    | pair u v =>
      cases u <;> simp [isVarCode]
      intro h
      obtain ⟨n,hn,rfl⟩ := (posComb_iff v).mp h
      exact ⟨n,hn,rfl⟩
    | a | b | f | t | l | r => simp [isVarCode]
  · rintro ⟨n,hn,rfl⟩
    exact (posComb_iff _).mpr ⟨n,hn,rfl⟩

theorem isGrammarCode_iff (t : Term) :
    isGrammarCode t = true ↔ ∃ n m, 0 < n ∧ 0 < m ∧ t = grammarCode n m := by
  constructor
  · cases t with
    | pair u v =>
      intro h
      change (isVarCode u && isVarCode v) = true at h
      simp only [Bool.and_eq_true] at h
      obtain ⟨hu,hv⟩ := h
      obtain ⟨n,hn,rfl⟩ := (isVarCode_iff u).mp hu
      obtain ⟨m,hm,rfl⟩ := (isVarCode_iff v).mp hv
      exact ⟨n,m,hn,hm,rfl⟩
    | a | b | f | t | l | r => simp [isGrammarCode]
  · rintro ⟨n,m,hn,hm,rfl⟩
    change (isVarCode (variableCode n) && isVarCode (variableCode m)) = true
    simp only [Bool.and_eq_true]
    exact ⟨(isVarCode_iff _).mpr ⟨n,hn,rfl⟩,
      (isVarCode_iff _).mpr ⟨m,hm,rfl⟩⟩

theorem grammarCode_regular : Regular isGrammarCode := by
  refine ⟨CodeState,codeAlg,fun s => s.2.2.2.2.2,?_,?_⟩
  · repeat first | apply finite_prod | exact finite_bool
  · intro t; rw [code_eval]

#print axioms synthesis_iff_arithmetic
#print axioms equality_nonregular
#print axioms grammarCode_regular
#print axioms train_regular
#print axioms test_regular

end ParseTreeSize
