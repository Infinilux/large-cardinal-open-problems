import Computability

namespace ParseTreeSize

/-- Regular tests for fixed comb lengths (hence a fixed parameter value). -/
def fPred (p q : Term → Bool) : Term → Bool
  | .f u v => p u && q v
  | _ => false

def Algebra.fBit {Q R : Type} (A : Algebra Q) (B : Algebra R)
    (p : Q → Bool) (q : R → Bool) : Algebra (Q × R × Bool) where
  a := (A.a,B.a,false)
  b := (A.b,B.b,false)
  f := fun u v => (A.f u.1 v.1,B.f u.2.1 v.2.1,p u.1 && q v.2.1)
  pair := fun u v => (A.pair u.1 v.1,B.pair u.2.1 v.2.1,false)
  t := fun u => (A.t u.1,B.t u.2.1,false)
  l := fun u => (A.l u.1,B.l u.2.1,false)
  r := fun u => (A.r u.1,B.r u.2.1,false)

theorem Algebra.fBit_eval {Q R : Type} (A : Algebra Q) (B : Algebra R)
    (p : Q → Bool) (q : R → Bool) (t : Term) :
    (A.fBit B p q).eval t = (A.eval t,B.eval t,
      fPred (fun u => p (A.eval u)) (fun u => q (B.eval u)) t) := by
  induction t <;> simp_all [Algebra.eval,Algebra.fBit,fPred]

theorem regular_f {p q : Term → Bool} (hp : Regular p) (hq : Regular q) :
    Regular (fPred p q) := by
  obtain ⟨Q,A,p',hf,ha⟩ := hp
  obtain ⟨R,B,q',hg,hb⟩ := hq
  refine ⟨Q × R × Bool,A.fBit B p' q',fun s => s.2.2,
    finite_prod hf (finite_prod hg finite_bool),?_⟩
  intro t; rw [Algebra.fBit_eval]
  cases t <;> simp [fPred,ha,hb]

theorem regular_a : Regular (fun t => decide (t = .a)) := by
  refine ⟨CodeState,codeAlg,Prod.fst,?_,?_⟩
  · repeat first | apply finite_prod | exact finite_bool
  · intro t; rw [code_eval]

theorem regular_b : Regular (fun t => decide (t = .b)) := by
  refine ⟨CodeState,codeAlg,fun s => s.2.1,?_,?_⟩
  · repeat first | apply finite_prod | exact finite_bool
  · intro t; rw [code_eval]

theorem regular_exactComb (n : Nat) : Regular (fun t => decide (t = comb n .a)) := by
  induction n with
  | zero => exact regular_a
  | succ n ih =>
    have h := regular_f regular_a ih
    have e : fPred (fun t => decide (t = .a)) (fun t => decide (t = comb n .a)) =
        (fun t => decide (t = comb (n+1) .a)) := by
      funext t; cases t <;> simp [fPred,comb]
    rwa [e] at h

theorem regular_exactVar (n : Nat) : Regular (fun t => decide (t = variableCode n)) := by
  have h := regular_pair regular_b (regular_exactComb n)
  have e : pairPred (fun t => decide (t = .b)) (fun t => decide (t = comb n .a)) =
      (fun t => decide (t = variableCode n)) := by
    funext t; cases t <;> simp [pairPred,variableCode]
  rwa [e] at h

/-- Regular meta-list with a required value for one parameter position.
All other lengths remain independently positive. -/
def fixedList (n : Nat) : (k : Nat) → Fin k → Term → Bool
  | k+1, i => Fin.cases (pairPred (fun t => decide (t=variableCode (n+1))) (metaList k))
      (fun j => pairPred isVarCode (fixedList n k j)) i

theorem fixedList_regular (n k : Nat) (i : Fin k) : Regular (fixedList n k i) := by
  induction k with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · exact regular_pair (regular_exactVar (n+1)) (metaList_regular k)
    · have hv : Regular isVarCode := by
        refine ⟨CodeState,codeAlg,fun s => s.2.2.2.2.1,?_,?_⟩
        · repeat first | apply finite_prod | exact finite_bool
        · intro t; rw [code_eval]
      simpa only [fixedList,Fin.cases_succ] using regular_pair hv (ih j)

theorem variableCode_inj {n m : Nat} (h : variableCode n=variableCode m) : n=m := by
  simp only [variableCode,Term.pair.injEq,true_and] at h
  exact comb_injective h

theorem isVarCode_pos (n : Nat) : isVarCode (variableCode n) = true ↔ 0<n := by
  constructor
  · intro h
    obtain ⟨m,hm,he⟩ := (isVarCode_iff _).mp h
    rwa [variableCode_inj he]
  · intro hn
    exact (isVarCode_iff _).mpr ⟨n,hn,rfl⟩

theorem metaList_values (ns : List Nat) :
    metaList ns.length (wordList ns) = true ↔ ∀ n ∈ ns, 0 < n := by
  induction ns with
  | nil => simp [metaList,wordList]
  | cons n ns ih =>
    simp only [List.length_cons,metaList,wordList,pairPred,Bool.and_eq_true,isVarCode_pos,ih]
    simp

theorem fixedList_values (n k : Nat) (i : Fin k) (a : Fin k → Nat) :
    fixedList n k i (wordList (List.ofFn a)) = true ↔ (∀ j, 0 < a j) ∧ a i = n+1 := by
  induction k with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    rw [List.ofFn_succ]
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [fixedList,Fin.cases_zero,wordList,pairPred,Bool.and_eq_true,decide_eq_true_eq]
      have hm : metaList k (wordList (List.ofFn fun j : Fin k => a j.succ)) = true ↔
          ∀ j : Fin k, 0 < a j.succ := by
        have h := metaList_values (List.ofFn fun j : Fin k => a j.succ)
        simpa [List.mem_ofFn] using h
      rw [hm]
      constructor
      · rintro ⟨he,ha⟩
        have h := variableCode_inj he
        exact ⟨fun j => Fin.cases (by omega) ha j,h⟩
      · rintro ⟨ha,he⟩
        rw [he]
        exact ⟨rfl,fun j => ha j.succ⟩
    · simp only [fixedList,Fin.cases_succ,wordList,pairPred,Bool.and_eq_true,isVarCode_pos]
      rw [ih j (fun i => a i.succ)]
      constructor
      · rintro ⟨h0,hs,hj⟩
        exact ⟨fun j => Fin.cases h0 hs j,hj⟩
      · rintro ⟨ha,hj⟩
        exact ⟨ha 0,fun i => ha i.succ,hj⟩

def fixedMeta {v : Nat} (e : Nat) (x : Fin v) (n : Nat) : Term → Bool :=
  pairPred (fixedList n v x) (metaList e)

theorem fixedMeta_regular {v : Nat} (e : Nat) (x : Fin v) (n : Nat) :
    Regular (fixedMeta e x n) :=
  regular_pair (fixedList_regular n v x) (metaList_regular e)

theorem fixedMeta_values {v e : Nat} (x : Fin v) (n : Nat)
    (a : Fin v → Nat) (m : Fin e → Nat) :
    fixedMeta e x n (encodeGrammar a m) = true ↔
      (∀ i, 0 < a i) ∧ a x=n+1 ∧ (∀ i, 0 < m i) := by
  simp only [fixedMeta,encodeGrammar,pairPred,Bool.and_eq_true,fixedList_values]
  have hm : metaList e (wordList (List.ofFn m)) = true ↔ ∀ i, 0 < m i := by
    have h := metaList_values (List.ofFn m)
    simpa [List.mem_ofFn] using h
  rw [hm]
  exact and_assoc

/-- Only the parameter word in the regular meta-grammar varies with n;
the fixed list of equations and learning instances does not. -/
def fixedSynthesis {v : Nat} (es : List (Equation v)) (x : Fin v)
    (α β n : Nat) : Prop :=
  ∃ (a : Fin v → Nat) (m : Fin es.length → Nat),
    fixedMeta es.length x n (encodeGrammar a m) = true ∧
    allSolvedBool α β (grammarComparisons es a m) = true

theorem fixedSynthesis_iff {v : Nat} (es : List (Equation v)) (x : Fin v)
    {α β : Nat} (ha : 0 < α) (n : Nat) :
    fixedSynthesis es x α β n ↔
      ∃ a : Fin v → Nat, (∀ i, 0 < a i) ∧ a x=n+1 ∧ (∀ e ∈ es,e.holds a) := by
  constructor
  · rintro ⟨a,m,hmeta,hs⟩
    obtain ⟨ap,hx,mp⟩ := (fixedMeta_values x n a m).mp hmeta
    have ht := (allSolvedBool_iff α β _).mp hs
    refine ⟨a,ap,hx,?_⟩
    intro e he
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp he
    apply Equation.comparisons_sound a (m j) _ ha
    intro c hc
    have hm := (mem_grammarComparisons es a m c).mpr ⟨j,hc⟩
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hm
    apply (both_solved_iff α β _ i (Equation.comparisons_valid a (mp j) _ _ hc)).mp
    exact ⟨ht i true,ht i false⟩
  · rintro ⟨a,ap,hx,hs⟩
    let m := fun i : Fin es.length => (es.get i).aux a
    refine ⟨a,m,(fixedMeta_values x n a m).mpr
        ⟨ap,hx,fun i => Equation.aux_pos ap _⟩,?_⟩
    apply (allSolvedBool_iff α β _).mpr
    intro i s
    have hm := List.get_mem (grammarComparisons es a m) i
    obtain ⟨j,hj⟩ := (mem_grammarComparisons es a m _).mp hm
    have hv := Equation.comparisons_valid a (Equation.aux_pos ap (es.get j)) _ _ hj
    have he := Equation.comparisons_complete a (es.get j) (β := β) ha (hs _ (List.get_mem es j)) _ hj
    have hh := (both_solved_iff α β _ i hv).mpr he
    cases s
    · exact hh.2
    · exact hh.1

/-- Parameterized polynomial-to-DSL reduction. The compiled circuit is
fixed; the selected input word has length n+1. -/
theorem fixed_polynomial_synthesis {v : Nat} (p q : NatExpr v) (x : Fin v)
    {α β : Nat} (ha : 0 < α) (n : Nat) :
    fixedSynthesis (polynomialCircuit p q)
      (wire (p.toPositiveEq q).1 (p.toPositiveEq q).2 (.var x)) α β n ↔
      ∃ a : Fin v → Nat, a x=n ∧ p.eval a=q.eval a := by
  rw [fixedSynthesis_iff _ _ ha,polynomialCircuit,positive_circuit_fixed]
  constructor
  · rintro ⟨b,hb,hx,h⟩
    let a := fun y => b y - 1
    have ea : (fun y => a y+1) = b := by
      funext y
      have := hb y
      dsimp [a]; omega
    refine ⟨a,by dsimp [a]; omega,?_⟩
    apply (positive_eq_correct a p q).mp
    rwa [ea]
  · rintro ⟨a,hx,h⟩
    exact ⟨fun y => a y+1,fun y => Nat.succ_pos _,by simp [hx],(positive_eq_correct a p q).mpr h⟩

/-- Precisely the one instance of the classical DPRM theorem needed:
the explicitly semidecidable self-acceptance set has a fixed natural
polynomial representation. The theorem itself is external to this library. -/
def DPRM_SelfAcceptance : Prop :=
  ∃ (v : Nat) (p q : NatExpr (v+1)), ∀ n,
    selfAccept n ↔ ∃ a : Fin (v+1) → Nat, a 0=n ∧ p.eval a=q.eval a

/-- From the single external DPRM instance and the proved diagonal theorem,
the fixed learning/circuit family has no total decision machine. There is
no hidden assumption of undecidability of the DSL problem. -/
theorem fixed_DSL_undecidable (hd : DPRM_SelfAcceptance) {α β : Nat} (ha : 0 < α) :
    ∃ (v : Nat) (es : List (Equation v)) (x : Fin v),
      ¬ MachineDecides (fixedSynthesis es x α β) := by
  obtain ⟨v,p,q,hp⟩ := hd
  let es := polynomialCircuit p q
  let x := wire (p.toPositiveEq q).1 (p.toPositiveEq q).2 (.var 0)
  have h : ¬ MachineDecides (fixedSynthesis es x α β) := by
    intro hd'
    apply selfAccept_undecidable
    obtain ⟨m,hm⟩ := hd'
    refine ⟨m,?_⟩
    intro n
    obtain ⟨f,b,he,hb⟩ := hm n
    exact ⟨f,b,he,hb.trans ((fixed_polynomial_synthesis p q 0 ha n).trans (hp n).symm)⟩
  exact ⟨_,es,x,h⟩

#print axioms fixed_polynomial_synthesis
#print axioms fixedMeta_regular
#print axioms fixed_DSL_undecidable


theorem fixedList_sub_meta (n k : Nat) (i : Fin k) (t : Term)
    (h : fixedList n k i t = true) : metaList k t = true := by
  induction k generalizing t with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    revert h
    refine Fin.cases ?_ (fun j => ?_) i
    · cases t <;> simp only [fixedList,Fin.cases_zero,pairPred,metaList,Bool.and_eq_true,
        decide_eq_true_eq,Bool.false_eq_true] <;> try solve | intro h; contradiction
      intro h
      obtain ⟨rfl,hr⟩ := h
      exact ⟨(isVarCode_pos _).mpr (Nat.succ_pos n),hr⟩
    · cases t <;> simp only [fixedList,Fin.cases_succ,pairPred,metaList,Bool.and_eq_true] <;> try solve | intro h; contradiction
      rintro ⟨hl,hr⟩
      exact ⟨hl,ih j _ hr⟩

/-- Exact admissible meta-language, not merely correctness on encoded inputs. -/
theorem fixedMeta_iff {v e : Nat} (x : Fin v) (n : Nat) (t : Term) :
    fixedMeta e x n t = true ↔
      ∃ (a : Fin v → Nat) (m : Fin e → Nat),
        (∀ i, 0 < a i) ∧ a x=n+1 ∧ (∀ i, 0 < m i) ∧ t=encodeGrammar a m := by
  constructor
  · intro h
    have hg : metaGrammar v e t = true := by
      cases t <;> simp only [fixedMeta,pairPred,Bool.and_eq_true] at h <;> try contradiction
      case pair u w =>
        change (metaList v u && metaList e w) = true
        simp only [Bool.and_eq_true]
        exact ⟨fixedList_sub_meta n v x u h.1,h.2⟩
    obtain ⟨a,m,_,_,rfl⟩ := (metaGrammar_iff v e t).mp hg
    obtain ⟨ha,hx,hm⟩ := (fixedMeta_values x n a m).mp h
    exact ⟨a,m,ha,hx,hm,rfl⟩
  · rintro ⟨a,m,ha,hx,hm,rfl⟩
    exact (fixedMeta_values x n a m).mpr ⟨ha,hx,hm⟩

/-- Bounded finite enumeration of all assignments, with executable values. -/
def assignments (bound : Nat) : (v : Nat) → List (Fin v → Nat)
  | 0 => [Fin.elim0]
  | v+1 => (List.range bound).flatMap fun n =>
    (assignments bound v).map fun a => Fin.cases n a

theorem assignments_cover {v bound : Nat} (a : Fin v → Nat)
    (ha : ∀ i, a i < bound) : a ∈ assignments bound v := by
  induction v with
  | zero =>
    simp [assignments]
    funext i; exact Fin.elim0 i
  | succ v ih =>
    simp only [assignments,List.mem_flatMap,List.mem_map,List.mem_range]
    refine ⟨a 0,ha 0,fun i => a i.succ,ih _ (fun i => ha i.succ),?_⟩
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> rfl

theorem assignment_bound {v : Nat} (a : Fin v → Nat) :
    ∃ bound : Nat, ∀ i, a i < bound := by
  induction v with
  | zero => exact ⟨1,fun i => Fin.elim0 i⟩
  | succ v ih =>
    obtain ⟨b,hb⟩ := ih (fun i => a i.succ)
    refine ⟨a 0 + b + 1,fun i => ?_⟩
    refine Fin.cases ?_ (fun j => ?_) i
    · omega
    · have := hb j; omega

/-- The stage predicate for the fixed-input family: enumerate bounded
length tuples and run the already proved exact finite candidate solver. -/
def fixedSynthesisStage {v : Nat} (es : List (Equation v)) (x : Fin v)
    (α β n bound : Nat) : Bool :=
  (assignments bound v).any fun a =>
    (assignments bound es.length).any fun m =>
      fixedMeta es.length x n (encodeGrammar a m) &&
        allSolvedBool α β (grammarComparisons es a m)

theorem fixedSynthesis_stage_iff {v : Nat} (es : List (Equation v)) (x : Fin v)
    (α β n : Nat) : fixedSynthesis es x α β n ↔
      ∃ bound, fixedSynthesisStage es x α β n bound = true := by
  constructor
  · rintro ⟨a,m,ha,hm⟩
    obtain ⟨ba,hba⟩ := assignment_bound a
    obtain ⟨bm,hbm⟩ := assignment_bound m
    refine ⟨ba+bm,?_⟩
    simp only [fixedSynthesisStage,List.any_eq_true,Bool.and_eq_true]
    exact ⟨a,assignments_cover a (fun i => by have := hba i; omega),
      m,assignments_cover m (fun i => by have := hbm i; omega),ha,hm⟩
  · rintro ⟨b,hb⟩
    simp only [fixedSynthesisStage,List.any_eq_true,Bool.and_eq_true] at hb
    obtain ⟨a,_,m,_,ha,hm⟩ := hb
    exact ⟨a,m,ha,hm⟩

/-- Every unary predicate with a fixed Diophantine representation reduces
by the identity input map to one fixed circuit's meta-grammar family. This
is the exact universal reduction needed for r.e.-hardness via DPRM. -/
def DiophantinePredicate (s : Nat → Prop) : Prop :=
  ∃ (v : Nat) (p q : NatExpr (v+1)), ∀ n,
    s n ↔ ∃ a : Fin (v+1) → Nat, a 0=n ∧ p.eval a=q.eval a

theorem diophantine_fixed_family (s : Nat → Prop) (hd : DiophantinePredicate s)
    {α β : Nat} (ha : 0 < α) :
    ∃ (v : Nat) (es : List (Equation v)) (x : Fin v),
      ∀ n, s n ↔ fixedSynthesis es x α β n := by
  obtain ⟨v,p,q,hp⟩ := hd
  exact ⟨_,polynomialCircuit p q,wire _ _ (.var 0),fun n =>
    (hp n).trans (fixed_polynomial_synthesis p q 0 ha n).symm⟩

/-- Exact fixed family is both undecidable and enumerable, using just the
external Diophantine representation of the explicit diagonal set. -/
theorem fixed_DSL_effective_boundary (hd : DPRM_SelfAcceptance) {α β : Nat}
    (ha : 0 < α) :
    ∃ (v : Nat) (es : List (Equation v)) (x : Fin v),
      (¬ MachineDecides (fixedSynthesis es x α β)) ∧
      (∀ n, fixedSynthesis es x α β n ↔ ∃ b, fixedSynthesisStage es x α β n b = true) := by
  obtain ⟨v,es,x,h⟩ := fixed_DSL_undecidable hd ha
  exact ⟨v,es,x,h,fixedSynthesis_stage_iff es x α β⟩

#print axioms fixedMeta_iff
#print axioms diophantine_fixed_family
#print axioms fixed_DSL_effective_boundary

end ParseTreeSize
