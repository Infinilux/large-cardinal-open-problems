import Automata

namespace ParseTreeSize

/-- Direct finite enumeration of all actual parses, including mixed P choices. -/
def vParses (n : Nat) : List Parse := [vlo,vhi n]

theorem mem_vParses (n : Nat) (p : Parse) : p ∈ vParses n ↔ VDeriv n p := by
  constructor
  · simp [vParses]
    rintro (rfl | rfl)
    · exact .low
    · exact .high
  · intro h; cases h <;> simp [vParses]

def sidesParses (n : Nat) : Nat → List Parse
  | 0 => [⟨.a,0⟩]
  | m+1 => (vParses n).flatMap fun v =>
    (sidesParses n m).map fun p => ⟨.f v.term p.term,v.expansions+p.expansions⟩

theorem mem_sidesParses (n m : Nat) (p : Parse) :
    p ∈ sidesParses n m ↔ Sides n m p := by
  induction m generalizing p with
  | zero =>
    constructor
    · simp [sidesParses]; rintro rfl; exact .nil
    · intro h; cases h; simp [sidesParses]
  | succ m ih =>
    simp only [sidesParses,List.mem_flatMap,List.mem_map,mem_vParses,ih]
    constructor
    · rintro ⟨v,hv,q,hq,rfl⟩; exact .cons hv hq
    · intro h; cases h with
      | @cons _ v q hv hq => exact ⟨v,hv,q,hq,rfl⟩

def Body.parses : Body → List Parse
  | .Z => [z]
  | .V n => vParses n
  | .P n m => (sidesParses n m).map fun p => ⟨p.term,p.expansions+1⟩
  | .pair u v => u.parses.flatMap fun p => v.parses.map (pairParse p)

theorem Body.mem_parses (b : Body) (p : Parse) : p ∈ b.parses ↔ b.derives p := by
  induction b generalizing p with
  | Z => simp [Body.parses,Body.derives]
  | V n => exact mem_vParses n p
  | P n m =>
    simp [Body.parses,Body.derives,PDeriv,mem_sidesParses,eq_comm]
  | pair u v hu hv =>
    simp [Body.parses,Body.derives,hu,hv,eq_comm]

def startParses (cs : List Comparison) : List Parse :=
  (List.finRange cs.length).flatMap fun i =>
    ([true,false] : List Bool).flatMap fun s =>
      (((cs.get i).side s).body.parses).map (wrap i.val s)

theorem mem_startParses (cs : List Comparison) (p : Parse) :
    p ∈ startParses cs ↔ startDerives cs p := by
  simp only [startParses,List.mem_flatMap,List.mem_map,Body.mem_parses,startDerives]
  constructor
  · rintro ⟨i,_,s,_,q,hq,rfl⟩; exact ⟨i,s,q,hq,rfl⟩
  · rintro ⟨i,s,q,hq,rfl⟩
    exact ⟨i,by simp,s,by cases s <;> simp,q,hq,rfl⟩

/-- An executable test of a fixed grammar and example. -/
def solvedBool (α β : Nat) (cs : List Comparison) (i : Fin cs.length) (s : Bool) : Bool :=
  (startParses cs).any fun p =>
    train cs i p.term && test cs i s p.term &&
      (startParses cs).all fun q =>
        !(train cs i q.term && !(test cs i s q.term)) ||
          decide (p.cost α β ≤ q.cost α β)

theorem solvedBool_iff (α β : Nat) (cs : List Comparison) (i : Fin cs.length) (s : Bool) :
    solvedBool α β cs i s = true ↔ solved α β cs i s := by
  simp only [solvedBool,List.any_eq_true,List.all_eq_true,mem_startParses,
    Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,solved]
  constructor
  · rintro ⟨p,dp,⟨tp,sp⟩,hp⟩
    refine ⟨p,dp,tp,sp,?_⟩
    intro q dq tq sq
    have e := hp q dq
    simpa [tq,sq] using e
  · rintro ⟨p,dp,tp,sp,hp⟩
    refine ⟨p,dp,⟨tp,sp⟩,?_⟩
    intro q dq
    cases hq : train cs i q.term <;> cases sq : test cs i s q.term <;>
      simp_all

/-- A complete finite-state test for a pair whose left and right subtrees
satisfy given regular predicates. -/
def pairPred (p q : Term → Bool) : Term → Bool
  | .pair u v => p u && q v
  | _ => false

def Algebra.pairBit {Q R : Type} (A : Algebra Q) (B : Algebra R)
    (p : Q → Bool) (q : R → Bool) : Algebra (Q × R × Bool) where
  a := (A.a,B.a,false)
  b := (A.b,B.b,false)
  f := fun u v => (A.f u.1 v.1,B.f u.2.1 v.2.1,false)
  pair := fun u v => (A.pair u.1 v.1,B.pair u.2.1 v.2.1,p u.1 && q v.2.1)
  t := fun u => (A.t u.1,B.t u.2.1,false)
  l := fun u => (A.l u.1,B.l u.2.1,false)
  r := fun u => (A.r u.1,B.r u.2.1,false)

theorem Algebra.pairBit_eval {Q R : Type} (A : Algebra Q) (B : Algebra R)
    (p : Q → Bool) (q : R → Bool) (t : Term) :
    (A.pairBit B p q).eval t = (A.eval t,B.eval t,
      pairPred (fun u => p (A.eval u)) (fun u => q (B.eval u)) t) := by
  induction t <;> simp_all [Algebra.eval,Algebra.pairBit,pairPred]

theorem regular_pair {p q : Term → Bool} (hp : Regular p) (hq : Regular q) :
    Regular (pairPred p q) := by
  obtain ⟨Q,A,p',hf,ha⟩ := hp
  obtain ⟨R,B,q',hg,hb⟩ := hq
  refine ⟨Q × R × Bool,A.pairBit B p' q',fun s => s.2.2,
    finite_prod hf (finite_prod hg finite_bool),?_⟩
  intro t; rw [Algebra.pairBit_eval]
  cases t <;> simp [pairPred,ha,hb]

def wordList : List Nat → Term
  | [] => .a
  | n::ns => .pair (variableCode n) (wordList ns)

def metaList : Nat → Term → Bool
  | 0 => fun t => decide (t = .a)
  | k+1 => pairPred isVarCode (metaList k)

theorem metaList_regular (k : Nat) : Regular (metaList k) := by
  induction k with
  | zero =>
    refine ⟨CodeState,codeAlg,Prod.fst,?_,?_⟩
    · repeat first | apply finite_prod | exact finite_bool
    · intro t; rw [code_eval]; rfl
  | succ k ih =>
    have hv : Regular isVarCode := by
      refine ⟨CodeState,codeAlg,fun s => s.2.2.2.2.1,?_,?_⟩
      · repeat first | apply finite_prod | exact finite_bool
      · intro t; rw [code_eval]
    exact regular_pair hv ih

theorem metaList_iff (k : Nat) (u : Term) :
    metaList k u = true ↔
      ∃ ns : List Nat, ns.length = k ∧ (∀ n ∈ ns, 0 < n) ∧ u = wordList ns := by
  induction k generalizing u with
  | zero =>
    constructor
    · intro h; have hu : u = .a := decide_eq_true_eq.mp h
      exact ⟨[],rfl,by simp,hu⟩
    · rintro ⟨ns,hn,_,rfl⟩
      cases ns <;> simp_all [wordList,metaList]
  | succ k ih =>
    constructor
    · cases u with
      | pair l r =>
        intro h
        change (isVarCode l && metaList k r) = true at h
        simp only [Bool.and_eq_true] at h
        obtain ⟨n,hn,rfl⟩ := (isVarCode_iff l).mp h.1
        obtain ⟨ns,hl,hp,rfl⟩ := (ih r).mp h.2
        exact ⟨n::ns,by simp [hl],by simpa [hn] using hp,rfl⟩
      | a | b | f | t | l | r => simp [metaList,pairPred]
    · rintro ⟨ns,hl,hp,rfl⟩
      cases ns with
      | nil => simp at hl
      | cons n ns =>
        change (isVarCode (variableCode n) && metaList k (wordList ns)) = true
        simp only [Bool.and_eq_true]
        exact ⟨(isVarCode_iff _).mpr ⟨n,hp n (by simp),rfl⟩,
          (ih _).mpr ⟨ns,by simpa using hl,fun m hm => hp m (by simp [hm]),rfl⟩⟩

/-- The two independent lists of variable and auxiliary RHS lengths encode
the entirety of the varying grammar data. Fixed rule names, the circuit
and fixed wrapper productions are reconstructed from the specified system. -/
def metaGrammar (v e : Nat) : Term → Bool :=
  pairPred (metaList v) (metaList e)

def encodeGrammar {v e : Nat} (a : Fin v → Nat) (m : Fin e → Nat) : Term :=
  .pair (wordList (List.ofFn a)) (wordList (List.ofFn m))

theorem metaGrammar_regular (v e : Nat) : Regular (metaGrammar v e) :=
  regular_pair (metaList_regular v) (metaList_regular e)

theorem metaGrammar_iff (v e : Nat) (t : Term) :
    metaGrammar v e t = true ↔
      ∃ (a : Fin v → Nat) (m : Fin e → Nat),
        (∀ x, 0 < a x) ∧ (∀ x, 0 < m x) ∧ t = encodeGrammar a m := by
  constructor
  · cases t with
    | pair u w =>
      intro h
      change (metaList v u && metaList e w) = true at h
      simp only [Bool.and_eq_true] at h
      obtain ⟨as,ha,hap,rfl⟩ := (metaList_iff v u).mp h.1
      obtain ⟨ms,hm,hmp,rfl⟩ := (metaList_iff e w).mp h.2
      subst v; subst e
      refine ⟨as.get,ms.get,fun x => hap _ (List.get_mem _ x),
        fun x => hmp _ (List.get_mem _ x),?_⟩
      have ea : List.ofFn as.get = as := List.ofFn_getElem
      have em : List.ofFn ms.get = ms := List.ofFn_getElem
      rw [encodeGrammar,ea,em]
    | a | b | f | t | l | r => simp [metaGrammar,pairPred]
  · rintro ⟨a,m,ap,mp,rfl⟩
    change (metaList v (wordList (List.ofFn a)) &&
      metaList e (wordList (List.ofFn m))) = true
    simp only [Bool.and_eq_true]
    constructor
    · apply (metaList_iff _ _).mpr
      refine ⟨List.ofFn a,by simp,?_,rfl⟩
      intro n hn
      obtain ⟨x,rfl⟩ := List.mem_ofFn.mp hn
      exact ap x
    · apply (metaList_iff _ _).mpr
      refine ⟨List.ofFn m,by simp,?_,rfl⟩
      intro n hn
      obtain ⟨x,rfl⟩ := List.mem_ofFn.mp hn
      exact mp x

#print axioms metaGrammar_iff
#print axioms metaGrammar_regular
#print axioms solvedBool_iff


def Class.lowFlag : Class → Bool
  | .high _ => false
  | .lowP _ _ => true

def flagAccept (b : Bool) : Term → Bool := if b then nonemptyLow else noB

theorem Class.accept_flag (c : Class) : c.accept = flagAccept c.lowFlag := by
  cases c <;> rfl

def Comparison.flags (c : Comparison) := (c.left.lowFlag,c.right.lowFlag)

def Equation.flags {v : Nat} : Equation v → List (Bool × Bool)
  | .mul _ _ _ => [(true,false),(false,false)]
  | _ => [(false,false)]

theorem Equation.comparisons_flags {v : Nat} (e : Equation v) (a : Fin v → Nat) (m : Nat) :
    (e.comparisons a m).map Comparison.flags = e.flags := by
  cases e <;> rfl

/-- The finite sequence of training/test conditions is determined by the
arithmetic system alone, *not* by any unknown candidate comb length. -/
theorem grammarComparisons_flags {v : Nat} (es : List (Equation v))
    (a : Fin v → Nat) (m : Fin es.length → Nat) :
    (grammarComparisons es a m).map Comparison.flags =
      (List.ofFn fun i => (es.get i).flags).flatten := by
  simp only [grammarComparisons,List.map_flatten,List.map_ofFn,Function.comp_def,
    Equation.comparisons_flags]

theorem fixed_examples {v : Nat} (es : List (Equation v))
    (a a' : Fin v → Nat) (m m' : Fin es.length → Nat) :
    (grammarComparisons es a m).map Comparison.flags =
      (grammarComparisons es a' m').map Comparison.flags := by
  rw [grammarComparisons_flags,grammarComparisons_flags]

def allSolvedBool (α β : Nat) (cs : List Comparison) : Bool :=
  (List.finRange cs.length).all fun i =>
    solvedBool α β cs i true && solvedBool α β cs i false

theorem allSolvedBool_iff (α β : Nat) (cs : List Comparison) :
    allSolvedBool α β cs = true ↔ ∀ i s, solved α β cs i s := by
  simp only [allSolvedBool,List.all_eq_true,Bool.and_eq_true,List.mem_finRange,
    true_implies,solvedBool_iff]
  constructor
  · intro h i s; cases s
    · exact (h i).2
    · exact (h i).1
  · intro h i; exact ⟨h i true,h i false⟩

/-- Existence of a successful grammar from the regular meta-language.
The code records all lengths, so this also supplies a finite candidate
representation for effective enumeration. -/
def successfulCode {v : Nat} (es : List (Equation v)) (α β : Nat) (t : Term) : Prop :=
  ∃ (a : Fin v → Nat) (m : Fin es.length → Nat),
    t = encodeGrammar a m ∧ allSolvedBool α β (grammarComparisons es a m) = true

theorem regular_meta_reduction {v : Nat} (es : List (Equation v))
    {α β : Nat} (hα : 0 < α) :
    (∃ (a : Fin v → Nat) (m : Fin es.length → Nat),
      metaGrammar v es.length (encodeGrammar a m) = true ∧
      allSolvedBool α β (grammarComparisons es a m) = true)
    ↔ positiveSatisfiable es := by
  rw [← synthesis_iff_arithmetic (β := β) hα, synthSatisfiable]
  have codePos : ∀ (a : Fin v → Nat) (m : Fin es.length → Nat),
      metaGrammar v es.length (encodeGrammar a m) = true ↔
        (∀ x, 0 < a x) ∧ (∀ x, 0 < m x) := by
    intro a m
    constructor
    · intro h
      change (metaList v (wordList (List.ofFn a)) &&
        metaList es.length (wordList (List.ofFn m))) = true at h
      simp only [Bool.and_eq_true] at h
      have wordPos : ∀ ns : List Nat, metaList ns.length (wordList ns) = true →
          ∀ n ∈ ns, 0 < n := by
        intro ns
        induction ns with
        | nil => simp
        | cons n ns ih =>
          change (isVarCode (variableCode n) && metaList ns.length (wordList ns)) = true → _
          simp only [Bool.and_eq_true]
          intro hh x hx
          have hn : 0 < n := by
            obtain ⟨k,hk,he⟩ := (isVarCode_iff _).mp hh.1
            have ec : n = k := by
              simp only [variableCode,Term.pair.injEq,true_and] at he
              exact comb_injective he
            omega
          rcases List.mem_cons.mp hx with rfl | hx
          · exact hn
          · exact ih hh.2 x hx
      have ha : metaList (List.ofFn a).length (wordList (List.ofFn a)) = true := by
        simpa only [List.length_ofFn] using h.1
      have hm : metaList (List.ofFn m).length (wordList (List.ofFn m)) = true := by
        simpa only [List.length_ofFn] using h.2
      exact ⟨fun x => wordPos _ ha _ (List.mem_ofFn.mpr ⟨x,rfl⟩),
        fun x => wordPos _ hm _ (List.mem_ofFn.mpr ⟨x,rfl⟩)⟩
    · rintro ⟨ha,hm⟩
      exact (metaGrammar_iff _ _ _).mpr ⟨a,m,ha,hm,rfl⟩
  constructor
  · rintro ⟨a,m,hmeta,hs⟩
    obtain ⟨ha,hm⟩ := (codePos a m).mp hmeta
    exact ⟨a,m,ha,hm,(allSolvedBool_iff _ _ _).mp hs⟩
  · rintro ⟨a,m,ha,hm,hs⟩
    exact ⟨a,m,(codePos a m).mpr ⟨ha,hm⟩,(allSolvedBool_iff _ _ _).mpr hs⟩

#print axioms regular_meta_reduction
#print axioms fixed_examples
#print axioms allSolvedBool_iff

end ParseTreeSize
