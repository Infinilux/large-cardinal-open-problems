import FiniteGrammar

namespace ParseTreeSize

/-- Expressions for the natural polynomial equations appearing in DPRM. -/
inductive NatExpr (v : Nat) where
  | const (n : Nat)
  | var (x : Fin v)
  | add (p q : NatExpr v)
  | mul (p q : NatExpr v)

def NatExpr.eval {v : Nat} (a : Fin v → Nat) : NatExpr v → Nat
  | .const n => n
  | .var x => a x
  | .add p q => p.eval a + q.eval a
  | .mul p q => p.eval a * q.eval a

/-- Positive expressions have no subtraction or zero constants. -/
inductive PosExpr (v : Nat) where
  | const (n : Nat)
  | var (x : Fin v)
  | add (p q : PosExpr v)
  | mul (p q : PosExpr v)
  deriving DecidableEq

/-- A literal n in this syntax means n+1. -/
def PosExpr.eval {v : Nat} (a : Fin v → Nat) : PosExpr v → Nat
  | .const n => n+1
  | .var x => a x
  | .add p q => p.eval a + q.eval a
  | .mul p q => p.eval a * q.eval a

theorem PosExpr.eval_pos {v : Nat} {a : Fin v → Nat} (ha : ∀ x, 0 < a x) (p : PosExpr v) :
    0 < p.eval a := by
  induction p with
  | const n => simp [PosExpr.eval]
  | var x => exact ha x
  | add p q hp hq => simp [PosExpr.eval]; omega
  | mul p q hp hq => exact Nat.mul_pos hp hq

/-- Interpret a nonnegative expression as a difference of two positive
expressions in shifted variables. No integer subtraction is used in the
compiled circuit. -/
def NatExpr.split {v : Nat} : NatExpr v → PosExpr v × PosExpr v
  | .const n => (.const n,.const 0)
  | .var x => (.var x,.const 0)
  | .add p q => (.add p.split.1 q.split.1,.add p.split.2 q.split.2)
  | .mul p q =>
    (.add (.mul p.split.1 q.split.1) (.mul p.split.2 q.split.2),
     .add (.mul p.split.1 q.split.2) (.mul p.split.2 q.split.1))

theorem NatExpr.split_correct {v : Nat} (p : NatExpr v) (a : Fin v → Nat) :
    p.split.1.eval (fun x => a x + 1) =
      p.split.2.eval (fun x => a x + 1) + p.eval a := by
  induction p with
  | const n => simp [NatExpr.split,PosExpr.eval,NatExpr.eval]; omega
  | var x => simp [NatExpr.split,PosExpr.eval,NatExpr.eval]; omega
  | add p q hp hq =>
    simp only [NatExpr.split,PosExpr.eval,NatExpr.eval,hp,hq]; omega
  | mul p q hp hq =>
    simp only [NatExpr.split,PosExpr.eval,NatExpr.eval,hp,hq,Nat.mul_add,Nat.add_mul]
    omega

def NatExpr.toPositiveEq {v : Nat} (p q : NatExpr v) : PosExpr v × PosExpr v :=
  (.add p.split.1 q.split.2,.add q.split.1 p.split.2)

theorem positive_eq_correct {v : Nat} (a : Fin v → Nat) (p q : NatExpr v) :
    (p.toPositiveEq q).1.eval (fun x => a x+1) =
      (p.toPositiveEq q).2.eval (fun x => a x+1) ↔ p.eval a = q.eval a := by
  simp only [NatExpr.toPositiveEq,PosExpr.eval,NatExpr.split_correct]
  omega

theorem positive_shift_satisfiable {v : Nat} (p q : NatExpr v) :
    (∃ a : Fin v → Nat, p.eval a = q.eval a) ↔
      (∃ b : Fin v → Nat, (∀ x, 0 < b x) ∧
        (p.toPositiveEq q).1.eval b = (p.toPositiveEq q).2.eval b) := by
  constructor
  · rintro ⟨a,h⟩
    exact ⟨fun x => a x+1,fun x => Nat.succ_pos (a x),(positive_eq_correct a p q).mpr h⟩
  · rintro ⟨b,hb,h⟩
    let a := fun x => b x - 1
    have e : (fun x => a x+1) = b := by
      funext x
      have := hb x
      dsimp [a]; omega
    apply Exists.intro a
    apply (positive_eq_correct a p q).mp
    rw [e]; exact h

#print axioms positive_shift_satisfiable


/-- One wire for every subexpression (equal subexpressions may share a wire). -/
def PosExpr.subterms {v : Nat} (p : PosExpr v) : List (PosExpr v) :=
  match p with
  | .add u w | .mul u w => p :: (u.subterms ++ w.subterms)
  | _ => [p]

theorem PosExpr.mem_subterms {v : Nat} (p : PosExpr v) : p ∈ p.subterms := by
  cases p <;> simp [subterms]

theorem PosExpr.subterms_trans {v : Nat} {p t u : PosExpr v}
    (ht : t ∈ p.subterms) (hu : u ∈ t.subterms) : u ∈ p.subterms := by
  induction p with
  | const n => simp [subterms] at ht; subst t; exact hu
  | var x => simp [subterms] at ht; subst t; exact hu
  | add p q hp hq =>
    simp only [subterms,List.mem_cons,List.mem_append] at ht ⊢
    rcases ht with rfl | h | h
    · exact (by simpa only [subterms,List.mem_cons,List.mem_append] using hu)
    · exact Or.inr (Or.inl (hp h))
    · exact Or.inr (Or.inr (hq h))
  | mul p q hp hq =>
    simp only [subterms,List.mem_cons,List.mem_append] at ht ⊢
    rcases ht with rfl | h | h
    · exact (by simpa only [subterms,List.mem_cons,List.mem_append] using hu)
    · exact Or.inr (Or.inl (hp h))
    · exact Or.inr (Or.inr (hq h))

/-- Finite list containing all wires, including even unused input variables. -/
def circuitTerms {v : Nat} (p q : PosExpr v) : List (PosExpr v) :=
  p.subterms ++ q.subterms ++ List.ofFn PosExpr.var

theorem circuit_left {v : Nat} (p q : PosExpr v) : p ∈ circuitTerms p q := by
  simp [circuitTerms,p.mem_subterms]

theorem circuit_right {v : Nat} (p q : PosExpr v) : q ∈ circuitTerms p q := by
  simp [circuitTerms,q.mem_subterms]

theorem circuit_var {v : Nat} (p q : PosExpr v) (x : Fin v) : .var x ∈ circuitTerms p q := by
  simp [circuitTerms,List.mem_ofFn]

theorem circuit_closed {v : Nat} {p q t u : PosExpr v}
    (ht : t ∈ circuitTerms p q) (hu : u ∈ t.subterms) : u ∈ circuitTerms p q := by
  simp only [circuitTerms,List.mem_append,List.mem_ofFn] at ht ⊢
  rcases ht with (hp | hq) | ⟨i,rfl⟩
  · exact Or.inl (Or.inl (PosExpr.subterms_trans hp hu))
  · exact Or.inl (Or.inr (PosExpr.subterms_trans hq hu))
  · simp [PosExpr.subterms] at hu; subst u; exact Or.inr ⟨i,rfl⟩

/-- Total computable wire lookup. The default branch is never taken by
any gate of a circuit built from subterms. -/
def wire {v : Nat} (p q t : PosExpr v) : Fin (circuitTerms p q).length :=
  if h : (circuitTerms p q).idxOf t < (circuitTerms p q).length then
    ⟨(circuitTerms p q).idxOf t,h⟩
  else ⟨0,List.length_pos_of_mem (circuit_left p q)⟩

theorem get_wire {v : Nat} {p q t : PosExpr v} (ht : t ∈ circuitTerms p q) :
    (circuitTerms p q).get (wire p q t) = t := by
  unfold wire
  rw [dite_eq_left (List.idxOf_lt_length_iff.mpr ht)]
  exact List.getElem_idxOf _

/-- One constraint for each arithmetic operation, and none for inputs. -/
def gate {v : Nat} (p q : PosExpr v) (t : PosExpr v) :
    List (Equation (circuitTerms p q).length) :=
  match t with
  | .const n => [.const (wire p q t) (n+1)]
  | .var _ => []
  | .add u w => [.add (wire p q u) (wire p q w) (wire p q t)]
  | .mul u w => [.mul (wire p q u) (wire p q w) (wire p q t)]

def circuit {v : Nat} (p q : PosExpr v) : List (Equation (circuitTerms p q).length) :=
  (circuitTerms p q).flatMap (gate p q) ++ [.eq (wire p q p) (wire p q q)]

theorem gate_mem {v : Nat} {p q t : PosExpr v} (ht : t ∈ circuitTerms p q)
    {e : Equation (circuitTerms p q).length} (he : e ∈ gate p q t) : e ∈ circuit p q := by
  exact List.mem_append.mpr (Or.inl (List.mem_flatMap.mpr ⟨t,ht,he⟩))

theorem gate_correct {v : Nat} {p q : PosExpr v}
    {a : Fin (circuitTerms p q).length → Nat}
    (ha : ∀ e ∈ circuit p q, e.holds a) (t : PosExpr v) (ht : t ∈ circuitTerms p q) :
    a (wire p q t) = t.eval (fun x => a (wire p q (.var x))) := by
  induction t with
  | const n =>
    have h := ha _ (gate_mem ht (by simp [gate] :
      Equation.const (wire p q (.const n)) (n+1) ∈ gate p q (.const n)))
    exact h
  | var x => rfl
  | add u w hu hw =>
    have h₁ := hu (circuit_closed ht (by simp [PosExpr.subterms,u.mem_subterms]))
    have h₂ := hw (circuit_closed ht (by simp [PosExpr.subterms,w.mem_subterms]))
    have h := ha _ (gate_mem ht (by simp [gate] :
      Equation.add (wire p q u) (wire p q w) (wire p q (.add u w)) ∈ gate p q (.add u w)))
    change a (wire p q u) + a (wire p q w) = a (wire p q (.add u w)) at h
    rw [← h,h₁,h₂]; rfl
  | mul u w hu hw =>
    have h₁ := hu (circuit_closed ht (by simp [PosExpr.subterms,u.mem_subterms]))
    have h₂ := hw (circuit_closed ht (by simp [PosExpr.subterms,w.mem_subterms]))
    have h := ha _ (gate_mem ht (by simp [gate] :
      Equation.mul (wire p q u) (wire p q w) (wire p q (.mul u w)) ∈ gate p q (.mul u w)))
    change a (wire p q u) * a (wire p q w) = a (wire p q (.mul u w)) at h
    rw [← h,h₁,h₂]; rfl

/-- Canonical extension to every circuit wire of a positive assignment. -/
def circuitAssign {v : Nat} (p q : PosExpr v) (b : Fin v → Nat)
    (i : Fin (circuitTerms p q).length) : Nat :=
  ((circuitTerms p q).get i).eval b

theorem circuitAssign_wire {v : Nat} {p q : PosExpr v} {b : Fin v → Nat}
    {t : PosExpr v} (ht : t ∈ circuitTerms p q) :
    circuitAssign p q b (wire p q t) = t.eval b := by
  unfold circuitAssign
  rw [get_wire ht]

theorem circuitAssign_holds {v : Nat} {p q : PosExpr v} {b : Fin v → Nat}
    (he : p.eval b = q.eval b) :
    ∀ e ∈ circuit p q, e.holds (circuitAssign p q b) := by
  let a := circuitAssign p q b
  have hw : ∀ t ∈ circuitTerms p q, a (wire p q t) = t.eval b :=
    fun _ ht => circuitAssign_wire ht
  change ∀ e ∈ circuit p q, e.holds a
  intro e hm
  rcases List.mem_append.mp hm with hm | hm
  · obtain ⟨t,ht,he'⟩ := List.mem_flatMap.mp hm
    cases t with
    | const n =>
      simp [gate] at he'; subst e
      exact hw _ ht
    | var x => simp [gate] at he'
    | add u w =>
      simp [gate] at he'; subst e
      change a (wire p q u) + a (wire p q w) = a (wire p q (.add u w))
      rw [hw _ (circuit_closed ht (by simp [PosExpr.subterms,u.mem_subterms])),
          hw _ (circuit_closed ht (by simp [PosExpr.subterms,w.mem_subterms])),hw _ ht]
      rfl
    | mul u w =>
      simp [gate] at he'; subst e
      change a (wire p q u) * a (wire p q w) = a (wire p q (.mul u w))
      rw [hw _ (circuit_closed ht (by simp [PosExpr.subterms,u.mem_subterms])),
          hw _ (circuit_closed ht (by simp [PosExpr.subterms,w.mem_subterms])),hw _ ht]
      rfl
  · simp at hm; subst e
    change a (wire p q p) = a (wire p q q)
    rw [hw _ (circuit_left p q),hw _ (circuit_right p q)]
    exact he

theorem circuit_read_correct {v : Nat} {p q : PosExpr v}
    {a : Fin (circuitTerms p q).length → Nat}
    (hs : ∀ e ∈ circuit p q, e.holds a) :
    p.eval (fun x => a (wire p q (.var x))) = q.eval (fun x => a (wire p q (.var x))) := by
  have h := hs _ (by simp [circuit] : Equation.eq (wire p q p) (wire p q q) ∈ circuit p q)
  change a (wire p q p) = a (wire p q q) at h
  rw [← gate_correct hs p (circuit_left p q),← gate_correct hs q (circuit_right p q)]
  exact h

theorem positive_circuit_iff {v : Nat} (p q : PosExpr v) :
    positiveSatisfiable (circuit p q) ↔
      ∃ b : Fin v → Nat, (∀ x, 0 < b x) ∧ p.eval b = q.eval b := by
  constructor
  · rintro ⟨a,ha,hs⟩
    exact ⟨fun x => a (wire p q (.var x)),fun x => ha _,circuit_read_correct hs⟩
  · rintro ⟨b,hb,he⟩
    exact ⟨circuitAssign p q b,fun _ => PosExpr.eval_pos hb _,circuitAssign_holds he⟩

/-- Fix a parameter wire without changing the circuit. -/
theorem positive_circuit_fixed {v : Nat} (p q : PosExpr v) (x : Fin v) (n : Nat) :
    (∃ a : Fin (circuitTerms p q).length → Nat, (∀ i, 0 < a i) ∧
      a (wire p q (.var x)) = n ∧ (∀ e ∈ circuit p q,e.holds a)) ↔
    (∃ b : Fin v → Nat, (∀ i, 0 < b i) ∧ b x=n ∧ p.eval b=q.eval b) := by
  constructor
  · rintro ⟨a,ha,hx,hs⟩
    exact ⟨fun y => a (wire p q (.var y)),fun _ => ha _,hx,circuit_read_correct hs⟩
  · rintro ⟨b,hb,hx,he⟩
    refine ⟨circuitAssign p q b,fun _ => PosExpr.eval_pos hb _,?_,circuitAssign_holds he⟩
    rw [circuitAssign_wire (circuit_var p q x)]
    exact hx

def polynomialCircuit {v : Nat} (p q : NatExpr v) :
    List (Equation (circuitTerms (p.toPositiveEq q).1 (p.toPositiveEq q).2).length) :=
  circuit (p.toPositiveEq q).1 (p.toPositiveEq q).2

theorem polynomial_synthesis_iff {v : Nat} (p q : NatExpr v) {α β : Nat} (hα : 0 < α) :
    synthSatisfiable α β (polynomialCircuit p q) ↔ ∃ a : Fin v → Nat, p.eval a = q.eval a := by
  rw [synthesis_iff_arithmetic hα,polynomialCircuit,positive_circuit_iff]
  exact (positive_shift_satisfiable p q).symm

#print axioms positive_circuit_iff
#print axioms polynomial_synthesis_iff

end ParseTreeSize
