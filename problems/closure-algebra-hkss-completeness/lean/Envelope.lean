import PrimeFilters

namespace HKSS

/-- Boolean terms over named Heyting elements; all elements of the envelope
are represented by such finite syntax. -/
inductive BTerm (H : Type) where
  | atom (a : H)
  | bot | top
  | neg (x : BTerm H)
  | meet (x y : BTerm H)
  | join (x y : BTerm H)

namespace Heyting
variable {H : Type} (A : Heyting H)

def eval (P : A.PrimeFilter) : BTerm H → Prop
  | .atom a => P.has a
  | .bot => False
  | .top => True
  | .neg x => ¬ eval P x
  | .meet x y => eval P x ∧ eval P y
  | .join x y => eval P x ∨ eval P y

abbrev Clause := H × H

def clauseEval (P : A.PrimeFilter) (c : Clause (H := H)) : Prop :=
  P.has c.1 → P.has c.2

def cnfEval (P : A.PrimeFilter) (cs : List (Clause (H := H))) : Prop :=
  ∀ c ∈ cs, A.clauseEval P c

def merge (x y : Clause (H := H)) : Clause (H := H) :=
  (A.meet x.1 y.1,A.join x.2 y.2)

def cnfOr (xs ys : List (Clause (H := H))) : List (Clause (H := H)) :=
  xs.flatMap fun x => ys.map (A.merge x)

theorem merge_eval (P : A.PrimeFilter) (x y : Clause (H := H)) :
    A.clauseEval P (A.merge x y) ↔ A.clauseEval P x ∨ A.clauseEval P y := by
  classical
  simp only [clauseEval,merge,PrimeFilter.meet_iff,PrimeFilter.join_iff]
  by_cases hx : P.has x.1 <;> by_cases hy : P.has y.1 <;>
    by_cases hx' : P.has x.2 <;> by_cases hy' : P.has y.2 <;> simp_all

theorem cnf_append (P : A.PrimeFilter) (xs ys : List (Clause (H := H))) :
    A.cnfEval P (xs++ys) ↔ A.cnfEval P xs ∧ A.cnfEval P ys := by
  unfold cnfEval
  constructor
  · intro h; exact ⟨fun c hc => h c (List.mem_append.mpr (.inl hc)),
      fun c hc => h c (List.mem_append.mpr (.inr hc))⟩
  · rintro ⟨hx,hy⟩ c hc; exact (List.mem_append.mp hc).elim (hx c) (hy c)

theorem cnfOr_eval (P : A.PrimeFilter) (xs ys : List (Clause (H := H))) :
    A.cnfEval P (A.cnfOr xs ys) ↔ A.cnfEval P xs ∨ A.cnfEval P ys := by
  classical
  constructor
  · intro h
    by_cases hx : A.cnfEval P xs
    · exact .inl hx
    · right
      have h' : ∃ x ∈ xs, ¬ A.clauseEval P x := by
        by_cases h' : ∃ x ∈ xs, ¬ A.clauseEval P x
        · exact h'
        · exfalso
          apply hx
          intro x hm
          by_cases hn : A.clauseEval P x
          · exact hn
          · exact False.elim (h' ⟨x,hm,hn⟩)
      obtain ⟨x,hmem,hbad⟩ := h'
      intro y hy
      have hm : A.merge x y ∈ A.cnfOr xs ys :=
        List.mem_flatMap.mpr ⟨x,hmem,List.mem_map.mpr ⟨y,hy,rfl⟩⟩
      exact ((A.merge_eval P x y).mp (h _ hm)).resolve_left hbad
  · intro h c hc
    obtain ⟨x,hx,hc'⟩ := List.mem_flatMap.mp hc
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hc'
    exact (A.merge_eval P x y).mpr (h.elim (fun h => .inl (h x hx)) (fun h => .inr (h y hy)))

/-- Effective CNF transformation. The sign Boolean pushes negation to atoms;
the two list operations are conjunction and distribution of disjunction. -/
def cnf : BTerm H → Bool → List (Clause (H := H))
  | .atom a, false => [(A.top,a)]
  | .atom a, true => [(a,A.bot)]
  | .bot, false | .top, true => [(A.top,A.bot)]
  | .top, false | .bot, true => []
  | .neg t, b => cnf t (!b)
  | .meet u v, false => cnf u false ++ cnf v false
  | .meet u v, true => A.cnfOr (cnf u true) (cnf v true)
  | .join u v, false => A.cnfOr (cnf u false) (cnf v false)
  | .join u v, true => cnf u true ++ cnf v true

theorem cnf_correct (P : A.PrimeFilter) (t : BTerm H) (neg : Bool) :
    A.cnfEval P (A.cnf t neg) ↔ if neg then ¬ A.eval P t else A.eval P t := by
  classical
  induction t generalizing neg with
  | atom a =>
    cases neg <;> simp [cnf,cnfEval,clauseEval,eval,P.top_mem,P.bot_not_mem]
  | bot =>
    cases neg <;> simp [cnf,cnfEval,clauseEval,eval,P.top_mem,P.bot_not_mem]
  | top =>
    cases neg <;> simp [cnf,cnfEval,clauseEval,eval,P.top_mem,P.bot_not_mem]
  | neg t ih =>
    cases neg <;> simp [cnf,eval,ih]
  | meet u v hu hv =>
    cases neg <;> simp [cnf,eval,cnf_append,cnfOr_eval,hu,hv]
    by_cases h : A.eval P u <;> simp [h]
  | join u v hu hv =>
    cases neg <;> simp [cnf,eval,cnf_append,cnfOr_eval,hu,hv]

/-- The actual Boolean envelope as truth sets represented by finite terms. -/
def Envelope := {s : A.PrimeFilter → Prop // ∃ t : BTerm H, s = fun P => A.eval P t}

def ofTerm (t : BTerm H) : A.Envelope := ⟨fun P => A.eval P t,t,rfl⟩

def embed (h : H) : A.Envelope := A.ofTerm (.atom h)

def envLE (x y : A.Envelope) : Prop := ∀ P, x.val P → y.val P

theorem embed_order (e : Nat → H) (he : ∀ x, ∃ n,e n=x) (a b : H) :
    A.envLE (A.embed a) (A.embed b) ↔ A.le a b :=
  (A.order_iff_filters e he a b).symm

theorem embed_injective (e : Nat → H) (he : ∀ x, ∃ n,e n=x) :
    ∀ {a b}, A.embed a=A.embed b → a=b := by
  intro a b h
  apply A.antisymm
  · apply (A.embed_order e he a b).mp
    rw [h]; exact fun _ h => h
  · apply (A.embed_order e he b a).mp
    rw [h]; exact fun _ h => h


/-- The CNF criterion decides equality using only the atomic diagram. -/
theorem top_iff_clauses (e : Nat → H) (he : ∀ x, ∃ n,e n=x) (t : BTerm H) :
    (∀ P, A.eval P t) ↔ ∀ c ∈ A.cnf t false, A.le c.1 c.2 := by
  constructor
  · intro h c hc
    apply (A.order_iff_filters e he c.1 c.2).mpr
    intro P
    have hp : A.cnfEval P (A.cnf t false) := (A.cnf_correct P t false).mpr (h P)
    exact hp c hc
  · intro h P
    apply (A.cnf_correct P t false).mp
    intro c hc ha
    exact P.upward ha (h c hc)

def bicond (s t : BTerm H) : BTerm H :=
  .join (.meet s t) (.meet (.neg s) (.neg t))

theorem term_equality_iff (e : Nat → H) (he : ∀ x, ∃ n,e n=x) (s t : BTerm H) :
    A.ofTerm s = A.ofTerm t ↔ ∀ c ∈ A.cnf (bicond s t) false,A.le c.1 c.2 := by
  rw [← A.top_iff_clauses e he]
  constructor
  · intro h P
    have hp := congrArg (fun z : A.Envelope => z.val P) h
    change A.eval P s = A.eval P t at hp
    classical
    simp [bicond,eval,hp]; exact Classical.em _
  · intro h
    apply Subtype.ext
    funext P
    apply propext
    have hh := h P
    change (A.eval P s ∧ A.eval P t) ∨ (¬ A.eval P s ∧ ¬ A.eval P t) at hh
    exact ⟨fun hs => hh.elim And.right (fun h => False.elim (h.1 hs)),
      fun ht => hh.elim And.left (fun h => False.elim (h.2 ht))⟩

def equalBool [DecidableRel A.le] (s t : BTerm H) : Bool :=
  (A.cnf (bicond s t) false).all fun c => decide (A.le c.1 c.2)

theorem equalBool_iff [DecidableRel A.le] (e : Nat → H) (he : ∀ x, ∃ n,e n=x) (s t : BTerm H) :
    A.equalBool s t = true ↔ A.ofTerm s = A.ofTerm t := by
  rw [A.term_equality_iff e he]
  simp [equalBool]

def meetClauses : List (Clause (H := H)) → H
  | [] => A.top
  | c::cs => A.meet (A.imp c.1 c.2) (meetClauses cs)

theorem le_meetClauses (h : H) (cs : List (Clause (H := H))) :
    A.le h (A.meetClauses cs) ↔ ∀ c ∈ cs,A.le (A.meet h c.1) c.2 := by
  induction cs with
  | nil => simp [meetClauses,A.le_top]
  | cons c cs ih =>
    simp only [meetClauses,List.mem_cons]
    constructor
    · intro hh d hd
      rcases hd with rfl | hd
      · exact (A.adjoint _ _ _).mpr (A.trans hh (A.meet_le_left _ _))
      · exact ih.mp (A.trans hh (A.meet_le_right _ _)) d hd
    · intro hh
      exact A.le_meet ((A.adjoint _ _ _).mp (hh c (.inl rfl)))
        (ih.mpr (fun d hd => hh d (.inr hd)))

/-- Computable interior of a finite Boolean term, valued in H. -/
def interiorTerm (t : BTerm H) : H := A.meetClauses (A.cnf t false)

theorem interior_greatest (e : Nat → H) (he : ∀ x, ∃ n,e n=x) (h : H) (t : BTerm H) :
    A.envLE (A.embed h) (A.ofTerm t) ↔ A.le h (A.interiorTerm t) := by
  rw [interiorTerm,A.le_meetClauses]
  constructor
  · intro hl c hc
    apply (A.order_iff_filters e he _ _).mpr
    intro P hp
    obtain ⟨hh,ha⟩ := (PrimeFilter.meet_iff A P h c.1).mp hp
    have ht : A.eval P t := hl P hh
    have hc' : A.cnfEval P (A.cnf t false) := (A.cnf_correct P t false).mpr ht
    exact hc' c hc ha
  · intro hl P hp
    apply (A.cnf_correct P t false).mp
    intro c hc ha
    exact P.upward ((PrimeFilter.meet_iff A P h c.1).mpr ⟨hp,ha⟩) (hl c hc)

theorem interior_independent (e : Nat → H) (he : ∀ x, ∃ n,e n=x) {s t : BTerm H}
    (h : A.ofTerm s=A.ofTerm t) : A.interiorTerm s=A.interiorTerm t := by
  apply A.antisymm
  · apply (A.interior_greatest e he _ _).mp
    rw [← h]
    exact (A.interior_greatest e he _ _).mpr (A.refl _)
  · apply (A.interior_greatest e he _ _).mp
    rw [h]
    exact (A.interior_greatest e he _ _).mpr (A.refl _)

#print axioms cnf_correct
#print axioms embed_injective
#print axioms equalBool_iff
#print axioms interior_greatest
#print axioms interior_independent

end Heyting
end HKSS
