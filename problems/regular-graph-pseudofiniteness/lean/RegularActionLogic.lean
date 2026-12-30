import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic

/-! Actual first-order syntax for a free regular group action. Quantifier
elimination enumerates the finitely many possible exceptional bound-variable
values and the generic case off that list. -/
namespace GarciaRegular
universe u v w
variable {G : Type u} [Group G] {P : Type v} {J : Type w}
structure ActTerm (G : Type u) (P : Type v) (n : ℕ) where
  coeff : G
  name : Fin n ⊕ P
  deriving DecidableEq
namespace ActTerm

def act (g : G) (x : G × J) : G × J := (g*x.1,x.2)
def value (ρ : P → G × J) (x : Fin n → G × J) : Fin n ⊕ P → G × J := Sum.elim x ρ
def eval (ρ : P → G × J) (x : Fin n → G × J) (t : ActTerm G P n) : G × J :=
  act t.coeff (value ρ x t.name)
def shift (g : G) (t : ActTerm G P n) : ActTerm G P n := ⟨g*t.coeff,t.name⟩
@[simp] lemma eval_shift (ρ : P → G × J) (x : Fin n → G × J) (g : G) (t : ActTerm G P n) :
    (t.shift g).eval ρ x = act g (t.eval ρ x) := by
  cases t
  simp [shift,eval,act,mul_assoc]

def split (t : ActTerm G P (n+1)) : G ⊕ ActTerm G P n :=
  match t.name with
  | .inl i => Fin.lastCases (.inl t.coeff) (fun j => .inr ⟨t.coeff,.inl j⟩) i
  | .inr p => .inr ⟨t.coeff,.inr p⟩
lemma eval_split (ρ : P → G × J) (x : Fin n → G × J) (z : G × J) (t : ActTerm G P (n+1)) :
    t.eval ρ (Fin.snoc x z) = (t.split).elim (fun g => act g z) (fun a => a.eval ρ x) := by
  rcases t with ⟨g,i|p⟩
  · refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [eval,split,value]
  · rfl

def subst (t : ActTerm G P (n+1)) (s : ActTerm G P n) : ActTerm G P n :=
  t.split.elim (fun g => s.shift g) id
lemma eval_subst (ρ : P → G × J) (x : Fin n → G × J) (s : ActTerm G P n) (t : ActTerm G P (n+1)) :
    (t.subst s).eval ρ x = t.eval ρ (Fin.snoc x (s.eval ρ x)) := by
  rw [eval_split]
  unfold subst
  cases h : t.split <;> simp
lemma act_inj (g : G) : Function.Injective (act (J:=J) g) := by
  rintro ⟨x,i⟩ ⟨y,j⟩ h
  simp only [act,Prod.mk.injEq] at h ⊢
  exact ⟨mul_left_cancel h.1,h.2⟩
lemma act_eq_iff (g h : G) (x y : G × J) : act g x = act h y ↔ x = act (g⁻¹*h) y := by
  rcases x with ⟨x,i⟩; rcases y with ⟨y,j⟩
  simp only [act,Prod.mk.injEq]
  constructor
  · rintro ⟨e,rfl⟩
    exact ⟨by calc x = g⁻¹ * (g*x) := by simp
                 _ = g⁻¹ * (h*y) := by rw [e]
                 _ = (g⁻¹*h)*y := by rw [mul_assoc],rfl⟩
  · rintro ⟨e,rfl⟩
    exact ⟨by rw [e]; group,rfl⟩
lemma act_same_iff (g h : G) (z : G × J) : act g z = act h z ↔ g=h := by simp [act]
end ActTerm

inductive ActionQF (G : Type u) (P : Type v) (n : ℕ) where
  | falsum : ActionQF G P n
  | atom : ActTerm G P n → ActTerm G P n → ActionQF G P n
  | neg : ActionQF G P n → ActionQF G P n
  | disj : ActionQF G P n → ActionQF G P n → ActionQF G P n
namespace ActionQF

def eval (ρ : P → G × J) (x : Fin n → G × J) : ActionQF G P n → Prop
  | .falsum => False
  | .atom a b => a.eval ρ x = b.eval ρ x
  | .neg p => ¬ eval ρ x p
  | .disj p q => eval ρ x p ∨ eval ρ x q

def atoms : ActionQF G P n → List (ActTerm G P n × ActTerm G P n)
  | .falsum => []
  | .atom a b => [(a,b)]
  | .neg q => atoms q
  | .disj p q => atoms p ++ atoms q
lemma eval_agree (ρ : P → G × J) {x y : Fin n → G × J} (q : ActionQF G P n)
    (h : ∀ a b, (a,b) ∈ q.atoms → (a.eval ρ x = b.eval ρ x ↔ a.eval ρ y = b.eval ρ y)) :
    q.eval ρ x ↔ q.eval ρ y := by
  induction q with
  | falsum => rfl
  | atom a b => exact h a b (by simp [atoms])
  | neg q ih => exact not_congr (ih h)
  | disj p q ihp ihq => exact or_congr (ihp (fun a b hab => h a b (by simp [atoms,hab]))) (ihq (fun a b hab => h a b (by simp [atoms,hab])))

def truth : ActionQF G P n := .neg .falsum
def subst (s : ActTerm G P n) : ActionQF G P (n+1) → ActionQF G P n
  | .falsum => .falsum
  | .atom a b => .atom (a.subst s) (b.subst s)
  | .neg p => .neg (subst s p)
  | .disj p q => .disj (subst s p) (subst s q)
lemma eval_subst (ρ : P → G × J) (x : Fin n → G × J) (q : ActionQF G P (n+1)) (s : ActTerm G P n) :
    (q.subst s).eval ρ x ↔ q.eval ρ (Fin.snoc x (s.eval ρ x)) := by
  induction q with
  | falsum => rfl
  | atom a b => simp [subst,eval,ActTerm.eval_subst]
  | neg p ih => exact not_congr ih
  | disj p q ihp ihq => exact or_congr ihp ihq

def atomCandidates (a b : ActTerm G P (n+1)) : List (ActTerm G P n) :=
  match a.split,b.split with
  | .inl g,.inr t => [t.shift g⁻¹]
  | .inr t,.inl g => [t.shift g⁻¹]
  | _,_ => []
def candidates : ActionQF G P (n+1) → List (ActTerm G P n)
  | .falsum => []
  | .atom a b => atomCandidates a b
  | .neg p => candidates p
  | .disj p q => candidates p ++ candidates q
noncomputable def atomGeneric (a b : ActTerm G P (n+1)) : ActionQF G P n := by
  classical
  exact match a.split,b.split with
  | .inr x,.inr y => .atom x y
  | .inl g,.inl h => if g=h then truth else .falsum
  | _,_ => .falsum
noncomputable def generic : ActionQF G P (n+1) → ActionQF G P n
  | .falsum => .falsum
  | .atom a b => atomGeneric a b
  | .neg p => .neg (generic p)
  | .disj p q => .disj (generic p) (generic q)
lemma atom_generic_eval (ρ : P → G × J) (x : Fin n → G × J) (z : G × J)
    (a b : ActTerm G P (n+1))
    (h : ∀ t ∈ atomCandidates a b, z ≠ t.eval ρ x) :
    (atomGeneric a b).eval ρ x ↔ a.eval ρ (Fin.snoc x z) = b.eval ρ (Fin.snoc x z) := by
  classical
  rw [ActTerm.eval_split,ActTerm.eval_split]
  cases ha : a.split with
  | inl g =>
    cases hb : b.split with
    | inl k => by_cases he : g=k <;> simp [atomGeneric,ha,hb,truth,eval,ActTerm.act_same_iff,he]
    | inr t =>
      have hh := h (t.shift g⁻¹) (by simp [atomCandidates,ha,hb])
      have hne : ActTerm.act g z ≠ t.eval ρ x := by
        intro he
        exact hh ((ActTerm.act_eq_iff g 1 z (t.eval ρ x)).mp (by simpa [ActTerm.act] using he) |>.trans (by simp [ActTerm.eval_shift]))
      simp [atomGeneric,ha,hb,eval,hne]
  | inr t =>
    cases hb : b.split with
    | inl g =>
      have hh := h (t.shift g⁻¹) (by simp [atomCandidates,ha,hb])
      have hne : t.eval ρ x ≠ ActTerm.act g z := by
        intro he
        exact hh ((ActTerm.act_eq_iff g 1 z (t.eval ρ x)).mp (by simpa [ActTerm.act] using he.symm) |>.trans (by simp [ActTerm.eval_shift]))
      simp [atomGeneric,ha,hb,eval,hne]
    | inr s => simp [atomGeneric,ha,hb,eval]
lemma eval_generic (ρ : P → G × J) (x : Fin n → G × J) (z : G × J) (q : ActionQF G P (n+1))
    (h : ∀ t ∈ q.candidates, z ≠ t.eval ρ x) :
    q.generic.eval ρ x ↔ q.eval ρ (Fin.snoc x z) := by
  induction q with
  | falsum => rfl
  | atom a b => exact atom_generic_eval ρ x z a b h
  | neg p ih => exact not_congr (ih h)
  | disj p q ihp ihq => exact or_congr (ihp (fun t ht => h t (by simp [candidates,ht]))) (ihq (fun t ht => h t (by simp [candidates,ht])))
def disjList : List (ActionQF G P n) → ActionQF G P n
  | [] => .falsum
  | p::ps => .disj p (disjList ps)
lemma eval_disjList (ρ : P → G × J) (x : Fin n → G × J) (ps : List (ActionQF G P n)) :
    (disjList ps).eval ρ x ↔ ∃ p ∈ ps, p.eval ρ x := by
  induction ps with
  | nil => simp [disjList,eval]
  | cons p ps ih => simp [disjList,eval,ih]
noncomputable def elim (q : ActionQF G P (n+1)) : ActionQF G P n :=
  .disj q.generic (disjList (q.candidates.map fun t => q.subst t))
lemma eval_elim [Infinite G] [Nonempty J] (ρ : P → G × J) (x : Fin n → G × J) (q : ActionQF G P (n+1)) :
    q.elim.eval ρ x ↔ ∃ z : G × J, q.eval ρ (Fin.snoc x z) := by
  classical
  change q.generic.eval ρ x ∨ (disjList (q.candidates.map fun t => q.subst t)).eval ρ x ↔ _
  rw [eval_disjList]
  constructor
  · rintro (h|⟨p,hp,hs⟩)
    · obtain ⟨z,hz⟩ := Infinite.exists_notMem_finset ((q.candidates.map fun t => t.eval ρ x).toFinset)
      refine ⟨z,(eval_generic ρ x z q ?_).mp h⟩
      intro t ht eq
      exact hz (by rw [eq,List.mem_toFinset]; exact List.mem_map.mpr ⟨t,ht,rfl⟩)
    · obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hp
      exact ⟨t.eval ρ x,(eval_subst ρ x q t).mp hs⟩
  · rintro ⟨z,hz⟩
    by_cases h : ∃ t ∈ q.candidates, z = t.eval ρ x
    · obtain ⟨t,ht,rfl⟩ := h
      exact Or.inr ⟨q.subst t,List.mem_map.mpr ⟨t,ht,rfl⟩,(eval_subst ρ x q t).mpr hz⟩
    · exact Or.inl ((eval_generic ρ x z q (fun t ht he => h ⟨t,ht,he⟩)).mpr hz)
end ActionQF

inductive ActionFormula (G : Type u) (P : Type v) : ℕ → Type (max u v) where
  | falsum : ActionFormula G P n
  | atom : ActTerm G P n → ActTerm G P n → ActionFormula G P n
  | neg : ActionFormula G P n → ActionFormula G P n
  | disj : ActionFormula G P n → ActionFormula G P n → ActionFormula G P n
  | ex : ActionFormula G P (n+1) → ActionFormula G P n
namespace ActionFormula

def eval (ρ : P → G × J) (x : Fin n → G × J) : ActionFormula G P n → Prop
  | .falsum => False
  | .atom a b => a.eval ρ x = b.eval ρ x
  | .neg p => ¬ eval ρ x p
  | .disj p q => eval ρ x p ∨ eval ρ x q
  | .ex p => ∃ z, eval ρ (Fin.snoc x z) p
noncomputable def qe : ActionFormula G P n → ActionQF G P n
  | .falsum => .falsum
  | .atom a b => .atom a b
  | .neg p => .neg (qe p)
  | .disj p q => .disj (qe p) (qe q)
  | .ex p => (qe p).elim
theorem eval_qe [Infinite G] [Nonempty J] (ρ : P → G × J) (x : Fin n → G × J)
    (p : ActionFormula G P n) : p.qe.eval ρ x ↔ p.eval ρ x := by
  induction p with
  | falsum => rfl
  | atom a b => rfl
  | neg p ih => exact not_congr (ih x)
  | disj p q ihp ihq => exact or_congr (ihp x) (ihq x)
  | ex p ih =>
    rw [qe,ActionQF.eval_elim]
    exact exists_congr (fun z => ih (Fin.snoc x z))
end ActionFormula
#print axioms ActionFormula.eval_qe
end GarciaRegular
