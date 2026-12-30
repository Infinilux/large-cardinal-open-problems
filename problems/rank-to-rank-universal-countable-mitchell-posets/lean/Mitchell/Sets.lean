import Init

/-!
# A universe of small well-founded sets

The standard tree presentation (as in Lean's ZFC libraries) is included
so the construction can be checked with Init alone. V lives one universe
above the rank segment. We need extensionality, well-foundedness and
small indexing of members, with no axiom of a universal type of sets.
-/
namespace Mitchell
universe u

inductive Tree : Type (u+1) where
  | node (ι : Type u) (children : ι → Tree) : Tree

namespace Tree
def index : Tree.{u} → Type u
  | node ι _ => ι

def child : (t : Tree) → t.index → Tree
  | node _ f => f

def same : Tree.{u} → Tree.{u} → Prop
  | node _ f, t =>
    (∀ i, ∃ j, same (f i) (child t j)) ∧
    (∀ j, ∃ i, same (f i) (child t j))

theorem same_iff (a b : Tree) :
    same a b ↔ (∀ i, ∃ j, same (child a i) (child b j)) ∧
      (∀ j, ∃ i, same (child a i) (child b j)) := by
  cases a; rfl

theorem refl (a : Tree) : same a a := by
  induction a with
  | node ι f ih =>
    rw [same_iff]
    exact ⟨fun i => ⟨i, ih i⟩, fun j => ⟨j, ih j⟩⟩

theorem symm {a b : Tree} (e : same a b) : same b a := by
  induction a generalizing b with
  | node ι f ih =>
    rw [same_iff] at e ⊢
    exact ⟨fun j => ⟨_, ih _ (e.2 j).choose_spec⟩, fun i => ⟨_, ih i (e.1 i).choose_spec⟩⟩

theorem trans {a b c : Tree} (e : same a b) (d : same b c) : same a c := by
  induction a generalizing b c with
  | node ι f ih =>
    rw [same_iff] at e d ⊢
    constructor
    · intro i
      obtain ⟨j, hj⟩ := e.1 i
      obtain ⟨k, hk⟩ := d.1 j
      exact ⟨k, ih i hj hk⟩
    · intro k
      obtain ⟨j, hj⟩ := d.2 k
      obtain ⟨i, hi⟩ := e.2 j
      exact ⟨i, ih i hi hj⟩

instance setoid : Setoid Tree.{u} where
  r := same
  iseqv := ⟨refl, symm, trans⟩
end Tree

def V : Type (u+1) := Quotient Tree.setoid.{u}

namespace V
def mk (a : Tree) : V := Quotient.mk _ a

theorem repr_exists (x : V) : ∃ t, mk t = x :=
  Quotient.ind (motive := fun y => ∃ t, mk t = y) (fun t => ⟨t, rfl⟩) x

noncomputable def repr (x : V) := (repr_exists x).choose

@[simp] theorem mk_repr (x : V) : mk (repr x) = x := (repr_exists x).choose_spec

noncomputable def el (x y : V.{u}) : Prop :=
  ∃ i, mk ((repr y).child i) = x

scoped infix:50 " ∈ᵥ " => Mitchell.V.el

theorem mem_mk (x : V) (a : Tree) : x ∈ᵥ mk a ↔ ∃ i, mk (a.child i) = x := by
  have he : Tree.same (repr (mk a)) a := Quotient.exact (mk_repr _)
  rw [Tree.same_iff] at he
  constructor
  · rintro ⟨i, rfl⟩
    obtain ⟨j, hj⟩ := he.1 i
    exact ⟨j, (Quotient.sound hj).symm⟩
  · rintro ⟨j, rfl⟩
    obtain ⟨i, hi⟩ := he.2 j
    exact ⟨i, Quotient.sound hi⟩

theorem ext {a b : V} (h : ∀ x, x ∈ᵥ a ↔ x ∈ᵥ b) : a = b := by
  suffices e : Tree.same (repr a) (repr b) by
    have he : mk (repr a) = mk (repr b) := Quotient.sound e
    simpa only [mk_repr] using he
  rw [Tree.same_iff]
  constructor
  · intro i
    obtain ⟨j, hj⟩ := (h _).mp ⟨i, rfl⟩
    exact ⟨j, Quotient.exact hj.symm⟩
  · intro j
    obtain ⟨i, hi⟩ := (h _).mpr ⟨j, rfl⟩
    exact ⟨i, Quotient.exact hi⟩

theorem wf : WellFounded (@el.{u}) := by
  have h (t : Tree.{u}) : Acc el (mk t) := by
    induction t with
    | node ι f ih =>
      apply Acc.intro
      intro y hy
      obtain ⟨i, rfl⟩ := (mem_mk y _).mp hy
      exact ih i
  exact ⟨fun x => by simpa only [mk_repr] using h (repr x)⟩

noncomputable def collect {ι : Type u} (F : ι → V.{u}) : V.{u} :=
  mk (.node ι (fun i => repr (F i)))

theorem mem_collect {ι : Type u} {F : ι → V.{u}} {x : V.{u}} :
    x ∈ᵥ collect F ↔ ∃ i, F i = x := by
  rw [collect, mem_mk]
  change (∃ i, mk (repr (F i)) = x) ↔ _
  simp only [mk_repr]

instance : Nonempty V.{u} := ⟨mk (.node PEmpty (fun x => nomatch x))⟩

end V

/-- Elementary well-foundedness tools working for large carrier types. -/
theorem no_chain {A : Type u} {R : A → A → Prop} (h : WellFounded R)
    (a : Nat → A) (ha : ∀ n, R (a (n+1)) (a n)) : False := by
  have stop (x : A) : ∀ n, a n = x → False := by
    induction x using h.induction with
    | h x ih =>
      rintro n rfl
      exact ih _ (ha n) _ rfl
  exact stop _ 0 rfl

theorem wf_of_no_chain {A : Type u} {R : A → A → Prop}
    (h : ∀ a : Nat → A, (∀ n, R (a (n+1)) (a n)) → False) : WellFounded R := by
  constructor
  intro x
  apply Classical.byContradiction
  intro hx
  let D := {y // ¬ Acc R y}
  have step (y : D) : ∃ z : D, R z.val y.val := by
    apply Classical.byContradiction
    intro hn
    apply y.property
    exact .intro _ (fun z hz => Classical.byContradiction (fun hi => hn ⟨⟨z, hi⟩, hz⟩))
  let a : Nat → D := Nat.rec (motive := fun _ => D) ⟨x, hx⟩ (fun _ y => (step y).choose)
  exact h (fun n => (a n).val) (fun n => (step (a n)).choose_spec)

end Mitchell
