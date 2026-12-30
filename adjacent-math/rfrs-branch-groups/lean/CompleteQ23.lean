import Abelianization

namespace RigidQuotient

/-- The recursive action preserves depth and prefixes; together with
the proved inverse action this realizes the actual rooted-tree group. -/
theorem act_length (w : Word) (v : Vertex) : (act w v).length=v.length := by
  induction v generalizing w with
  | nil => rfl
  | cons p v ih => simp [act,ih]

theorem act_prefix (w : Word) (u v : Vertex) :
    (act w u).IsPrefix (act w (u++v)) := by
  induction u generalizing w with
  | nil => exact List.nil_prefix
  | cons p u ih =>
    change (rootWord p w::act (sect p w) u).IsPrefix
      (rootWord p w::act (sect p w) (u++v))
    obtain ⟨z,h⟩ := ih (sect p w)
    exact ⟨z,congrArg (List.cons (rootWord p w)) h⟩

/-- The source inputs are now theorems of the concrete action. -/
abbrev Q23Quotient := ActualRigidQuotient abelianization_proved rigid_lift_proved

noncomputable def q23Iso : Q23Quotient → DirectProduct :=
  exactProductIso abelianization_proved rigid_lift_proved

noncomputable def q23Inverse : DirectProduct → Q23Quotient :=
  exactProductInverse abelianization_proved rigid_lift_proved

def q23Mul : Q23Quotient → Q23Quotient → Q23Quotient :=
  actualMul abelianization_proved rigid_lift_proved

def q23Projection : Stabilizer → Q23Quotient :=
  stToRigidQuotient abelianization_proved rigid_lift_proved

/-- Unconditional exact quotient: Z^4 × (Z/2)^2, with literal
multiplicative compatibility and inverse maps. No source facts assumed. -/
theorem q23_exact :
    (∀ a,q23Iso (q23Inverse a)=a) ∧
    (∀ a,q23Inverse (q23Iso a)=a) ∧
    (∀ a b,q23Iso (q23Mul a b)=directAdd (q23Iso a) (q23Iso b)) :=
  exact_quotient abelianization_proved rigid_lift_proved

theorem q23_projection_mul (a b : Stabilizer) :
    q23Projection (stMul a b)=q23Mul (q23Projection a) (q23Projection b) :=
  projection_mul abelianization_proved rigid_lift_proved a b

theorem q23_projection_surjective (a : Q23Quotient) :
    ∃ w : Stabilizer,q23Projection w=a :=
  projection_surjective abelianization_proved rigid_lift_proved a

/-- The projection's kernel is precisely the product of the three
actual rigid subgroups. -/
theorem q23_kernel (w : StWord) :
    q23Projection (Quotient.mk stSetoid w)=q23Projection stOne ↔ RigidProduct w.val := by
  change Quotient.mk (rigidCosetSetoid _ _) w=Quotient.mk _ (⟨[],rfl⟩ : StWord) ↔ _
  constructor
  · intro h
    have he := Quotient.exact h
    change RigidProduct (w.val++wordInv []) at he
    simpa [wordInv] using he
  · intro h
    apply Quotient.sound
    change RigidProduct (w.val++wordInv [])
    simpa [wordInv] using h

theorem rigid_product_action {u w : Word} (h : ActionEq u w) (hw : RigidProduct w) :
    RigidProduct u := by
  obtain ⟨a,b,c,ha,hb,hc,he⟩ := hw
  exact ⟨a,b,c,ha,hb,hc,action_trans h he⟩

theorem rigid_product_stabilizes {w : Word} (h : RigidProduct w) : Stabilizes w := by
  obtain ⟨a,b,c,ha,hb,hc,he⟩ := h
  have hh := stabilizes_append (stabilizes_append ha.1 hb.1) hc.1
  unfold Stabilizes at *
  exact (action_root he .zero).trans hh

theorem rigid_product_closed {u w : Word} (hu : RigidProduct u) (hw : RigidProduct w) :
    RigidProduct (u++w) := by
  have hs := stabilizes_append (rigid_product_stabilizes hu) (rigid_product_stabilizes hw)
  apply (q23_kernel ⟨u++w,hs⟩).mp
  change q23Projection (stMul (Quotient.mk _ (⟨u,rigid_product_stabilizes hu⟩ : StWord))
    (Quotient.mk _ (⟨w,rigid_product_stabilizes hw⟩ : StWord)))=q23Projection stOne
  have h1 := (q23_kernel (⟨u,rigid_product_stabilizes hu⟩ : StWord)).mpr hu
  have h2 := (q23_kernel (⟨w,rigid_product_stabilizes hw⟩ : StWord)).mpr hw
  rw [q23_projection_mul,h1,h2,← q23_projection_mul,(st_group_laws.2.1 stOne).1]

/-- Any list of cosets has a finite bound on the absolute value of its
first free coordinate. -/
theorem finite_coordinate_bound (l : List Q23Quotient) :
    ∃ B : Nat,∀ a∈l,(q23Iso a).1.natAbs≤B := by
  induction l with
  | nil => exact ⟨0,fun _ h => False.elim (List.not_mem_nil h)⟩
  | cons a l ih =>
    obtain ⟨B,hB⟩ := ih
    refine ⟨(q23Iso a).1.natAbs+B,?_⟩
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · omega
    · have hh := hB b hb; omega

/-- In particular the rigid-stabilizer quotient is not finite. -/
theorem q23_infinite :
    ¬ ∃ l : List Q23Quotient,∀ a : Q23Quotient,a∈l := by
  rintro ⟨l,h⟩
  obtain ⟨B,hB⟩ := finite_coordinate_bound l
  let a : DirectProduct := (Int.ofNat (B+1),0,0,0,0,0)
  have hh := hB (q23Inverse a) (h _)
  rw [q23_exact.1] at hh
  change (B+1≤B) at hh
  omega

/-- A finite first-level coset cover of the entire tree group would
restrict to a finite cover of the pointwise stabilizer. Our proof
rules out such a cover directly, so the original group is not branch. -/
def FirstLevelFiniteIndex : Prop :=
  ∃ reps : List Word, ∀ w : Word, ∃ r∈reps,RigidProduct (w++wordInv r)

theorem stabilizer_of_rigid_difference {u v : Word} (hu : Stabilizes u)
    (h : RigidProduct (u++wordInv v)) : Stabilizes v := by
  have hh := rigid_product_stabilizes h
  unfold Stabilizes at *
  rw [rootWord_append,hu] at hh
  have he := rootWord_inverse_right v .zero
  rw [hh] at he
  exact he

noncomputable def stableRepSub (w : Word) : {v : Word // Stabilizes v} := by
  classical
  exact if h : Stabilizes w then ⟨w,h⟩ else ⟨[],rfl⟩

noncomputable def stableRep (w : Word) : StWord := stableRepSub w

theorem stableRep_eq {w : Word} (h : Stabilizes w) : stableRep w=⟨w,h⟩ := by
  change stableRepSub w=(⟨w,h⟩ : {v : Word // Stabilizes v})
  unfold stableRepSub
  rw [dite_eq_left h]

/-- Negative answer to source Question 23, with no source lemma
hypotheses: the first-level rigid subgroup has infinite index in G3. -/
theorem q23_not_branch : ¬ FirstLevelFiniteIndex := by
  rintro ⟨reps,hreps⟩
  apply q23_infinite
  refine ⟨reps.map (fun w => Quotient.mk (rigidCosetSetoid _ _) (stableRep w)),?_⟩
  intro a
  induction a using Quotient.ind with
  | _ a =>
    obtain ⟨r,hr,hd⟩ := hreps a.val
    have hs := stabilizer_of_rigid_difference a.property hd
    apply List.mem_map.mpr
    refine ⟨r,hr,?_⟩
    rw [stableRep_eq hs]
    exact (Quotient.sound hd).symm

#print axioms q23_exact
#print axioms q23_kernel
#print axioms q23_not_branch

end RigidQuotient
