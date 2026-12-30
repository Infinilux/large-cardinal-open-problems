import Schreier

namespace RigidQuotient

abbrev Vertex := List Pos

/-- The actual self-similar action on every finite vertex of the
ternary rooted tree. Recursion is on vertex depth, not word length. -/
def act (w : Word) : Vertex → Vertex
  | [] => []
  | p::v => rootWord p w :: act (sect p w) v

theorem act_nil (v : Vertex) : act [] v=v := by
  induction v with
  | nil => rfl
  | cons p v ih => change p::act [] v=p::v; rw [ih]

theorem act_append (u w : Word) (v : Vertex) :
    act (u++w) v=act w (act u v) := by
  induction v generalizing u w with
  | nil => rfl
  | cons p v ih =>
    simp only [act,rootWord_append,section_append,ih]

theorem inv_root (p : Pos) (l : Letter) : root (root p l) l.inv=p := by
  cases p <;> cases l <;> rfl

theorem act_inv_letter (l : Letter) (v : Vertex) : act [l.inv] (act [l] v)=v := by
  induction v generalizing l with
  | nil => rfl
  | cons p v ih =>
    simp only [act,rootWord,sect,List.append_nil]

    rw [inv_root]
    congr 1
    cases l <;> cases p <;> simp [letterSection,Letter.inv,root,Pos.next,Pos.prev,act_nil] <;> first | exact ih .a | exact ih .b | exact ih .c | exact ih .ai | exact ih .bi | exact ih .ci

theorem wordInv_cons (l : Letter) (w : Word) : wordInv (l::w)=wordInv w++[l.inv] := by
  simp [wordInv,List.reverse_cons]

theorem act_inverse (w : Word) (v : Vertex) : act (wordInv w) (act w v)=v := by
  induction w generalizing v with
  | nil => simp [wordInv,act_nil]
  | cons l w ih =>
    rw [wordInv_cons,act_append]
    change act [l.inv] (act (wordInv w) (act ([l]++w) v))=v
    rw [act_append,ih,act_inv_letter]

theorem wordInv_involution (w : Word) : wordInv (wordInv w)=w := by
  have h : ∀ l : Letter,l.inv.inv=l := by intro l; cases l <;> rfl
  simp [wordInv,List.map_reverse,List.map_map,Function.comp_def,h]

theorem act_inverse_right (w : Word) (v : Vertex) : act w (act (wordInv w) v)=v := by
  have h := act_inverse (wordInv w) v
  rwa [wordInv_involution] at h

/-- Equality of elements is equality of their actual actions on the
whole rooted tree. -/
def ActionEq (u w : Word) : Prop := ∀ v,act u v=act w v
def Trivial (w : Word) : Prop := ActionEq w []

theorem action_refl (w : Word) : ActionEq w w := fun _ => rfl
theorem action_symm {u w : Word} (h : ActionEq u w) : ActionEq w u := fun v => (h v).symm
theorem action_trans {u w z : Word} (h : ActionEq u w) (h' : ActionEq w z) : ActionEq u z :=
  fun v => (h v).trans (h' v)

theorem action_append {u u' w w' : Word} (h : ActionEq u u') (h' : ActionEq w w') :
    ActionEq (u++w) (u'++w') := by
  intro v
  rw [act_append,act_append,h v,h' (act u' v)]

theorem action_inv {u w : Word} (h : ActionEq u w) :
    ActionEq (wordInv u) (wordInv w) := by
  intro v
  have he := h (act (wordInv w) v)
  rw [act_inverse_right] at he
  have hh := congrArg (act (wordInv u)) he
  rw [act_inverse] at hh
  exact hh.symm

theorem trivial_inv {u : Word} (h : Trivial u) : Trivial (wordInv u) := action_inv h

theorem action_root {u w : Word} (h : ActionEq u w) (p : Pos) :
    rootWord p u=rootWord p w := by
  have hh := h [p]
  exact List.cons.inj hh |>.1

theorem action_sect {u w : Word} (h : ActionEq u w) (p : Pos) :
    ActionEq (sect p u) (sect p w) := by
  intro v
  have hh := h (p::v)
  exact List.cons.inj hh |>.2

theorem action_from_sections {u w : Word}
    (hr : ∀ p,rootWord p u=rootWord p w) (hs : ∀ p,ActionEq (sect p u) (sect p w)) :
    ActionEq u w := by
  intro v
  cases v with
  | nil => rfl
  | cons p v => simp only [act,hr,hs p v]

theorem trivial_stabilizes {u : Word} (h : Trivial u) : Stabilizes u :=
  action_root h .zero

theorem trivial_sect {u : Word} (h : Trivial u) (p : Pos) : Trivial (sect p u) :=
  action_sect h p

theorem trivial_from_sections {u : Word} (hu : Stabilizes u)
    (hs : ∀ p,Trivial (sect p u)) : Trivial u :=
  action_from_sections (stabilizes_all hu) hs

theorem trivial_product_inverse (u : Word) : Trivial (u++wordInv u) := by
  intro v
  rw [act_append,act_inverse,act_nil]

theorem action_eq_iff_trivial_difference (u w : Word) :
    ActionEq u w ↔ Trivial (u++wordInv w) := by
  constructor
  · intro h v
    rw [act_append,h v,act_inverse,act_nil]
  · intro h v
    have hh := h v
    rw [act_append,act_nil] at hh
    have he := congrArg (act w) hh
    rwa [act_inverse_right] at he

theorem exponent_neg (l : Letter) : exponent l.inv=(exponent l).neg := by
  cases l <;> decide

theorem exponent_inverse (w : Word) : exponents (wordInv w)=(exponents w).neg := by
  induction w with
  | nil => rfl
  | cons l w ih =>
    rw [wordInv_cons,exponent_append,ih]
    simp only [exponents,Z3.add_zero,exponent_neg]
    cases exponent l; cases exponents w
    simp [Z3.add,Z3.neg]; congr 1 <;> omega

/-- Exact form of source Corollary 20 in the concrete action model:
every relator has zero exponent sum. This is equivalent to the labelled
generator abelianization statement. -/
def AbelianizationInput : Prop := ∀ w : Word,Trivial w → exponents w=Z3.zero

theorem exponent_action_eq (h : AbelianizationInput) {u w : Word} (he : ActionEq u w) :
    exponents u=exponents w := by
  have hh := h _ ((action_eq_iff_trivial_difference _ _).mp he)
  rw [exponent_append,exponent_inverse] at hh
  generalize hu : exponents u=a at hh ⊢
  generalize hw : exponents w=b at hh ⊢
  cases a; cases b
  simp [Z3.add,Z3.neg,Z3.zero] at hh
  simp only [Z3.mk.injEq]
  omega

theorem blocks_action_eq (h : AbelianizationInput) {u w : Word} (he : ActionEq u w) :
    sectionBlocks u=sectionBlocks w := by
  unfold sectionBlocks
  rw [exponent_action_eq h (action_sect he .zero),
    exponent_action_eq h (action_sect he .one),exponent_action_eq h (action_sect he .two)]

/-- The first-level pointwise stabilizer and a coordinate rigid element
are defined by the true tree action. -/
def RigidAt (p : Pos) (w : Word) : Prop :=
  Stabilizes w ∧ ∀ q,q≠p → Trivial (sect q w)

def RigidProduct (w : Word) : Prop :=
  ∃ x y z,RigidAt .zero x ∧ RigidAt .one y ∧ RigidAt .two z ∧ ActionEq w (x++y++z)

def StWord := {w : Word // Stabilizes w}

def stSetoid : Setoid StWord where
  r u w := ActionEq u.val w.val
  iseqv := ⟨fun _ => action_refl _,action_symm,action_trans⟩

abbrev Stabilizer := Quotient stSetoid

def stMul (u w : Stabilizer) : Stabilizer :=
  Quotient.liftOn₂ u w (fun u w => Quotient.mk _ ⟨u.val++w.val,stabilizes_append u.property w.property⟩)
    (fun _ _ _ _ h h' => Quotient.sound (action_append h h'))

theorem stabilizes_inv {w : Word} (h : Stabilizes w) : Stabilizes (wordInv w) := by
  have hh := trivial_stabilizes (trivial_product_inverse w)
  unfold Stabilizes at *
  rwa [rootWord_append,h] at hh

def stInv : Stabilizer → Stabilizer :=
  Quotient.lift (fun w => Quotient.mk _ ⟨wordInv w.val,stabilizes_inv w.property⟩)
    (fun _ _ h => Quotient.sound (action_inv h))

def stOne : Stabilizer := Quotient.mk _ ⟨[],rfl⟩

theorem st_group_laws :
    (∀ a b c,stMul (stMul a b) c=stMul a (stMul b c)) ∧
    (∀ a,stMul a stOne=a ∧ stMul stOne a=a) ∧
    (∀ a,stMul a (stInv a)=stOne ∧ stMul (stInv a) a=stOne) := by
  refine ⟨?_,?_,?_⟩
  · intro a b c
    induction a using Quotient.ind with
    | _ a =>
      induction b using Quotient.ind with
      | _ b =>
        induction c using Quotient.ind with
        | _ c =>
          apply Quotient.sound
          change ActionEq ((a.val++b.val)++c.val) (a.val++(b.val++c.val))
          rw [List.append_assoc]
          exact action_refl _
  · intro a
    induction a using Quotient.ind with
    | _ a =>
      constructor <;> apply Quotient.sound
      · change ActionEq (a.val++[]) a.val; simp [action_refl]
      · change ActionEq ([]++a.val) a.val; exact action_refl _
  · intro a
    induction a using Quotient.ind with
    | _ a =>
      constructor <;> apply Quotient.sound
      · exact trivial_product_inverse _
      · intro v
        change act (wordInv a.val++a.val) v=act [] v
        rw [act_append,act_inverse_right,act_nil]

#print axioms act_inverse
#print axioms st_group_laws
end RigidQuotient
