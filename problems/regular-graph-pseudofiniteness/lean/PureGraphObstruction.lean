import PureGraphInterpretation
import Mathlib.GroupTheory.Perm.Basic

/-! An explicit pure graph sentence with no finite model. All group
word conditions are expressed by actual first-order formulas on the
intrinsically defined main domain and its successor relations. -/
namespace GarciaRegular
namespace GraphFormula
open scoped Classical
variable {D P : Type*}
set_option linter.unusedSectionVars false

lemma eval_allClose1 (E : SimpleGraph D) (ρ : P→D) (p : GraphFormula P 1) :
    (allClose p).eval E ρ emptyTuple ↔ ∀ x,unary E ρ p x := by
  rw [eval_allClose]
  constructor
  · intro h x; exact h ![x]
  · intro h x
    have e : ![x 0]=x := by funext i; fin_cases i; rfl
    rw [←e]
    exact h _
lemma eval_allClose2 (E : SimpleGraph D) (ρ : P→D) (p : GraphFormula P 2) :
    (allClose p).eval E ρ emptyTuple ↔ ∀ x y,binary E ρ p x y := by
  rw [eval_allClose]
  constructor
  · intro h x y; exact h ![x,y]
  · intro h x
    have e : ![x 0,x 1]=x := by funext i; fin_cases i <;> rfl
    rw [←e]
    exact h _ _

def relInv (p : GraphFormula P 2) : GraphFormula P 2 := at2 p 1 0
def relComp (p q : GraphFormula P 2) : GraphFormula P 2 :=
  .ex (conj (at2 q 0 2) (at2 p 2 1))
def relEq (p q : GraphFormula P 2) : GraphFormula P 0 := allClose (iffF p q)

@[simp] lemma eval_relInv (E : SimpleGraph D) (ρ : P→D) (p : GraphFormula P 2) (x y : D) :
    binary E ρ (relInv p) x y ↔ binary E ρ p y x := by
  unfold binary relInv
  rw [eval_at2]
  rfl
@[simp] lemma eval_relComp (E : SimpleGraph D) (ρ : P→D) (p q : GraphFormula P 2) (x y : D) :
    binary E ρ (relComp p q) x y ↔ ∃ z,binary E ρ q x z ∧ binary E ρ p z y := by
  unfold binary relComp
  change (∃ z,(conj (at2 q 0 2) (at2 p 2 1)).eval E ρ (Fin.snoc ![x,y] z)) ↔ _
  apply exists_congr
  intro z
  rw [eval_conj,eval_at2,eval_at2]
  rfl
@[simp] lemma eval_relEq (E : SimpleGraph D) (ρ : P→D) (p q : GraphFormula P 2) :
    (relEq p q).eval E ρ emptyTuple ↔ ∀ x y,binary E ρ p x y ↔ binary E ρ q x y := by
  rw [relEq,eval_allClose2]
  exact forall_congr' (fun x => forall_congr' (fun y => eval_iffF E ρ ![x,y] p q))

lemma eval_exactOne (E : SimpleGraph D) (ρ : P→D) (p : GraphFormula P 2) (x : D) :
    unary E ρ (exactFiber (m:=1) 1 p) x ↔ ∃ y,binary E ρ p x y ∧ ∀ z,binary E ρ p x z → z=y := by
  unfold unary
  rw [eval_exactFiber]
  have app (y : Fin 1→D) : Fin.append ![x] y=![x,y 0] := by funext i; fin_cases i <;> rfl
  have e : {y : Fin 1→D // p.eval E ρ (Fin.append ![x] y)} ≃ {y : D // binary E ρ p x y} :=
    { toFun := fun y => ⟨y.val 0,by simpa only [binary,app] using y.property⟩
      invFun := fun y => ⟨![y.val],by rw [app]; exact y.property⟩
      left_inv := fun y => Subtype.ext (by funext i; fin_cases i; rfl)
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e,Nat.card_eq_one_iff_exists]
  constructor
  · rintro ⟨_,⟨y,hy⟩,h⟩
    exact ⟨y,hy,fun z hz => congrArg Subtype.val (h ⟨z,hz⟩)⟩
  · rintro ⟨y,hy,h⟩
    have h' : ∀ z : {y : D // binary E ρ p x y},z=⟨y,hy⟩ :=
      fun z => Subtype.ext (h z.val z.property)
    have hcard : Nat.card {y : D // binary E ρ p x y}=1 := Nat.card_eq_one_iff_exists.mpr ⟨⟨y,hy⟩,h'⟩
    have hf : Finite {y : D // binary E ρ p x y} := Nat.finite_of_card_ne_zero (by rw [hcard]; decide)
    have hf' : Finite {y : Fin 1→D // p.eval E ρ (Fin.append ![x] y)} := Finite.of_equiv _ e.symm
    exact ⟨Set.finite_coe_iff.mp (show Finite ↥({y : Fin 1→D | p.eval E ρ (Fin.append ![x] y)} : Set (Fin 1→D)) from hf'),⟨⟨y,hy⟩,h'⟩⟩

noncomputable def permSentence (p : GraphFormula P 2) : GraphFormula P 0 :=
  conj (allClose (impl mainFormula (exactFiber (m:=1) 1 p)))
    (allClose (impl mainFormula (exactFiber (m:=1) 1 (relInv p))))

def PermConditions (E : SimpleGraph D) (ρ : P→D) (p : GraphFormula P 2) : Prop :=
  (∀ x,unary E ρ mainFormula x → ∃ y,binary E ρ p x y ∧ ∀ z,binary E ρ p x z → z=y) ∧
  (∀ y,unary E ρ mainFormula y → ∃ x,binary E ρ p x y ∧ ∀ z,binary E ρ p z y → z=x)

lemma eval_permSentence (E : SimpleGraph D) (ρ : P→D) (p : GraphFormula P 2) :
    (permSentence p).eval E ρ emptyTuple ↔ PermConditions E ρ p := by
  unfold permSentence PermConditions
  rw [eval_conj,eval_allClose1,eval_allClose1]
  have e (q : GraphFormula P 2) (x : D) :
      unary E ρ (impl mainFormula (exactFiber (m:=1) 1 q)) x ↔
      (unary E ρ mainFormula x → unary E ρ (exactFiber (m:=1) 1 q) x) := eval_impl E ρ ![x] _ _
  simp only [e,eval_exactOne,eval_relInv]

abbrev MainDomain (E : SimpleGraph D) (ρ : P→D) := {x : D // unary E ρ mainFormula x}
def PermRel (E : SimpleGraph D) (ρ : P→D) (p : GraphFormula P 2) (f : Equiv.Perm (MainDomain E ρ)) : Prop :=
  ∀ x y,binary E ρ p x y ↔ ∃ hx : unary E ρ mainFormula x, ∃ hy : unary E ρ mainFormula y,
    f ⟨x,hx⟩=⟨y,hy⟩

def OnMain (E : SimpleGraph D) (ρ : P→D) (p : GraphFormula P 2) : Prop :=
  ∀ x y,binary E ρ p x y → unary E ρ mainFormula x ∧ unary E ρ mainFormula y

lemma edgeSuccessor_onMain (E : SimpleGraph D) (ρ : P→D) (i j : Fin 4) : OnMain E ρ (edgeSuccessor i j) := by
  intro x y h
  obtain ⟨hx,hy,_⟩ := (eval_edgeSuccessor E ρ i j x y).mp h
  exact ⟨hx,hy⟩

noncomputable def permutationFromConditions (E : SimpleGraph D) (ρ : P→D) (p : GraphFormula P 2)
    (hmain : OnMain E ρ p) (h : PermConditions E ρ p) : Equiv.Perm (MainDomain E ρ) := by
  classical
  let f (x : MainDomain E ρ) := (h.1 x.val x.property).choose
  let g (y : MainDomain E ρ) := (h.2 y.val y.property).choose
  have hf (x : MainDomain E ρ) := (h.1 _ x.property).choose_spec
  have hg (y : MainDomain E ρ) := (h.2 _ y.property).choose_spec
  let F (x : MainDomain E ρ) : MainDomain E ρ := ⟨f x,(hmain _ _ (hf x).1).2⟩
  let G (y : MainDomain E ρ) : MainDomain E ρ := ⟨g y,(hmain _ _ (hg y).1).1⟩
  exact ⟨F,G,fun x => Subtype.ext ((hg (F x)).2 x.val (hf x).1).symm,
    fun y => Subtype.ext ((hf (G y)).2 y.val (hg y).1).symm⟩

theorem permutationFromConditions_read (E : SimpleGraph D) (ρ : P→D) (p : GraphFormula P 2)
    (hmain : OnMain E ρ p) (h : PermConditions E ρ p) :
    PermRel E ρ p (permutationFromConditions E ρ p hmain h) := by
  intro x y
  constructor
  · intro hr
    obtain ⟨hx,hy⟩ := hmain x y hr
    refine ⟨hx,hy,Subtype.ext ?_⟩
    exact ((h.1 x hx).choose_spec.2 y hr).symm
  · rintro ⟨hx,hy,he⟩
    have e := congrArg Subtype.val he
    change (h.1 x hx).choose=y at e
    rw [←e]
    exact (h.1 x hx).choose_spec.1

lemma PermRel.conditions {E : SimpleGraph D} {ρ : P→D} {p : GraphFormula P 2}
    {f : Equiv.Perm (MainDomain E ρ)} (h : PermRel E ρ p f) : PermConditions E ρ p := by
  constructor
  · intro x hx
    let y := f ⟨x,hx⟩
    refine ⟨y.val,(h _ _).mpr ⟨hx,y.property,rfl⟩,?_⟩
    intro z hz
    obtain ⟨hx',hz',e⟩ := (h _ _).mp hz
    exact (congrArg Subtype.val e).symm
  · intro y hy
    let x := f.symm ⟨y,hy⟩
    refine ⟨x.val,(h _ _).mpr ⟨x.property,hy,f.apply_symm_apply _⟩,?_⟩
    intro z hz
    obtain ⟨hz',hy',e⟩ := (h _ _).mp hz
    have e' : (⟨z,hz'⟩ : MainDomain E ρ)=x := f.injective (e.trans (f.apply_symm_apply _).symm)
    exact congrArg Subtype.val e'

lemma PermRel.inv {E : SimpleGraph D} {ρ : P→D} {p : GraphFormula P 2}
    {f : Equiv.Perm (MainDomain E ρ)} (h : PermRel E ρ p f) : PermRel E ρ (relInv p) f⁻¹ := by
  intro x y
  rw [eval_relInv,h]
  constructor
  · rintro ⟨hy,hx,e⟩
    exact ⟨hx,hy,by change f.symm ⟨x,hx⟩=⟨y,hy⟩; rw [←e,f.symm_apply_apply]⟩
  · rintro ⟨hx,hy,e⟩
    refine ⟨hy,hx,?_⟩
    change f.symm ⟨x,hx⟩=⟨y,hy⟩ at e
    rw [←e,f.apply_symm_apply]

lemma PermRel.comp {E : SimpleGraph D} {ρ : P→D} {p q : GraphFormula P 2}
    {f g : Equiv.Perm (MainDomain E ρ)} (h : PermRel E ρ p f) (h' : PermRel E ρ q g) :
    PermRel E ρ (relComp p q) (f*g) := by
  intro x y
  rw [eval_relComp]
  constructor
  · rintro ⟨z,hz,hy⟩
    obtain ⟨hx,hz',e⟩ := (h' x z).mp hz
    obtain ⟨hz'',hy',e'⟩ := (h z y).mp hy
    exact ⟨hx,hy',by rw [Equiv.Perm.mul_apply,e]; exact e'⟩
  · rintro ⟨hx,hy,e⟩
    let z := g ⟨x,hx⟩
    exact ⟨z.val,(h' x _).mpr ⟨hx,z.property,rfl⟩,(h _ y).mpr ⟨z.property,hy,e⟩⟩

lemma PermRel.eq_iff {E : SimpleGraph D} {ρ : P→D} {p q : GraphFormula P 2}
    {f g : Equiv.Perm (MainDomain E ρ)} (h : PermRel E ρ p f) (h' : PermRel E ρ q g) :
    (relEq p q).eval E ρ emptyTuple ↔ f=g := by
  rw [eval_relEq]
  constructor
  · intro hr
    apply Equiv.ext
    intro x
    let y := f x
    have hp := (h x.val y.val).mpr ⟨x.property,y.property,rfl⟩
    obtain ⟨_,_,he⟩ := (h' x.val y.val).mp ((hr x.val y.val).mp hp)
    exact he.symm
  · intro e x y
    rw [h,h',e]

noncomputable def conjugateFormula (p q : GraphFormula P 2) : GraphFormula P 2 :=
  relComp (relComp q p) (relInv q)
noncomputable def squareFormula (p : GraphFormula P 2) : GraphFormula P 2 := relComp p p
noncomputable def cubeFormula (p : GraphFormula P 2) : GraphFormula P 2 := relComp (squareFormula p) p
noncomputable def bsRelation (p q : GraphFormula P 2) : GraphFormula P 0 :=
  relEq (conjugateFormula (squareFormula p) q) (cubeFormula p)
noncomputable def commRelation (p q : GraphFormula P 2) : GraphFormula P 0 :=
  relEq (relComp p (conjugateFormula p q)) (relComp (conjugateFormula p q) p)
noncomputable def obstructionSentence : GraphFormula P 0 :=
  conj (permSentence aFormula) (conj (permSentence tFormula)
    (conj (bsRelation aFormula tFormula) (.neg (commRelation aFormula tFormula))))

lemma PermRel.conjugate {E : SimpleGraph D} {ρ : P→D} {p q : GraphFormula P 2}
    {f g : Equiv.Perm (MainDomain E ρ)} (h : PermRel E ρ p f) (h' : PermRel E ρ q g) :
    PermRel E ρ (conjugateFormula p q) (g*f*g⁻¹) := (h'.comp h).comp h'.inv
lemma PermRel.square {E : SimpleGraph D} {ρ : P→D} {p : GraphFormula P 2}
    {f : Equiv.Perm (MainDomain E ρ)} (h : PermRel E ρ p f) : PermRel E ρ (squareFormula p) (f^2) := by
  simpa [squareFormula,pow_two] using h.comp h
lemma PermRel.cube {E : SimpleGraph D} {ρ : P→D} {p : GraphFormula P 2}
    {f : Equiv.Perm (MainDomain E ρ)} (h : PermRel E ρ p f) : PermRel E ρ (cubeFormula p) (f^3) := by
  simpa [cubeFormula,pow_succ] using h.square.comp h
lemma PermRel.bs_iff {E : SimpleGraph D} {ρ : P→D} {p q : GraphFormula P 2}
    {f g : Equiv.Perm (MainDomain E ρ)} (h : PermRel E ρ p f) (h' : PermRel E ρ q g) :
    (bsRelation p q).eval E ρ emptyTuple ↔ g*f^2*g⁻¹=f^3 := (h.square.conjugate h').eq_iff h.cube
lemma PermRel.comm_iff {E : SimpleGraph D} {ρ : P→D} {p q : GraphFormula P 2}
    {f g : Equiv.Perm (MainDomain E ρ)} (h : PermRel E ρ p f) (h' : PermRel E ρ q g) :
    (commRelation p q).eval E ρ emptyTuple ↔ f*(g*f*g⁻¹)=(g*f*g⁻¹)*f :=
  (h.comp (h.conjugate h')).eq_iff ((h.conjugate h').comp h)

theorem obstruction_no_finite_model (E : SimpleGraph D) [Finite D] (ρ : P→D) :
    ¬(obstructionSentence.eval E ρ emptyTuple) := by
  unfold obstructionSentence
  rw [eval_conj,eval_conj,eval_conj,eval_permSentence,eval_permSentence]
  rintro ⟨ha,ht,hr,hn⟩
  let A := permutationFromConditions E ρ aFormula (edgeSuccessor_onMain _ _ 0 1) ha
  let T := permutationFromConditions E ρ tFormula (edgeSuccessor_onMain _ _ 2 3) ht
  have ea : PermRel E ρ aFormula A := permutationFromConditions_read _ _ _ _ _
  have et : PermRel E ρ tFormula T := permutationFromConditions_read _ _ _ _ _
  have e := (ea.bs_iff et).mp hr
  exact hn ((ea.comm_iff et).mpr (finite_obstruction A T e))

variable {H : Type*} [Group H]
noncomputable def mainAction (a t : H) (ha : a≠1) (ht : t≠1) (ρ : P→Vertex H Unit) (g : H) :
    Equiv.Perm (MainDomain (graph a t) ρ) :=
  {toFun := fun x => ⟨(action g x.val.1,mainTag),(graph_main_read a t ha ht ρ _).mpr rfl⟩
   invFun := fun x => ⟨(action g⁻¹ x.val.1,mainTag),(graph_main_read a t ha ht ρ _).mpr rfl⟩
   left_inv := fun x => Subtype.ext (by
     apply Prod.ext
     · simp [action]
     · exact ((graph_main_read a t ha ht ρ _).mp x.property).symm)
   right_inv := fun x => Subtype.ext (by
     apply Prod.ext
     · simp [action]
     · exact ((graph_main_read a t ha ht ρ _).mp x.property).symm)}

noncomputable def mainActionHom (a t : H) (ha : a≠1) (ht : t≠1) (ρ : P→Vertex H Unit) :
    H →* Equiv.Perm (MainDomain (graph a t) ρ) where
  toFun := mainAction a t ha ht ρ
  map_one' := by
    apply Equiv.ext
    intro x
    apply Subtype.ext
    apply Prod.ext
    · simp [mainAction,action]
    · exact ((graph_main_read a t ha ht ρ _).mp x.property).symm
  map_mul' g h := by
    apply Equiv.ext
    intro x
    apply Subtype.ext
    simp [mainAction,action,Equiv.Perm.mul_apply,mul_assoc]

lemma mainActionHom_injective (a t : H) (ha : a≠1) (ht : t≠1) (ρ : P→Vertex H Unit) :
    Function.Injective (mainActionHom a t ha ht ρ) := by
  intro g h e
  let x : MainDomain (graph a t) ρ := ⟨((1,()),mainTag),(graph_main_read a t ha ht ρ _).mpr rfl⟩
  have e' := congrArg (fun f : Equiv.Perm (MainDomain (graph a t) ρ) => (f x).val.1.1) e
  simpa [mainActionHom,mainAction,action,x] using e'

lemma mainAction_a (a t : H) (ha : a≠1) (ht : t≠1) (ρ : P→Vertex H Unit) :
    PermRel (graph a t) ρ aFormula (mainActionHom a t ha ht ρ a) := by
  intro x y
  rw [graph_a_read a t ha ht]
  constructor
  · rintro ⟨hx,hy,e⟩
    exact ⟨(graph_main_read a t ha ht ρ x).mpr hx,(graph_main_read a t ha ht ρ y).mpr hy,
      Subtype.ext (Prod.ext e.symm hy.symm)⟩
  · rintro ⟨hx,hy,e⟩
    exact ⟨(graph_main_read a t ha ht ρ x).mp hx,(graph_main_read a t ha ht ρ y).mp hy,
      (congrArg (fun z : MainDomain (graph a t) ρ => z.val.1) e).symm⟩

lemma mainAction_t (a t : H) (ha : a≠1) (ht : t≠1) (ρ : P→Vertex H Unit) :
    PermRel (graph a t) ρ tFormula (mainActionHom a t ha ht ρ t) := by
  intro x y
  rw [graph_t_read a t ha ht]
  constructor
  · rintro ⟨hx,hy,e⟩
    exact ⟨(graph_main_read a t ha ht ρ x).mpr hx,(graph_main_read a t ha ht ρ y).mpr hy,
      Subtype.ext (Prod.ext e.symm hy.symm)⟩
  · rintro ⟨hx,hy,e⟩
    exact ⟨(graph_main_read a t ha ht ρ x).mp hx,(graph_main_read a t ha ht ρ y).mp hy,
      (congrArg (fun z : MainDomain (graph a t) ρ => z.val.1) e).symm⟩

theorem obstruction_in_graph (a t : H) (ha : a≠1) (ht : t≠1) (ρ : P→Vertex H Unit)
    (hr : t*a^2*t⁻¹=a^3) (hn : a*(t*a*t⁻¹)≠(t*a*t⁻¹)*a) :
    obstructionSentence.eval (graph a t) ρ emptyTuple := by
  have ea := mainAction_a a t ha ht ρ
  have et := mainAction_t a t ha ht ρ
  let f := mainActionHom a t ha ht ρ
  unfold obstructionSentence
  rw [eval_conj,eval_conj,eval_conj,eval_permSentence,eval_permSentence]
  refine ⟨ea.conditions,et.conditions,(ea.bs_iff et).mpr ?_,?_⟩
  · change f t * (f a)^2 * (f t)⁻¹ = (f a)^3
    simpa only [map_mul,map_pow,map_inv] using congrArg f hr
  · change ¬(commRelation aFormula tFormula).eval (graph a t) ρ emptyTuple
    rw [ea.comm_iff et]
    intro e
    apply hn
    apply mainActionHom_injective a t ha ht ρ
    simpa only [map_mul,map_inv] using e

#print axioms obstruction_no_finite_model
#print axioms obstruction_in_graph
end GraphFormula
end GarciaRegular
