import PureGraphFibers
import GadgetRecognition
import Mathlib.Data.Fin.VecNotation

/-! Actual pure graph formulas for the main vertices and the two
successor permutations. On our regular graph they recover precisely
the two original generator actions with no extra named predicates. -/
namespace GarciaRegular
namespace GraphFormula
open scoped Classical
variable {D P : Type*}
set_option linter.unusedSectionVars false

def unary (E : SimpleGraph D) (ρ : P→D) (p : GraphFormula P 1) (x : D) : Prop := p.eval E ρ ![x]
def binary (E : SimpleGraph D) (ρ : P→D) (p : GraphFormula P 2) (x y : D) : Prop := p.eval E ρ ![x,y]

def at1 (p : GraphFormula P 1) (i : Fin n) : GraphFormula P n := p.rename (fun _ => i)
def at2 (p : GraphFormula P 2) (i j : Fin n) : GraphFormula P n := p.rename ![i,j]
@[simp] lemma eval_at1 (E : SimpleGraph D) (ρ : P→D) (p : GraphFormula P 1) (i : Fin n) (x : Fin n→D) :
    (at1 p i).eval E ρ x ↔ unary E ρ p (x i) := by
  rw [at1,eval_rename]
  have e : x ∘ (fun _ : Fin 1 => i)=![x i] := by funext j; fin_cases j; rfl
  rw [e]
  rfl
@[simp] lemma eval_at2 (E : SimpleGraph D) (ρ : P→D) (p : GraphFormula P 2) (i j : Fin n) (x : Fin n→D) :
    (at2 p i j).eval E ρ x ↔ binary E ρ p (x i) (x j) := by
  rw [at2,eval_rename]
  have e : x ∘ ![i,j]=![x i,x j] := by funext l; fin_cases l <;> rfl
  rw [e]
  rfl

def triangleFree : GraphFormula P 1 :=
  .neg (exBlock 2 (conj (.adj (.inl 0) (.inl 1)) (conj (.adj (.inl 1) (.inl 2)) (.adj (.inl 2) (.inl 0)))))

lemma eval_triangleFree (E : SimpleGraph D) (ρ : P→D) (x : D) :
    unary E ρ triangleFree x ↔ NoTriangle E x := by
  unfold unary triangleFree NoTriangle
  change (¬(exBlock 2 _).eval E ρ ![x]) ↔ _
  rw [eval_exBlock]
  apply not_congr
  have e0 (u : Fin 2→D) : Fin.append ![x] u (0 : Fin 3)=x := by rfl
  have e1 (u : Fin 2→D) : Fin.append ![x] u (1 : Fin 3)=u 0 := by rfl
  have e2 (u : Fin 2→D) : Fin.append ![x] u (2 : Fin 3)=u 1 := by rfl
  simp only [eval_conj,eval,read,Sum.elim_inl,e0,e1,e2]
  constructor
  · rintro ⟨u,h⟩
    exact ⟨u 0,u 1,h⟩
  · rintro ⟨y,z,h⟩
    exact ⟨![y,z],h⟩

noncomputable def neighborCount (p : GraphFormula P 1) (k : ℕ) : GraphFormula P 1 :=
  exactFiber (m:=1) k (conj (.adj (.inl 0) (.inl 1)) (at1 p 1))

lemma eval_neighborCount (E : SimpleGraph D) (ρ : P→D) (p : GraphFormula P 1) (k : ℕ) (x : D)
    (hloc : ({y : D | E.Adj x y}).Finite) :
    unary E ρ (neighborCount p k) x ↔ Nat.card {y : D // E.Adj x y ∧ unary E ρ p y}=k := by
  classical
  unfold unary neighborCount
  rw [eval_exactFiber]
  have read (y : Fin 1→D) :
      (conj (.adj (.inl 0) (.inl 1)) (at1 p 1)).eval E ρ (Fin.append ![x] y) ↔ E.Adj x (y 0) ∧ unary E ρ p (y 0) := by
    rw [eval_conj,eval_at1]
    rfl
  have e : {y : Fin 1→D // (conj (.adj (.inl 0) (.inl 1)) (at1 p 1)).eval E ρ (Fin.append ![x] y)} ≃
      {y : D // E.Adj x y ∧ unary E ρ p y} :=
    { toFun := fun y => ⟨y.val 0,(read y.val).mp y.property⟩
      invFun := fun y => ⟨![y.val],(read ![y.val]).mpr y.property⟩
      left_inv := fun y => Subtype.ext (by funext i; fin_cases i; rfl)
      right_inv := fun _ => rfl }
  have hfin : Finite {y : D // E.Adj x y ∧ unary E ρ p y} := (hloc.subset (show {y : D | E.Adj x y ∧ unary E ρ p y} ⊆ {y : D | E.Adj x y} from fun _ h => h.1)).to_subtype
  have hfin' := Finite.of_equiv _ e.symm
  rw [Nat.card_congr e]
  exact and_iff_right (Set.finite_coe_iff.mp (show Finite ↥({y : Fin 1→D | (conj (.adj (.inl 0) (.inl 1)) (at1 p 1)).eval E ρ (Fin.append ![x] y)} : Set (Fin 1→D)) from hfin'))

noncomputable def leafFormula : GraphFormula P 1 :=
  conj triangleFree (neighborCount triangleFree 1)
noncomputable def nonleafCore : GraphFormula P 1 := conj triangleFree (.neg leafFormula)
noncomputable def mainFormula : GraphFormula P 1 :=
  conj triangleFree (neighborCount nonleafCore 4)
noncomputable def portFormula (i : Fin 4) : GraphFormula P 1 :=
  conj triangleFree (conj (neighborCount nonleafCore 2) (neighborCount leafFormula i.val))

lemma eval_leafFormula (E : SimpleGraph D) (ρ : P→D) (x : D) (hloc : ∀ z, {y : D | E.Adj z y}.Finite) :
    unary E ρ leafFormula x ↔ Leaves E x := by
  change (leafFormula.eval E ρ ![x]) ↔ _
  rw [leafFormula,eval_conj]
  change (unary E ρ triangleFree x ∧ unary E ρ (neighborCount triangleFree 1) x) ↔ _
  rw [eval_triangleFree,eval_neighborCount E ρ _ _ x (hloc x)]
  unfold Leaves
  rw [Nat.card_congr (Equiv.subtypeEquivRight (fun y : D => and_congr_right (a:=E.Adj x y) fun _ => eval_triangleFree E ρ y))]

lemma eval_nonleafCore (E : SimpleGraph D) (ρ : P→D) (x : D) (hloc : ∀ z, {y : D | E.Adj z y}.Finite) :
    unary E ρ nonleafCore x ↔ NoTriangle E x ∧ ¬Leaves E x := by
  unfold nonleafCore unary
  rw [eval_conj]
  exact and_congr (eval_triangleFree E ρ x) (not_congr (eval_leafFormula E ρ x hloc))

lemma eval_mainFormula (E : SimpleGraph D) (ρ : P→D) (x : D) (hloc : ∀ z, {y : D | E.Adj z y}.Finite) :
    unary E ρ mainFormula x ↔ Main E x := by
  change (mainFormula.eval E ρ ![x]) ↔ _
  rw [mainFormula,eval_conj]
  change (unary E ρ triangleFree x ∧ unary E ρ (neighborCount nonleafCore 4) x) ↔ _
  rw [eval_triangleFree,eval_neighborCount E ρ _ _ x (hloc x)]
  unfold Main
  rw [Nat.card_congr (Equiv.subtypeEquivRight (fun y : D => and_congr_right (a:=E.Adj x y) fun _ => eval_nonleafCore E ρ y hloc))]

lemma eval_portFormula (E : SimpleGraph D) (ρ : P→D) (i : Fin 4) (x : D) (hloc : ∀ z, {y : D | E.Adj z y}.Finite) :
    unary E ρ (portFormula i) x ↔ Port E i x := by
  change ((portFormula i).eval E ρ ![x]) ↔ _
  rw [portFormula,eval_conj,eval_conj]
  change (unary E ρ triangleFree x ∧ unary E ρ (neighborCount nonleafCore 2) x ∧
      unary E ρ (neighborCount leafFormula i.val) x) ↔ _
  rw [eval_triangleFree,eval_neighborCount E ρ _ _ x (hloc x),eval_neighborCount E ρ _ _ x (hloc x)]
  unfold Port
  have e1 := Nat.card_congr (Equiv.subtypeEquivRight (fun y : D => and_congr_right (a:=E.Adj x y) fun _ => eval_nonleafCore E ρ y hloc))
  have e2 := Nat.card_congr (Equiv.subtypeEquivRight (fun y : D => and_congr_right (a:=E.Adj x y) fun _ => eval_leafFormula E ρ y hloc))
  rw [e1,e2]

noncomputable def edgeSuccessor (i j : Fin 4) : GraphFormula P 2 :=
  conj (at1 mainFormula 0) (conj (at1 mainFormula 1)
    (exBlock 2 (conj (at1 (portFormula i) 2) (conj (at1 (portFormula j) 3)
      (conj (.adj (.inl 0) (.inl 2)) (conj (.adj (.inl 2) (.inl 3)) (.adj (.inl 3) (.inl 1))))))))

lemma eval_edgeSuccessor (E : SimpleGraph D) (ρ : P→D) (i j : Fin 4) (x y : D) :
    binary E ρ (edgeSuccessor i j) x y ↔
      unary E ρ mainFormula x ∧ unary E ρ mainFormula y ∧
      ∃ p q,unary E ρ (portFormula i) p ∧ unary E ρ (portFormula j) q ∧
        E.Adj x p ∧ E.Adj p q ∧ E.Adj q y := by
  unfold binary edgeSuccessor
  rw [eval_conj,eval_conj,eval_at1,eval_at1,eval_exBlock]
  simp only [Matrix.cons_val_zero,Matrix.cons_val_one]
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  have e0 (u : Fin 2→D) : Fin.append ![x,y] u (0 : Fin 4)=x := by rfl
  have e1 (u : Fin 2→D) : Fin.append ![x,y] u (1 : Fin 4)=y := by rfl
  have e2 (u : Fin 2→D) : Fin.append ![x,y] u (2 : Fin 4)=u 0 := by rfl
  have e3 (u : Fin 2→D) : Fin.append ![x,y] u (3 : Fin 4)=u 1 := by rfl
  simp only [eval_conj,eval_at1,eval,read,Sum.elim_inl,e0,e1,e2,e3]
  constructor
  · rintro ⟨u,h⟩
    exact ⟨u 0,u 1,h⟩
  · rintro ⟨p,q,h⟩
    exact ⟨![p,q],h⟩

variable {H J : Type*} [Group H]
lemma graph_local_finite (a t : H) (x : Vertex H J) : {y : Vertex H J | (graph a t).Adj x y}.Finite := by
  have h : Finite {y : Vertex H J // (graph a t).Adj x y} :=
    Finite.of_equiv _ (neighborTagEquiv a t x).symm
  exact Set.finite_coe_iff.mp (show Finite ↥({y : Vertex H J | (graph a t).Adj x y} : Set (Vertex H J)) from h)

theorem graph_main_read (a t : H) (ha : a≠1) (ht : t≠1) (ρ : P→Vertex H J) (x : Vertex H J) :
    unary (graph a t) ρ mainFormula x ↔ x.2=mainTag :=
  (eval_mainFormula _ _ _ (graph_local_finite a t)).trans (main_intrinsic a t ha ht x)
theorem graph_port_read (a t : H) (ha : a≠1) (ht : t≠1) (ρ : P→Vertex H J) (i : Fin 4) (x : Vertex H J) :
    unary (graph a t) ρ (portFormula i) x ↔ x.2=portTag i :=
  (eval_portFormula _ _ i _ (graph_local_finite a t)).trans (port_intrinsic a t ha ht i x)

lemma successor_read (a t : H) (ha : a≠1) (ht : t≠1) (ρ : P→Vertex H J) (i j : Fin 4)
    (hij : tagAdj (portTag i) (portTag j)) (x y : Vertex H J) :
    binary (graph a t) ρ (edgeSuccessor i j) x y ↔
    x.2=mainTag ∧ y.2=mainTag ∧ y.1=action (step a t (portTag i) (portTag j)) x.1 := by
  rw [eval_edgeSuccessor,graph_main_read a t ha ht,graph_main_read a t ha ht]
  apply and_congr_right
  intro hx
  apply and_congr_right
  intro hy
  have id₁ : step a t mainTag (portTag i)=1 := by unfold mainTag portTag coreTag step; simp [IsPort]
  have id₂ : step a t (portTag j) mainTag=1 := by unfold mainTag portTag coreTag step; simp [IsPort]
  have hmain : ∀ i : Fin 4, tagAdj mainTag (portTag i) := by decide
  constructor
  · rintro ⟨p,q,hp,hq,hxp,hpq,hqy⟩
    rw [graph_port_read a t ha ht] at hp hq
    have e1 := hxp.2
    have e2 := hpq.2
    have e3 := hqy.2
    rw [hx,hp,id₁] at e1
    rw [hp,hq] at e2
    rw [hq,hy,id₂] at e3
    simp [action] at e1 e3
    rw [e1] at e2
    exact e3.trans e2
  · intro e
    let p : Vertex H J := (x.1,portTag i)
    let q : Vertex H J := (y.1,portTag j)
    refine ⟨p,q,(graph_port_read a t ha ht ρ i p).mpr rfl,
      (graph_port_read a t ha ht ρ j q).mpr rfl,⟨?_,?_⟩,⟨hij,e⟩,⟨?_,?_⟩⟩
    · rw [hx]; exact hmain i
    · rw [hx]; simp [p,id₁,action]
    · rw [hy]; exact tag_adj_symm (hmain j)
    · rw [hy]; simp [q,id₂,action]

noncomputable def aFormula : GraphFormula P 2 := edgeSuccessor 0 1
noncomputable def tFormula : GraphFormula P 2 := edgeSuccessor 2 3
theorem graph_a_read (a t : H) (ha : a≠1) (ht : t≠1) (ρ : P→Vertex H J) (x y : Vertex H J) :
    binary (graph a t) ρ aFormula x y ↔ x.2=mainTag ∧ y.2=mainTag ∧ y.1=action a x.1 := by
  rw [aFormula,successor_read a t ha ht ρ 0 1 (by decide)]
  have h : step a t (portTag 0) (portTag 1)=a := by rfl
  rw [h]
theorem graph_t_read (a t : H) (ha : a≠1) (ht : t≠1) (ρ : P→Vertex H J) (x y : Vertex H J) :
    binary (graph a t) ρ tFormula x y ↔ x.2=mainTag ∧ y.2=mainTag ∧ y.1=action t x.1 := by
  rw [tFormula,successor_read a t ha ht ρ 2 3 (by decide)]
  have h : step a t (portTag 2) (portTag 3)=t := by rfl
  rw [h]

#print axioms graph_main_read
#print axioms graph_a_read
#print axioms graph_t_read
end GraphFormula
end GarciaRegular
