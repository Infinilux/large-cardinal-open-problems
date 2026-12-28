import WAPWeak
import Mathlib.ModelTheory.Semantics
import Mathlib.ModelTheory.Satisfiability

open FirstOrder FirstOrder.Language Set Function
open scoped FirstOrder Classical
namespace HiddenClique
noncomputable section

/-- Exactly the visible finite relational signature: one unary and
three binary symbols. -/
inductive VRel : ℕ → Type
  | unary : VRel 1
  | graph : VRel 2
  | s : VRel 2
  | t : VRel 2

abbrev V : Language := ⟨fun _ => Empty,VRel⟩
instance : V.IsRelational := fun _ => inferInstanceAs (IsEmpty Empty)

def relTag : (Σ n, V.Relations n) → Fin 4
  | ⟨_,.unary⟩ => 0
  | ⟨_,.graph⟩ => 1
  | ⟨_,.s⟩ => 2
  | ⟨_,.t⟩ => 3

theorem relTag_injective : Function.Injective relTag := by
  rintro ⟨_,a⟩ ⟨_,b⟩ h; cases a <;> cases b <;> (first | rfl | contradiction)
instance : Finite (Σ n, V.Relations n) := Finite.of_injective relTag relTag_injective
instance : Finite (Σ n, V.Functions n) := Finite.of_injective (fun a => (Empty.elim a.2 : Unit)) (fun a => a.2.elim)

@[instance_reducible] def visibleStructure {A : Type} (d : Data A) : V.Structure A where
  funMap := fun {_} f => Empty.elim f
  RelMap := fun r v => match r with
    | .unary => d.U (v 0)
    | .graph => d.G (v 0) (v 1)
    | .s => d.S (v 0) (v 1)
    | .t => d.T (v 0) (v 1)

instance Hstruct : V.Structure ℕ := visibleStructure H

def nativeEquiv {A B : Type} (d : Data A) (e : Data B) (f : A ≃ B) (h : VisiblePres d e f Set.univ) :
    @V.Equiv A B (visibleStructure d) (visibleStructure e) := by
  let _ : V.Structure A := visibleStructure d
  let _ : V.Structure B := visibleStructure e
  refine {toEquiv := f,map_fun' := fun {_} r => Empty.elim r,map_rel' := ?_}
  intro n r v
  cases r
  · exact (h.U _ (mem_univ _)).symm
  · exact (h.G _ (mem_univ _) _ (mem_univ _)).symm
  · exact (h.S _ (mem_univ _) _ (mem_univ _)).symm
  · exact (h.T _ (mem_univ _) _ (mem_univ _)).symm

/-- The ordinary first-order formulas for visible atoms. -/
def eqF {α : Type} (x y : α) : V.Formula α := (Term.var x).equal (Term.var y)
def uF {α : Type} (x : α) : V.Formula α := Relations.formula₁ VRel.unary (.var x)
def gF {α : Type} (x y : α) : V.Formula α := Relations.formula₂ VRel.graph (.var x) (.var y)
def sF {α : Type} (x y : α) : V.Formula α := Relations.formula₂ VRel.s (.var x) (.var y)
def tF {α : Type} (x y : α) : V.Formula α := Relations.formula₂ VRel.t (.var x) (.var y)

@[simp] theorem eqF_real {A α : Type} (d : Data A) (v : α→A) (x y : α) :
    @Formula.Realize V A (visibleStructure d) α (eqF x y) v ↔ v x=v y := by
  let _ : V.Structure A := visibleStructure d
  simp [eqF,Formula.realize_equal]
@[simp] theorem uF_real {A α : Type} (d : Data A) (v : α→A) (x : α) :
    @Formula.Realize V A (visibleStructure d) α (uF x) v ↔ d.U (v x) := by
  let _ : V.Structure A := visibleStructure d
  rw [uF,Formula.realize_rel₁]; rfl
@[simp] theorem gF_real {A α : Type} (d : Data A) (v : α→A) (x y : α) :
    @Formula.Realize V A (visibleStructure d) α (gF x y) v ↔ d.G (v x) (v y) := by
  let _ : V.Structure A := visibleStructure d
  rw [gF,Formula.realize_rel₂]; rfl
@[simp] theorem sF_real {A α : Type} (d : Data A) (v : α→A) (x y : α) :
    @Formula.Realize V A (visibleStructure d) α (sF x y) v ↔ d.S (v x) (v y) := by
  let _ : V.Structure A := visibleStructure d
  rw [sF,Formula.realize_rel₂]; rfl
@[simp] theorem tF_real {A α : Type} (d : Data A) (v : α→A) (x y : α) :
    @Formula.Realize V A (visibleStructure d) α (tF x y) v ↔ d.T (v x) (v y) := by
  let _ : V.Structure A := visibleStructure d
  rw [tF,Formula.realize_rel₂]; rfl

/-- A positive or negative formula, according to a Boolean sign. -/
def signed {α : Type} (b : Bool) (φ : V.Formula α) : V.Formula α := if b then φ else φ.not

theorem signed_real {A α : Type} [V.Structure A] (b : Bool) (φ : V.Formula α) (v : α→A) :
    (signed b φ).Realize v ↔ (φ.Realize v ↔ b=true) := by cases b <;> simp [signed]

/-- Injectivity of a finite tuple, in genuine FO syntax. -/
def injF (α : Type) [Finite α] : V.Formula α := Formula.iInf (fun p : α×α => if p.1=p.2 then ⊤ else (eqF p.1 p.2).not)

theorem injF_real {A α : Type} [Finite α] [V.Structure A] (v : α→A) : (injF α).Realize v ↔ Function.Injective v := by
  rw [injF,Formula.realize_iInf]
  constructor
  · intro h x y he
    by_contra hn
    specialize h (x,y)
    simp [hn,eqF,Formula.realize_equal,he] at h
  · intro h ⟨x,y⟩
    by_cases he : x=y
    · simp [he]
    · simp [he,eqF,Formula.realize_equal]
      exact fun hxy => he (h hxy)

/-- The matrix of a visible certificate, with roots free and markers
free. It explicitly enforces injectivity, a complete G-clique, all S
and T arcs, and every U-sign. -/
def certMatrix (n : ℕ) (b : Bool) : V.Formula (Fin n ⊕ Fin n) :=
  injF _ ⊓ (Formula.iInf (fun p : (Fin n ⊕ Fin n)×(Fin n ⊕ Fin n) => if p.1=p.2 then ⊤ else gF p.1 p.2)) ⊓
  (Formula.iInf (fun i : Fin n => sF (Sum.inr i) (Sum.inr (finRotate n i)))) ⊓
  (Formula.iInf (fun i : Fin n => tF (Sum.inr i) (Sum.inl i))) ⊓
  (Formula.iInf (fun i : Fin n => signed b (uF (Sum.inr i))))

/-- Existential visible definition of the hidden color. -/
def certF (n : ℕ) (b : Bool) : V.Formula (Fin n) :=
  if 3≤n then Formula.iExs (Fin n) (certMatrix n b) else ⊥

theorem certF_real {A : Type} (d : Data A) (n : ℕ) (b : Bool) (v : Fin n→A) :
    @Formula.Realize V A (visibleStructure d) (Fin n) (certF n b) v ↔
      ∃ (r z : Fin n ↪ A), (r : Fin n→A)=v ∧ Cert d r z b := by
  let _ : V.Structure A := visibleStructure d
  by_cases hn : 3≤n
  · rw [certF,ite_eq_left hn,Formula.realize_iExs]
    constructor
    · rintro ⟨w,hw⟩
      simp only [certMatrix,Formula.realize_inf,injF_real,Formula.realize_iInf,signed_real,uF_real,sF_real,tF_real] at hw
      obtain ⟨⟨⟨⟨hinj,hG⟩,hS⟩,hT⟩,hU⟩ := hw
      let r : Fin n ↪ A := ⟨v,fun x y h => Sum.inl.inj (hinj (show Sum.elim v w (.inl x)=Sum.elim v w (.inl y) from h))⟩
      let z : Fin n ↪ A := ⟨w,fun x y h => Sum.inr.inj (hinj (show Sum.elim v w (.inr x)=Sum.elim v w (.inr y) from h))⟩
      refine ⟨r,z,rfl,⟨hn,?_,?_,hS,hT,hU⟩⟩
      · apply Set.disjoint_left.mpr
        rintro x ⟨i,hi⟩ ⟨j,hj⟩
        have he : (Sum.inl i : Fin n ⊕ Fin n)=Sum.inr j := hinj (hi.trans hj.symm)
        cases he
      · intro x hx y hy hne
        have hx' : x∈range (Sum.elim v w) := by rcases hx with ⟨i,hi⟩|⟨i,hi⟩; exact ⟨.inl i,hi⟩; exact ⟨.inr i,hi⟩
        have hy' : y∈range (Sum.elim v w) := by rcases hy with ⟨i,hi⟩|⟨i,hi⟩; exact ⟨.inl i,hi⟩; exact ⟨.inr i,hi⟩
        obtain ⟨i,rfl⟩ := hx'; obtain ⟨j,rfl⟩ := hy'
        have hh : i≠j := fun he => hne (congrArg _ he)
        simpa [hh,gF_real] using hG (i,j)
    · rintro ⟨r,z,hr,hc⟩
      subst v
      refine ⟨z,?_⟩
      simp only [certMatrix,Formula.realize_inf,injF_real,Formula.realize_iInf,signed_real,uF_real,sF_real,tF_real]
      refine ⟨⟨⟨⟨?_,?_⟩,hc.cycle⟩,hc.matching⟩,hc.sign⟩
      · intro x y he
        rcases x with i|i <;> rcases y with j|j
        · exact congrArg Sum.inl (r.injective he)
        · exact (Set.disjoint_left.mp hc.separate (mem_range_self i) (⟨j,he.symm⟩ : r i∈range z)).elim
        · exact (Set.disjoint_left.mp hc.separate (mem_range_self j) (⟨i,he⟩ : r j∈range z)).elim
        · exact congrArg Sum.inr (z.injective he)
      · intro ⟨i,j⟩
        by_cases hh : i=j
        · simp [hh]
        · simp only [hh,ite_false,gF_real]
          have hi : Sum.elim (r : Fin n→A) (z : Fin n→A) i∈range r∪range z := by
            rcases i with k|k; exact Or.inl (mem_range_self k); exact Or.inr (mem_range_self k)
          have hj : Sum.elim (r : Fin n→A) (z : Fin n→A) j∈range r∪range z := by
            rcases j with k|k; exact Or.inl (mem_range_self k); exact Or.inr (mem_range_self k)
          apply hc.clique _ hi _ hj
          intro he
          apply hh
          rcases i with i|i <;> rcases j with j|j
          · exact congrArg Sum.inl (r.injective he)
          · exact (Set.disjoint_left.mp hc.separate (mem_range_self i) (⟨j,he.symm⟩ : r i∈range z)).elim
          · exact (Set.disjoint_left.mp hc.separate (mem_range_self j) (⟨i,he⟩ : r j∈range z)).elim
          · exact congrArg Sum.inr (z.injective he)
  · simp only [certF,hn,ite_false,Formula.realize_bot]
    exact iff_of_false id (by rintro ⟨_,_,_,h⟩; exact hn h.size)

/-- In the actual generic, this certificate formula of an injective
size >=3 tuple defines its hidden bit, exactly. -/
theorem H_hidden_formula {n : ℕ} (hn : 3≤n) (r : Fin n ↪ ℕ) :
    (certF n true).Realize r ↔ H.P (range r) := by
  change @Formula.Realize V ℕ (visibleStructure H) _ _ _ ↔ _
  rw [certF_real]
  constructor
  · rintro ⟨r',z,he,h⟩
    have hr : r'=r := DFunLike.ext' he
    subst r'
    exact (H_valid.rule _ _ _ h).mpr rfl
  · intro h
    obtain ⟨z,hz⟩ := H_certifies r hn (H_valid.support _ h).2.2
    exact ⟨r,z,rfl,by simpa [h] using hz⟩

#print axioms certF_real
#print axioms H_hidden_formula
end
end HiddenClique
