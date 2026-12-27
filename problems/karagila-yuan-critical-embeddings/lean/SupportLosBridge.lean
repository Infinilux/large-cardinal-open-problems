import UniformSupportChoice
import InternalLos

namespace UniformSupportChoice
namespace LosBridge

open KaragilaYuan.InternalLos

universe u v w i x

variable {G : Type u} [Group G] {P : Type v} [MulAction G P]
variable {A : Type w} [MulAction G A] {I : Type i} {V : Type x}

/-- Admissibility is witnessed by a code and a finite support, not by
membership in the full metatheoretic function space. -/
def RealizedSet (H : ℕ → Subgroup G) (Γ : Set P) (S : I → Prop) : Prop :=
  ∃ N : Set (P × I), (∃ m, GroundFixedAt H m N) ∧
    S = fun i => i ∈ realize Γ N

def RealizedGraph (H : ℕ → Subgroup G) (child : A → A → Prop)
    (Γ : Set P) (eval : A → V) (R : I → V → Prop) : Prop :=
  ∃ N : Set (P × (I × A)), ChoiceCodeHS H child N ∧
    R = fun i v => (i,v) ∈ evalChoiceGraph Γ eval N

/-- Ordinary internal set/name operations, kept separate from collection
and choice. The graph operations concern only coded constants and unions. -/
structure RealizationClosure (H : ℕ → Subgroup G) (child : A → A → Prop)
    (Γ : Set P) (eval : A → V) : Prop where
  whole : RealizedSet H Γ (fun _ : I => True)
  empty : RealizedSet H Γ (fun _ : I => False)
  inter : ∀ {S T : I → Prop}, RealizedSet H Γ S → RealizedSet H Γ T →
    RealizedSet H Γ (fun i => S i ∧ T i)
  compl : ∀ {S : I → Prop}, RealizedSet H Γ S → RealizedSet H Γ (fun i => ¬S i)
  const : ∀ {S : I → Prop}, RealizedSet H Γ S → ∀ v : V,
    RealizedGraph H child Γ eval (fun i x => S i ∧ x = v)
  unionGraph : ∀ {R S : I → V → Prop}, RealizedGraph H child Γ eval R →
    RealizedGraph H child Γ eval S →
      RealizedGraph H child Γ eval (fun i x => R i x ∨ S i x)

def realizedData {H : ℕ → Subgroup G} {child : A → A → Prop}
    {Γ : Set P} {eval : A → V} (C : RealizationClosure (I := I) H child Γ eval) :
    InternalData I V where
  SetOK := RealizedSet H Γ
  GraphOK := RealizedGraph H child Γ eval
  wholeOK := C.whole
  emptyOK := C.empty
  interOK := C.inter
  complOK := C.compl
  constantOnOK := C.const
  unionGraphOK := C.unionGraph

/-- Countable completeness is used only on supported names for sequences.
The finite filter laws come from the same internal U used by Łoś. -/
def CompleteOnNames {H : ℕ → Subgroup G} {child : A → A → Prop}
    {Γ : Set P} {eval : A → V} (C : RealizationClosure (I := I) H child Γ eval)
    (U : KaragilaYuan.InternalLos.InternalU (realizedData C)) : Prop :=
  ∀ N : Set (P × (ℕ × I)), (∃ m, GroundFixedAt H m N) →
    (∀ n, U.Large (fun i => i ∈ realize Γ (groundSlice N n))) →
    U.Large (fun i => ∀ n, i ∈ realize Γ (groundSlice N n))

def measureOf {W : InternalData I V} (U : KaragilaYuan.InternalLos.InternalU W)
    : Set (Set I) :=
  {S | U.Large (fun i => i ∈ S)}

theorem measureOf_internal {H : ℕ → Subgroup G} {child : A → A → Prop}
    {Γ : Set P} {eval : A → V} (C : RealizationClosure (I := I) H child Γ eval)
    (U : KaragilaYuan.InternalLos.InternalU (realizedData C)) (hcc : CompleteOnNames C U) :
    UniformSupportChoice.InternalU H Γ (measureOf U) := by
  classical
  constructor
  · intro h
    change U.Large (fun i => i ∈ (∅ : Set I)) at h
    exact U.proper (by simpa only [Set.mem_empty_iff_false] using h)
  · intro N hN
    have ha : (realizedData C).SetOK (fun i => i ∈ realize Γ N) := ⟨N,hN,rfl⟩
    by_cases h : U.Large (fun i => i ∈ realize Γ N)
    · exact Or.inl h
    · exact Or.inr ((U.complement ha).mpr h)
  · intro N hN hl
    change U.Large (fun i => i ∈ ⋂ n, realize Γ (groundSlice N n))
    have h := hcc N hN hl
    simpa only [Set.mem_iInter] using h

/-- For each actually admissible nonempty family, expose the input to
Section 3. A cutoff and truth/symmetry clauses are supplied, not a
partial or total choice function. -/
def FamilyFormulaInputs {H : ℕ → Subgroup G} {child : A → A → Prop}
    {Γ : Set P} {eval : A → V} (C : RealizationClosure (I := I) H child Γ eval) : Prop :=
  ∀ R : I → V → Prop, (realizedData C).GraphOK R → (∀ i, ∃ v, R i v) →
    ∃ (bounded : A → Prop) (m : ℕ),
      (∀ i, ∃ a, bounded a ∧ HS H child a ∧ R i (eval a)) ∧
      Nonempty (FormulaInterface H child bounded Γ eval (fun i => {v | R i v}) m)

/-- The partial name graph from Section 3 is now the internal U-choice
required in the existential step of Section 3's ultrapower argument. -/
theorem realized_uChoice {H : ℕ → Subgroup G} {child : A → A → Prop}
    {Γ : Set P} {eval : A → V} (C : RealizationClosure (I := I) H child Γ eval)
    (U : KaragilaYuan.InternalLos.InternalU (realizedData C))
    (hmono : Antitone H) (hcc : CompleteOnNames C U) (hF : FamilyFormulaInputs C) :
    UChoice U := by
  intro R hR hne
  obtain ⟨bounded,m,hcover,⟨F⟩⟩ := hF R hR hne
  obtain ⟨S,N,hS,hN,hLarge,hdom,hfun,hval⟩ :=
    internal_u_choice hmono (measureOf_internal C U hcc) hcover F
  refine ⟨(fun i => i ∈ realize Γ S),(fun i v => (i,v) ∈ evalChoiceGraph Γ eval N),
      ⟨S,hS,rfl⟩,hLarge,⟨N,hN,rfl⟩,?_,?_⟩
  · intro i hi
    obtain ⟨x,hx⟩ := (hdom i).mp hi
    exact ⟨x,hx,fun y hy => hfun i y x hy hx⟩
  · intro i x hx
    exact ⟨(hdom i).mpr ⟨x,hx⟩,hval i x hx⟩

/-- Full first-order Łoś with the constructed U-choice premise removed.
Ordinary base-model Separation/Collection are explicit non-choice inputs. -/
theorem los_from_uniform_support {H : ℕ → Subgroup G} {child : A → A → Prop}
    {Γ : Set P} {eval : A → V} (C : RealizationClosure (I := I) H child Γ eval)
    (U : KaragilaYuan.InternalLos.InternalU (realizedData C))
    (hmono : Antitone H) (hcc : CompleteOnNames C U) (hF : FamilyFormulaInputs C)
    {base : V → V → Prop} (D : BaseClosure (realizedData C) base) (dummy : V)
    {n : Nat} (φ : Formula n) (env : Fin n → IFun (realizedData C)) :
    KaragilaYuan.InternalLos.realize (ultraMem D U) φ (fun i => classOf D U (env i)) ↔
      U.Large (evSet base φ env) :=
  los D U (realized_uChoice C U hmono hcc hF) dummy φ env

#print axioms UniformSupportChoice.LosBridge.realized_uChoice
#print axioms UniformSupportChoice.LosBridge.los_from_uniform_support

end LosBridge
end UniformSupportChoice

