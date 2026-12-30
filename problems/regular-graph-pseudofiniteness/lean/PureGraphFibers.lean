import PureGraphLogic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.SetTheory.Cardinal.NatCard

/-! First-order finite-fiber counting with arbitrary tuple arities.
Uniformity, positivity and containment are expressed by actual graph
sentences and transported by the proved elementary embedding. -/
namespace GarciaRegular
namespace GraphFormula
open scoped Classical
variable {P D : Type*} {n m k : ℕ}
set_option linter.unusedSectionVars false

def blockIdx (n m k : ℕ) (i : Fin k) (j : Fin m) : Fin (n+k*m) :=
  Fin.natAdd n (finProdFinEquiv (i,j))

def rowIdx (n m k : ℕ) (i : Fin k) : Fin (n+m) → Fin (n+k*m) :=
  Fin.addCases (Fin.castAdd (k*m)) (blockIdx n m k i)

lemma rowIdx_eval (x : Fin n → D) (y : Fin (k*m) → D) (i : Fin k) :
    Fin.append x y ∘ rowIdx n m k i = Fin.append x (fun j : Fin m => y (finProdFinEquiv (i,j))) := by
  funext l
  refine Fin.addCases ?_ ?_ l <;> intro j <;> simp [rowIdx,blockIdx]

noncomputable def atLeastFiber (k : ℕ) (p : GraphFormula P (n+m)) : GraphFormula P n :=
  exBlock (k*m) (conj
    (conjFin (fun i : Fin k => p.rename (rowIdx n m k i)))
    (conjFin (fun ij : {ij : Fin k × Fin k // ij.1 ≠ ij.2} =>
      disjFin (fun j : Fin m => .neg (.eq (.inl (blockIdx n m k ij.val.1 j)) (.inl (blockIdx n m k ij.val.2 j)))))))

lemma eval_atLeastFiber (E : SimpleGraph D) (ρ : P → D) (p : GraphFormula P (n+m))
    (x : Fin n → D) (k : ℕ) : (atLeastFiber k p).eval E ρ x ↔
      Nonempty (Fin k ↪ {y : Fin m → D // p.eval E ρ (Fin.append x y)}) := by
  classical
  unfold atLeastFiber
  simp only [eval_exBlock,eval_conj,eval_conjFin,eval_rename,rowIdx_eval,eval_disjFin,eval,read,Sum.elim_inl,blockIdx,Fin.append_right]
  constructor
  · rintro ⟨y,hy,hd⟩
    let f (i : Fin k) : {y : Fin m → D // p.eval E ρ (Fin.append x y)} :=
      ⟨fun j => y (finProdFinEquiv (i,j)),hy i⟩
    refine ⟨⟨f,?_⟩⟩
    intro i j h
    by_contra hn
    obtain ⟨l,hl⟩ := hd ⟨(i,j),hn⟩
    exact hl (congrFun (congrArg Subtype.val h) l)
  · rintro ⟨f⟩
    let y (i : Fin (k*m)) : D := (f (finProdFinEquiv.symm i).1).val (finProdFinEquiv.symm i).2
    have e (i : Fin k) (j : Fin m) : y (finProdFinEquiv (i,j))=(f i).val j := by
      change (f (finProdFinEquiv.symm (finProdFinEquiv (i,j))).1).val _ = _
      rw [Equiv.symm_apply_apply]
    refine ⟨y,?_,?_⟩
    · intro i
      simpa only [e] using (f i).property
    · rintro ⟨⟨i,j⟩,hne⟩
      by_contra! hn
      apply hne
      apply f.injective
      apply Subtype.ext
      funext l
      simpa only [e] using hn l

noncomputable def exactFiber (k : ℕ) (p : GraphFormula P (n+m)) : GraphFormula P n :=
  conj (atLeastFiber k p) (.neg (atLeastFiber (k+1) p))

lemma finite_card_iff_embeddings {A : Type*} (k : ℕ) :
    Nonempty (Fin k ↪ A) ∧ ¬Nonempty (Fin (k+1) ↪ A) ↔ Finite A ∧ Nat.card A=k := by
  classical
  constructor
  · rintro ⟨⟨f⟩,hn⟩
    have hf : Finite A := by
      by_contra hi
      let : Infinite A := not_finite_iff_infinite.mp hi
      exact hn ⟨Fin.valEmbedding.trans (Infinite.natEmbedding A)⟩
    have := hf
    have low : k ≤ Nat.card A := by simpa using Nat.card_le_card_of_injective f f.injective
    have high : Nat.card A ≤ k := by
      by_contra! h
      let := Fintype.ofFinite A
      have high' : k+1 ≤ Fintype.card A := by rw [←Nat.card_eq_fintype_card]; omega
      exact hn ⟨(Fin.castLEEmb high').trans (Fintype.equivFin A).symm.toEmbedding⟩
    exact ⟨hf,by omega⟩
  · rintro ⟨hf,hk⟩
    let := hf
    let := Fintype.ofFinite A
    have e : Fintype.card A=k := Nat.card_eq_fintype_card.symm.trans hk
    refine ⟨⟨(Fintype.equivFinOfCardEq e).symm.toEmbedding⟩,?_⟩
    rintro ⟨g⟩
    have low : k+1 ≤ Nat.card A := by simpa using Nat.card_le_card_of_injective g g.injective
    omega

@[simp] lemma eval_exactFiber (E : SimpleGraph D) (ρ : P → D) (p : GraphFormula P (n+m))
    (x : Fin n → D) (k : ℕ) :
    (exactFiber k p).eval E ρ x ↔
      {y : Fin m → D | p.eval E ρ (Fin.append x y)}.Finite ∧
        Nat.card {y : Fin m → D // p.eval E ρ (Fin.append x y)}=k := by
  rw [exactFiber,eval_conj]
  change ((atLeastFiber k p).eval E ρ x ∧ ¬(atLeastFiber (k+1) p).eval E ρ x) ↔ _
  rw [eval_atLeastFiber,eval_atLeastFiber,finite_card_iff_embeddings]
  constructor
  · rintro ⟨h,e⟩
    have h' : Finite ↥({y : Fin m → D | p.eval E ρ (Fin.append x y)} : Set (Fin m→D)) := h
    exact ⟨Set.finite_coe_iff.mp h',e⟩
  · rintro ⟨h,e⟩
    exact ⟨h.to_subtype,e⟩

def defSet (E : SimpleGraph D) (ρ : P → D) (p : GraphFormula P n) : Set (Fin n → D) :=
  {x | p.eval E ρ x}
def defCorr (E : SimpleGraph D) (ρ : P → D) (p : GraphFormula P (n+m)) :
    Set ((Fin n → D) × (Fin m → D)) := {z | p.eval E ρ (Fin.append z.1 z.2)}

def UniformLeft (E : SimpleGraph D) (ρ : P → D) (X : GraphFormula P n) (C : GraphFormula P (n+m)) (k : ℕ) : Prop :=
  (∀ x y,(x,y)∈defCorr E ρ C → x∈defSet E ρ X) ∧
    ∀ x∈defSet E ρ X,{y : Fin m→D | (x,y)∈defCorr E ρ C}.Finite ∧ Nat.card {y : Fin m→D // (x,y)∈defCorr E ρ C}=k

def emptyTuple : Fin 0 → D := Fin.elim0

def allClose (p : GraphFormula P n) : GraphFormula P 0 :=
  allBlock n (p.rename (Fin.cast (Nat.zero_add n).symm))
def exClose (p : GraphFormula P n) : GraphFormula P 0 :=
  exBlock n (p.rename (Fin.cast (Nat.zero_add n).symm))
lemma append_empty (x : Fin n→D) : Fin.append emptyTuple x ∘ Fin.cast (Nat.zero_add n).symm=x := by
  rw [Fin.append_left_nil emptyTuple x rfl]
  funext i
  simp
@[simp] lemma eval_allClose (E : SimpleGraph D) (ρ : P→D) (p : GraphFormula P n) :
    (allClose p).eval E ρ emptyTuple ↔ ∀ x,p.eval E ρ x := by
  simp [allClose,append_empty]
@[simp] lemma eval_exClose (E : SimpleGraph D) (ρ : P→D) (p : GraphFormula P n) :
    (exClose p).eval E ρ emptyTuple ↔ ∃ x,p.eval E ρ x := by
  simp [exClose,append_empty]

noncomputable def uniformSentence (X : GraphFormula P n) (C : GraphFormula P (n+m)) (k : ℕ) : GraphFormula P 0 :=
  conj (allClose (impl C (X.rename (Fin.castAdd m)))) (allClose (impl X (exactFiber k C)))

lemma eval_uniformSentence (E : SimpleGraph D) (ρ : P → D) (X : GraphFormula P n) (C : GraphFormula P (n+m)) (k : ℕ) :
    (uniformSentence X C k).eval E ρ emptyTuple ↔ UniformLeft E ρ X C k := by
  simp only [uniformSentence,eval_conj,eval_allClose,eval_impl,eval_rename,eval_exactFiber]
  apply and_congr_left'
  constructor
  · intro h x y hz
    have e : Fin.append x y ∘ Fin.castAdd m=x := by funext i; simp
    change X.eval E ρ x
    simpa only [e] using h (Fin.append x y) hz
  · intro h z hz
    let x := z ∘ Fin.castAdd m
    let y := z ∘ Fin.natAdd n
    have e : Fin.append x y=z := by
      funext i
      refine Fin.addCases ?_ ?_ i <;> intro j <;> simp [x,y]
    exact h x y (by simpa [defCorr,e] using hz)

lemma eval_nonemptySentence (E : SimpleGraph D) (ρ : P → D) (X : GraphFormula P n) :
    (exClose X).eval E ρ emptyTuple ↔ (defSet E ρ X).Nonempty := by simp [defSet,Set.Nonempty]

def swapFormula (C : GraphFormula P (n+m)) : GraphFormula P (m+n) := C.rename (swapIdx n m)
lemma defCorr_swap (E : SimpleGraph D) (ρ : P → D) (C : GraphFormula P (n+m))
    (x : Fin n→D) (y : Fin m→D) :
    (y,x)∈defCorr E ρ C.swapFormula ↔ (x,y)∈defCorr E ρ C := by
  have e : Fin.append y x ∘ swapIdx n m=Fin.append x y := by
    funext i; refine Fin.addCases ?_ ?_ i <;> intro j <;> simp [swapIdx]
  simp [defCorr,swapFormula,e]

/-- An exact semantic formulation of correspondence-unimodularity:
all finite arities, arbitrary finite common parameter tuple, nonempty
definable sets, and all correspondences with positive constant finite
fibers on both sides. A common parameter tuple loses no generality
since four formulas have only finitely many parameters altogether. -/
def CorrespondenceUnimodular (E : SimpleGraph D) : Prop :=
  ∀ {p n m : ℕ} (ρ : Fin p → D) (X : GraphFormula (Fin p) n) (Y : GraphFormula (Fin p) m)
    (C C' : GraphFormula (Fin p) (n+m)) (k l k' l' : ℕ),
    (defSet E ρ X).Nonempty →
    UniformLeft E ρ X C k → UniformLeft E ρ Y C.swapFormula l →
    UniformLeft E ρ X C' k' → UniformLeft E ρ Y C'.swapFormula l' →
    0<k → 0<l → 0<k' → 0<l' → k*l'=k'*l

variable {G : Type*} [Group G] [Infinite G]
lemma uniform_to_monster {J : Type*} [Nonempty J] (a t : G) {f : J→ℕ} (hf : Function.Injective f)
    (ρ : P→Vertex G J) (X : GraphFormula P n) (C : GraphFormula P (n+m)) (k : ℕ) :
    UniformLeft (graph a t) ρ X C k ↔ UniformLeft (graph a t) (vertexMap f ∘ ρ) X C k := by
  rw [←eval_uniformSentence,←eval_uniformSentence,←elementary_copy hf (x:=emptyTuple)]
  have e : vertexMap f ∘ (emptyTuple : Fin 0→Vertex G J)=emptyTuple := by funext i; exact Fin.elim0 i
  rw [e]

lemma monster_left (a t : G) (ρ : P→Vertex G ℕ) (X : GraphFormula P n) (C : GraphFormula P (n+m)) (k : ℕ) :
    UniformLeft (graph a t) ρ X C k →
      LeftUniform (defSet (graph a t) ρ X) (defCorr (graph a t) ρ C) k := id

lemma monster_right (a t : G) (ρ : P→Vertex G ℕ) (Y : GraphFormula P m) (C : GraphFormula P (n+m)) (k : ℕ) :
    UniformLeft (graph a t) ρ Y C.swapFormula k →
      LeftUniform (defSet (graph a t) ρ Y) (swapCorr (defCorr (graph a t) ρ C)) k := by
  intro h
  have e : swapCorr (defCorr (graph a t) ρ C) = defCorr (graph a t) ρ C.swapFormula := by
    ext z
    rcases z with ⟨y,x⟩
    exact (defCorr_swap _ _ _ x y).symm
  rw [e]
  exact h

lemma monster_invariant (a t : G) (ρ : P→Vertex G ℕ) (C : GraphFormula P (n+m)) :
    KeyInvariant (fun i => (ρ i).1) (defCorr (graph a t) ρ C) := by
  intro x y x' y' h
  exact (actual_graph_definable a t ρ C).key_agree h

theorem graph_correspondence_unimodular (a t : G) : CorrespondenceUnimodular (graph (J:=Unit) a t) := by
  intro p n m ρ X Y C D k l k' l' hx hcl hcr hdl hdr hk hl hk' hl'
  let f : Unit→ℕ := fun _ => 0
  have hf : Function.Injective f := fun _ _ _ => Subsingleton.elim _ _
  let σ := vertexMap f ∘ ρ
  have hX : (defSet (graph a t) σ X).Nonempty := by
    obtain ⟨x,hx⟩ := hx
    exact ⟨vertexMap f ∘ x,(elementary_copy hf a t ρ X x).mpr hx⟩
  exact exact_correspondence_ratio (fun i => (σ i).1) hX
    (finite_tagged_top_keys _ (actual_graph_definable a t σ X))
    (finite_tagged_top_keys _ (actual_graph_definable a t σ Y))
    (monster_invariant a t σ C) (monster_invariant a t σ D)
    (monster_left a t σ X C k ((uniform_to_monster a t hf ρ X C k).mp hcl))
    (monster_right a t σ Y C l ((uniform_to_monster a t hf ρ Y C.swapFormula l).mp hcr))
    (monster_left a t σ X D k' ((uniform_to_monster a t hf ρ X D k').mp hdl))
    (monster_right a t σ Y D l' ((uniform_to_monster a t hf ρ Y D.swapFormula l').mp hdr))
    hk hl hk' hl'

#print axioms eval_exactFiber
#print axioms graph_correspondence_unimodular
end GraphFormula
end GarciaRegular
