import Mathlib.ModelTheory.Fraisse
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Basic.Denumerable
import Mathlib.Data.Fintype.Sum

namespace UnaryRandomCounterexample
open FirstOrder FirstOrder.Language CategoryTheory
noncomputable section
open scoped Classical

/-- One unary relation and no other nonlogical symbols. -/
def L : Language := ⟨fun _ => Empty, fun n => PLift (n = 1)⟩
instance : L.IsRelational := fun _ => inferInstanceAs (IsEmpty Empty)
instance : Countable (Σ n, L.Functions n) :=
  ⟨fun s => (Empty.elim s.2 : ℕ),fun x _ _ => Empty.elim x.2⟩
def U : L.Relations 1 := ⟨rfl⟩

@[instance_reducible] def unaryStructure {M : Type} (p : M → Bool) : L.Structure M where
  funMap := fun {_} f => Empty.elim f
  RelMap := fun _ v => ∀ i, p (v i) = true

def color {M : Type} [L.Structure M] (x : M) : Bool :=
  decide (Structure.RelMap U (fun _ => x))

theorem color_of {M : Type} (p : M → Bool) (x : M) :
    @color M (unaryStructure p) x = p x := by
  apply Bool.eq_iff_iff.mpr
  simp only [color, decide_eq_true_eq]
  change (∀ _ : Fin 1, p x = true) ↔ p x = true
  exact ⟨fun h => h 0,fun h _ => h⟩

theorem rel_iff_color {M : Type} [L.Structure M] {n : ℕ}
    (r : L.Relations n) (x : Fin n → M) :
    Structure.RelMap r x ↔ ∀ i, color (x i) = true := by
  obtain ⟨h⟩ := r
  subst n
  have hfun : x = fun _ => x 0 := funext fun i => congrArg x (Subsingleton.elim i 0)
  rw [show (⟨rfl⟩ : L.Relations 1) = U by rfl]
  have hrel : Structure.RelMap U x ↔ color (x 0) = true := by
    rw [hfun]
    simp only [color, decide_eq_true_eq]
  rw [hrel]
  exact ⟨fun hx i => by simpa only [Subsingleton.elim i (0 : Fin 1)] using hx, fun hx => hx 0⟩

theorem embedding_color {M N : Type} [L.Structure M] [L.Structure N]
    (e : M ↪[L] N) (x : M) : color (e x) = color x := by
  unfold color
  rw [decide_eq_decide]
  exact e.map_rel U (fun _ => x)

def coloredEmbedding {M N : Type} [L.Structure M] [L.Structure N]
    (f : M ↪ N) (h : ∀ x, color (f x) = color x) : M ↪[L] N where
  toEmbedding := f
  map_fun' := fun {_} g => Empty.elim g
  map_rel' := by
    intro n r v
    simp [rel_iff_color,Function.comp_def,h]

def coloredEquiv {M N : Type} [L.Structure M] [L.Structure N]
    (f : M ≃ N) (h : ∀ x, color (f x) = color x) : M ≃[L] N where
  toEquiv := f
  map_fun' := fun {_} g => Empty.elim g
  map_rel' := by
    intro n r v
    simp [rel_iff_color,Function.comp_def,h]

/-- Every unary structure is ultrahomogeneous: extend the partial
bijections on its two finite color restrictions separately. -/
theorem all_unary_ultrahomogeneous (M : Type) [L.Structure M] :
    L.IsUltrahomogeneous M := by
  intro S hS f
  let _ : Finite S := hS.finite
  let fiber (c : Bool) := {x : M // color x = c}
  let dom (c : Bool) := {x : S // color (x : M) = c}
  have he (c : Bool) : ∃ e : Equiv.Perm (fiber c), ∀ x : dom c,
      e ⟨x.val.val,x.property⟩ =
        ⟨f x.val,(embedding_color f x.val).trans ((embedding_color S.subtype x.val).symm.trans x.property)⟩ := by
    let i : dom c → fiber c := fun x => ⟨x.val.val,x.property⟩
    let j : dom c → fiber c := fun x =>
      ⟨f x.val,(embedding_color f x.val).trans ((embedding_color S.subtype x.val).symm.trans x.property)⟩
    exact Equiv.Perm.exists_extending_pair i j
      (fun x y h => Subtype.ext (Subtype.ext (congrArg (fun z : fiber c => z.val) h)))
      (fun x y h => Subtype.ext (f.injective (congrArg (fun z : fiber c => z.val) h)))
  choose e he using he
  let g : M ≃ M := (Equiv.sigmaFiberEquiv (color (M := M))).symm.trans
     ((Equiv.sigmaCongrRight e).trans (Equiv.sigmaFiberEquiv color))
  let G := coloredEquiv g (fun x => (e (color x) ⟨x,rfl⟩).property)
  refine ⟨G,?_⟩
  ext x
  exact (congrArg Subtype.val (he (color x.val) ⟨x,rfl⟩)).symm

/-- The class of all finite unary structures. -/
def K : Set (Bundled.{0} L.Structure) := {M | Finite M}

instance std : L.Structure (ℕ × Bool) := unaryStructure Prod.snd

theorem color_std (x : ℕ × Bool) : color x = x.2 := color_of _ x

theorem finite_embeds_std (M : Type) [L.Structure M] [Finite M] :
    Nonempty (M ↪[L] (ℕ × Bool)) := by
  obtain ⟨e⟩ := nonempty_embedding_nat M
  let j : M ↪ (ℕ × Bool) :=
    ⟨fun x => (e x,color x),fun x y h => e.injective (congrArg Prod.fst h)⟩
  exact ⟨coloredEmbedding j (fun x => color_std _)⟩

theorem standard_age : L.age (ℕ × Bool) = K := by
  ext M
  constructor
  · intro h; exact h.1.finite
  · intro h
    let _ : Finite M := h
    exact ⟨Structure.FG.of_finite,finite_embeds_std M⟩

theorem standard_limit : IsFraisseLimit K (ℕ × Bool) :=
  ⟨all_unary_ultrahomogeneous _, standard_age⟩

theorem K_Fraisse : IsFraisse K := standard_limit.isFraisse

/-- Labelled finite unary classes have every disjoint n-amalgamation:
unary values agreeing on common domains glue on their finite union. -/
theorem every_nDAP {Ω : Type} (n : ℕ) (D : Fin n → Finset Ω)
    (p : ∀ i : Fin n, ↥(D i) → Bool)
    (h : ∀ i j (x : Ω) (hi : x ∈ D i) (hj : x ∈ D j), p i ⟨x,hi⟩ = p j ⟨x,hj⟩) :
    ∃ (q : ↥(Finset.univ.biUnion D) → Bool),
      ∀ (i : Fin n) (x : ↥(D i)),
        q ⟨x.val,Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,x.property⟩⟩ = p i x := by
  have he (x : ↥(Finset.univ.biUnion D)) : ∃ i, x.val ∈ D i := by
    obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp x.property; exact ⟨i,hi⟩
  refine ⟨fun x => p (he x).choose ⟨x.val,(he x).choose_spec⟩,?_⟩
  intro i x
  exact h _ i x.val _ x.property

/-- A one-point structure labelled false cannot be identified with one
labelled true. This is nontriviality in the source's sense. -/
theorem incompatible_one_points :
    ¬Nonempty (@L.Equiv Unit Unit (unaryStructure (fun _ => false)) (unaryStructure (fun _ => true))) := by
  rintro ⟨e⟩
  have h := @Equiv.map_rel L Unit Unit (unaryStructure (fun _ => false))
    (unaryStructure (fun _ => true)) e 1 U (fun _ => ())
  change (∀ _ : Fin 1, true = true) ↔ (∀ _ : Fin 1, false = true) at h
  simp at h

/-- In contrast to rigidity, every infinite unary structure admits
an automorphism swapping two distinct same-color points. -/
theorem no_infinite_unary_rigid (M : Type) [Infinite M] [L.Structure M] :
    ∃ f : M ≃[L] M, ∃ x : M, f x ≠ x := by
  have h : ¬Function.Injective (color (M := M)) := fun hi => @Infinite.not_finite M inferInstance (Finite.of_injective color hi)
  obtain ⟨x,y,hxy,hn⟩ := Function.not_injective_iff.mp h
  let e := Equiv.swap x y
  have he (z : M) : color (e z) = color z := by
    by_cases hx : z = x
    · subst z; simp [e,hxy]
    · by_cases hy : z = y
      · subst z; simp [e,hxy]
      · simp [e,Equiv.swap_apply_of_ne_of_ne hx hy]
  refine ⟨coloredEquiv e he,x,?_⟩
  change Equiv.swap x y x ≠ x
  simpa using hn.symm

#print axioms standard_limit
#print axioms K_Fraisse
#print axioms every_nDAP
#print axioms no_infinite_unary_rigid
end
end UnaryRandomCounterexample
