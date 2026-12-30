import Mitchell.Collapse

/-! # Łoś's theorem for the full ultrapower

The quantifier step moves a finite environment and a new witness
to a common seed. The reverse direction chooses a function in V
pointwise, using the ambient classical choice principle.
-/
namespace Mitchell
open V
universe u

/-- First-order set formulas. Index zero is bound by the last quantifier. -/
inductive Formula : Nat → Type where
  | eq {n} (i j : Fin n) : Formula n
  | mem {n} (i j : Fin n) : Formula n
  | neg {n} (p : Formula n) : Formula n
  | conj {n} (p q : Formula n) : Formula n
  | ex {n} (p : Formula (n+1)) : Formula n

def push {A : Type u} {n} (x : A) (v : Fin n → A) : Fin (n+1) → A :=
  Fin.cases x v

theorem push_map {A : Type u} {B : Type _} {n} (g : A → B) (x : A) (v : Fin n → A) :
    (fun i => g (push x v i)) = push (g x) (fun i => g (v i)) := by
  funext i
  cases i using Fin.cases <;> rfl

def Sat (M : V.{u} → Prop) : {n : Nat} → Formula n → (Fin n → V.{u}) → Prop
  | _, .eq i j, v => v i = v j
  | _, .mem i j, v => v i ∈ᵥ v j
  | _, .neg p, v => ¬ Sat M p v
  | _, .conj p q, v => Sat M p v ∧ Sat M q v
  | _, .ex p, v => ∃ x, M x ∧ Sat M p (push x v)

abbrev AllV (_ : V.{u}) : Prop := True

def IsElementary (j : V.{u} → V.{u}) (M : V.{u} → Prop) : Prop :=
  (∀ x, M (j x)) ∧ ∀ {n} (p : Formula n) (v : Fin n → V.{u}),
    Sat M p (j ∘ v) ↔ Sat AllV p v

variable {X : Type u} [Rank X] {f : X → X} (hf : Good f)

private theorem push_env {A : Type u} {n} (s : A) (F : A → V.{u}) (w : Fin n → A → V.{u}) :
    (fun i => push F w i s) = push (F s) (fun i => w i s) :=
  push_map (fun G => G s) F w

theorem los {n} (p : Formula n) (s : X) (w : Fin n → X → V.{u}) :
    Sat (Ult hf) p (fun i => Rep.collapse hf ⟨s, w i⟩) ↔
      Star f (fun x => Sat AllV p (fun i => w i x)) s := by
  induction p generalizing s with
  | eq i j => exact (Rep.collapse_eq hf).trans (Rep.same_seed hf.toMap _ _ _ _)
  | mem i j => exact (Rep.collapse_el hf).trans (Rep.same_seed hf.toMap _ _ _ _)
  | neg p ih =>
    simp only [Sat, ih, hf.toMap.neg]
  | conj p q ih ik =>
    simp only [Sat, ih, ik]
    exact ⟨fun h => h.1.both hf.toMap h.2, fun h =>
      ⟨h.mono hf.toMap (fun _ h' => h'.1), h.mono hf.toMap (fun _ h' => h'.2)⟩⟩
  | @ex n p ih =>
    simp only [Sat]
    constructor
    · rintro ⟨_, ⟨a, rfl⟩, h⟩
      let t := ⟪a.seed, s⟫
      let F := fun z : X => a.val (π₁ z)
      let W := fun (i : Fin n) (z : X) => w i (π₂ z)
      have ha : Rep.collapse hf a = Rep.collapse hf ⟨t, F⟩ :=
        Rep.collapse_sound hf (Rep.rebase hf.toMap (.left .var) t (by simp [t]))
      have hw (i : Fin n) : Rep.collapse hf ⟨s, w i⟩ = Rep.collapse hf ⟨t, W i⟩ :=
        Rep.collapse_sound hf (Rep.rebase hf.toMap (.right .var) t (by simp [t]))
      rw [ha, funext hw, ← push_map (fun G => Rep.collapse hf ⟨t, G⟩) F W] at h
      have hstar := (ih t (push F W)).mp h
      have e : π₂ t = s := by simp [t]
      rw [← e, hf.toMap.subst (t := π₂) (.right .var) t]
      refine hstar.mono hf.toMap (fun z hz => ⟨F z, trivial, ?_⟩)
      rw [push_env] at hz
      exact hz
    · intro h
      let P := fun x y => Sat AllV p (push y (fun i => w i x))
      let F := fun x => Classical.epsilon (P x)
      refine ⟨_, ⟨⟨s, F⟩, rfl⟩, ?_⟩
      rw [← push_map (fun G => Rep.collapse hf ⟨s, G⟩) F w]
      apply (ih s (push F w)).mpr
      apply h.mono hf.toMap
      rintro x ⟨y, _, hy⟩
      rw [push_env]
      exact Classical.epsilon_spec (p := P x) ⟨y, hy⟩

theorem elementary_J : IsElementary (J hf) (Ult hf) := by
  refine ⟨fun x => ⟨_, rfl⟩, ?_⟩
  intro n p v
  exact (los hf p L[0] (fun i _ => v i)).trans (hf.toMap.const _ _)

end Mitchell
