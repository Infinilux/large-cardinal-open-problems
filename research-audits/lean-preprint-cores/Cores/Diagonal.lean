import Std

/-!
# Two levels of diagonalization for global GCH

Stronger conditions are smaller. The outer enumeration has length at
most θ⁺ in the extension. Only proper initial segments need bounds.
The inner lemma is applied inside W for a fixed group of at most ρ
requirements, including a bound on its entire chain.
-/

namespace Diagonal
open Std
universe u v w x
variable {I : Type u} [LT I] {P : Type v} [LE P] [IsPreorder P]

def Dense (D : P → Prop) := ∀ p, ∃ q, q ≤ p ∧ D q
def Meets (D : P → Prop) (q : P) := ∃ p, D p ∧ q ≤ p

theorem Meets.lower {D : P → Prop} {p q} (h : Meets D p) (e : q ≤ p) : Meets D q := by
  obtain ⟨r,hr,le⟩ := h
  exact ⟨r,hr,le_trans e le⟩

/-- The empty prefix is handled by the master. -/
def Closed (I : Type u) [LT I] (P : Type v) [LE P] :=
  ∀ (i : I) (p : P) (s : ∀ j, j < i → P),
    (∀ j hj, s j hj ≤ p) →
    (∀ j k hj hk, j < k → s k hk ≤ s j hj) →
    ∃ q : P, q ≤ p ∧ ∀ j hj, q ≤ s j hj

structure Run (D : I → P → Prop) (p : P) (s : I → P) : Prop where
  below : ∀ i, s i ≤ p
  desc : ∀ i j, i < j → s j ≤ s i
  meets : ∀ i, D i (s i)

theorem diagonal (wf : WellFounded (α := I) (· < ·))
    (closed : Closed I P) (D : I → P → Prop) (dense : ∀ i, Dense (D i)) (p : P) :
    ∃ s, Run D p s := by
  let ok := fun (i : I) (s : ∀ j, j < i → P) =>
    (∀ j hj, s j hj ≤ p) ∧ (∀ j k hj hk, j < k → s k hk ≤ s j hj)
  have choose (i : I) (s : ∀ j, j < i → P) :
      ∃ q, ok i s → q ≤ p ∧ (∀ j hj, q ≤ s j hj) ∧ D i q := by
    by_cases h : ok i s
    · obtain ⟨x,hx,hs⟩ := closed i p s h.1 h.2
      obtain ⟨q,hq,hD⟩ := dense i x
      exact ⟨q, fun _ => ⟨le_trans hq hx,fun j hj => le_trans hq (hs j hj),hD⟩⟩
    · exact ⟨p,fun hh => False.elim (h hh)⟩
  let op := fun i prev => (choose i prev).choose
  let s := wf.fix op
  have good (i) : s i ≤ p ∧ (∀ j, j < i → s i ≤ s j) ∧ D i (s i) := by
    induction i using wf.induction with
    | h i ih =>
      have hprev : ok i (fun j _ => s j) :=
        ⟨fun j hj => (ih j hj).1,fun j k _ hk lt => (ih k hk).2.1 j lt⟩
      have eq : s i = op i (fun j _ => s j) := WellFounded.fix_eq _ _ _
      rw [eq]
      exact (choose i _).choose_spec hprev
  exact ⟨s,fun i => (good i).1,fun i j h => (good j).2.1 i h,fun i => (good i).2.2⟩

/-- Apply inside W. An arbitrary dense set need not be downward closed. -/
theorem internal_group (wf : WellFounded (α := I) (· < ·))
    (initial : Closed I P)
    (finalBound : ∀ (p : P) (s : I → P), (∀ i, s i ≤ p) →
      (∀ i j, i < j → s j ≤ s i) → ∃ q, q ≤ p ∧ ∀ i, q ≤ s i)
    (D : I → P → Prop) (dense : ∀ i, Dense (D i)) :
    Dense (fun q => ∀ i, Meets (D i) q) := by
  intro p
  obtain ⟨s,h⟩ := diagonal wf initial D dense p
  obtain ⟨q,hq,lower⟩ := finalBound p s h.below h.desc
  exact ⟨q,hq,fun i => ⟨s i,h.meets i,lower i⟩⟩

structure Filter (H : P → Prop) : Prop where
  up : ∀ p q, H p → p ≤ q → H q
  dir : ∀ p q, H p → H q → ∃ r, H r ∧ r ≤ p ∧ r ≤ q

def Generic {Z : Type w} (D : Z → P → Prop) (H : P → Prop) :=
  Filter H ∧ ∀ z, ∃ p, H p ∧ D z p

/-- One group per ground function. The auxiliary rank generators are
covered internally. No external θ⁺-enumeration of Z is required. -/
theorem grouped {Z : Type w} {F : Type x} {A : Type u}
    (wf : WellFounded (α := I) (· < ·))
    (linear : ∀ i j : I, i = j ∨ i < j ∨ j < i)
    (first : I) (initial : Closed I P)
    (D : Z → P → Prop) (code : F → A → Z) (enum : I → F)
    (covers : ∀ z, ∃ f a, code f a = z)
    (collapse : ∀ f, ∃ i, enum i = f)
    (internal : ∀ f, Dense (fun p => ∀ a, Meets (D (code f a)) p))
    (master : P) :
    ∃ H, H master ∧ Generic D H := by
  obtain ⟨s,h⟩ := diagonal wf initial _ (fun i => internal (enum i)) master
  let H : P → Prop := fun p => ∃ i, s i ≤ p
  refine ⟨H,⟨first,h.below _⟩,⟨?_,?_⟩,?_⟩
  · rintro p q ⟨i,hi⟩ hle
    exact ⟨i,le_trans hi hle⟩
  · rintro p q ⟨i,hi⟩ ⟨j,hj⟩
    rcases linear i j with rfl|lt|gt
    · exact ⟨_,⟨i,le_refl _⟩,hi,hj⟩
    · exact ⟨_,⟨j,le_refl _⟩,le_trans (h.desc _ _ lt) hi,hj⟩
    · exact ⟨_,⟨i,le_refl _⟩,hi,le_trans (h.desc _ _ gt) hj⟩
  · intro z
    obtain ⟨f,a,rfl⟩ := covers z
    obtain ⟨i,rfl⟩ := collapse f
    obtain ⟨p,hp,le⟩ := h.meets i a
    exact ⟨p,⟨i,le⟩,hp⟩

end Diagonal
