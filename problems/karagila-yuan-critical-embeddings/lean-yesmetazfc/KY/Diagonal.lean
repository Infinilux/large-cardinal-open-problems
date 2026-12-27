import YesMetaZFC.Model.Forcing.External.Generic
/-! Diagonalization in the ground metatheory. The index order can have
uncountable length. Closure is needed only for strict initial segments.
This does not assert that a particular ultrapower computes the bounds. -/
namespace KY.TailForcing
open YesMetaZFC.Model.Forcing
universe u v w x
variable {P : Type u} {I : Type v} (R : PO_pre P) (lt : I → I → Prop)

def Chain (i : I) (s : ∀ j, lt j i → P) : Prop :=
  ∀ j k (hj : lt j i) (hk : lt k i), lt j k → R.le (s k hk) (s j hj)

def Closed : Prop :=
  ∀ i s, Chain R lt i s → ∃ p, ∀ j hj, R.le p (s j hj)

theorem diagonal (wf : WellFounded lt)
    (total : ∀ i j, i = j ∨ lt i j ∨ lt j i) (start : I) (closed : Closed R lt)
    (D : I → P → Prop) (dense : ∀ i, R.Dense_l (D i)) :
    ∃ G : PO_filter R, ∀ i, G.Meets_l (D i) := by
  classical
  have step i (s : ∀ j, lt j i → P) :
      ∃ p, Chain R lt i s → D i p ∧ ∀ j hj, R.le p (s j hj) := by
    by_cases h : Chain R lt i s
    · obtain ⟨b,hb⟩ := closed i s h
      obtain ⟨p,pb,hp⟩ := dense i b
      exact ⟨p,fun _ => ⟨hp,fun j hj => R.le_trans pb (hb j hj)⟩⟩
    · have existsP : Nonempty P := by
        apply Classical.byContradiction
        intro no
        exact h (fun j _ hj _ _ => (no ⟨s j hj⟩).elim)
      exact ⟨Classical.choice existsP,fun a => (h a).elim⟩
  let f (i : I) (s : ∀ j, lt j i → P) := Classical.choose (step i s)
  let seq : I → P := wf.fix f
  have spec i : D i (seq i) ∧ ∀ j, lt j i → R.le (seq i) (seq j) := by
    induction i using wf.induction with
    | h i ih =>
      let prev : ∀ j, lt j i → P := fun j _ => seq j
      have chain : Chain R lt i prev := fun j k _ hk jk => (ih k hk).2 j jk
      have eq : seq i = f i prev := WellFounded.fix_eq wf f i
      rw [eq]
      exact Classical.choose_spec (step i prev) chain
  let G : PO_filter R := {
    mem := fun p => ∃ i, R.le (seq i) p
    inhabited := ⟨seq start,start,R.le_refl _⟩
    upward := fun ⟨i,h⟩ g => ⟨i,R.le_trans h g⟩
    directed := by
      rintro p q ⟨i,hp⟩ ⟨j,hq⟩
      rcases total i j with rfl | ij | ji
      · exact ⟨seq i,⟨i,R.le_refl _⟩,hp,hq⟩
      · exact ⟨seq j,⟨j,R.le_refl _⟩,R.le_trans ((spec j).2 i ij) hp,hq⟩
      · exact ⟨seq i,⟨i,R.le_refl _⟩,hp,R.le_trans ((spec i).2 j ji) hq⟩ }
  exact ⟨G,fun i => ⟨seq i,⟨i,R.le_refl _⟩,(spec i).1⟩⟩

/-- Count tail dense sets via pullback to j(P). The data are an enumeration
of possible ground codes and a decoder on the full product. No definability
of a projection from an arbitrary external subset is required. -/
theorem meetPullbacks {Q : Type w} {Code : Type x}
    (wf : WellFounded lt) (total : ∀ i j, i = j ∨ lt i j ∨ lt j i)
    (start : I) (closed : Closed R lt) (π : Q → P) (onto : Function.Surjective π)
    (enum : I → Code) (all : Function.Surjective enum) (decode : Code → Q → Prop)
    (family : (P → Prop) → Prop)
    (codes : ∀ D, family D → R.Dense_l D → ∃ c, ∀ q, decode c q ↔ D (π q)) :
    ∃ G : PO_filter R, G.Generic_l family := by
  classical
  let test i p := ∃ q, π q = p ∧ decode (enum i) q
  let D i p := R.Dense_l (test i) → test i p
  have dense i : R.Dense_l (D i) := by
    intro p
    by_cases h : R.Dense_l (test i)
    · obtain ⟨q,hq,t⟩ := h p
      exact ⟨q,hq,fun _ => t⟩
    · exact ⟨p,R.le_refl _,fun a => (h a).elim⟩
  obtain ⟨G,meet⟩ := diagonal R lt wf total start closed D dense
  refine ⟨G,fun d mem hd => ?_⟩
  obtain ⟨c,hc⟩ := codes d mem hd
  obtain ⟨i,rfl⟩ := all c
  have same : test i = d := by
    funext p
    apply propext
    constructor
    · rintro ⟨q,rfl,hq⟩
      exact (hc q).mp hq
    · intro dp
      obtain ⟨q,rfl⟩ := onto p
      exact ⟨q,rfl,(hc q).mpr dp⟩
  obtain ⟨p,gp,hit⟩ := meet i
  have h := hit (same.symm ▸ hd)
  exact ⟨p,gp,same ▸ h⟩
end KY.TailForcing
