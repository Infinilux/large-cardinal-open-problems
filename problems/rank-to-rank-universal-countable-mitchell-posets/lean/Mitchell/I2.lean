import Mitchell.Continuity

/-! # The single-embedding hypothesis, with no chosen critical ladder -/
namespace Mitchell
open V
universe u

/-- The rank-to-rank hypothesis on an actual elementary embedding of V.
The order on ordinals is membership. Height is the least fixed ordinal
strictly above the critical point. Coverage means V_λ ⊆ M. -/
structure I2 (j : V.{u} → V.{u}) (M : V.{u} → Prop) (κ lam : V.{u}) : Prop where
  trans : ClassTrans M
  elem : IsElementary j M
  ordinal : Ordinal lam
  below : κ ∈ᵥ lam
  fixes : ∀ x, x ∈ᵥ κ → j x = x
  moves : j κ ≠ κ
  fixed : j lam = lam
  least : ∀ x, κ ∈ᵥ x → x ∈ᵥ lam → j x ≠ x
  covers : Stage.Covers M lam

/-- Explicit external iteration. -/
def iter {Y : Type _} (f : Y → Y) (x : Y) : Nat → Y
  | 0 => x
  | n+1 => f (iter f x n)

namespace I2
variable {j : V.{u} → V.{u}} {M} {κ lam} (H : I2 j M κ lam)
include H

theorem crit_ord : Ordinal κ := H.ordinal.member H.below

theorem up : κ ∈ᵥ j κ := by
  have h : V.Sub κ (j κ) := fun x hx => by
    rw [← H.fixes _ hx]
    exact (H.elem.mem H.trans x κ).mpr hx
  exact ((H.elem.ord H.trans H.crit_ord).initial H.crit_ord.trans h).resolve_right
    (fun e => H.moves e.symm)

theorem crit_limit : Limit κ := by
  refine ⟨H.crit_ord, ?_, ?_⟩
  · apply Classical.byContradiction
    intro hn
    have e : V.Empty κ := fun x hx => False.elim (hn ⟨x,hx⟩)
    exact H.moves (by rw [empty_eq e]; exact H.elem.zero H.trans)
  · intro x hx
    apply Classical.byContradiction
    intro hn
    have he : V.succ x = κ := by
      apply V.ext
      intro y
      rw [mem_succ]
      constructor
      · exact fun h => h.elim (H.crit_ord.trans _ hx _) (fun e => e.symm ▸ hx)
      · intro hy
        rcases H.crit_ord.linear y x hy hx with h|h|h
        · exact .inl h
        · exact .inr h
        · exact False.elim (hn ⟨y, hy, h⟩)
    exact H.moves (by rw [← he, H.elem.succ H.trans, H.fixes x hx])

theorem orbit_limit (n) : Limit (iter j κ n) := by
  induction n with
  | zero => exact H.crit_limit
  | succ _ ih => exact H.elem.limit H.trans ih

theorem orbit_lt (n) : iter j κ n ∈ᵥ lam := by
  induction n with
  | zero => exact H.below
  | succ n ih =>
    have e := (H.elem.mem H.trans _ _).mpr ih
    rw [H.fixed] at e
    exact e

theorem orbit_step (n) : iter j κ n ∈ᵥ iter j κ (n+1) := by
  induction n with
  | zero => exact H.up
  | succ n ih => exact (H.elem.mem H.trans _ _).mpr ih

theorem height_eq : V.sup (iter j κ) = lam := by
  have hsub : V.Sub (V.sup (iter j κ)) lam := by
    intro x hx
    obtain ⟨n, hn⟩ := mem_sup.mp hx
    exact H.ordinal.trans _ (H.orbit_lt n) x hn
  have ht : V.Trans (V.sup (iter j κ)) := by
    intro x hx y hy
    obtain ⟨n, hn⟩ := mem_sup.mp hx
    exact mem_sup.mpr ⟨n, (H.orbit_limit n).trans _ hn y hy⟩
  apply (H.ordinal.initial ht hsub).resolve_left
  intro h
  exact H.least _ (mem_sup.mpr ⟨1, H.up⟩) h
    (H.elem.fixes_sup H.trans _ H.orbit_step (fun n => (H.orbit_limit n).trans) (fun _ => rfl))

def ladder : Ladder.{u} where
  height := lam
  κ := iter j κ
  limit := H.orbit_limit
  next := H.orbit_step
  union x := by
    have e := mem_sup (F := iter j κ) (z := x)
    rwa [H.height_eq] at e

theorem rank_eq {a} (ha : a ∈ᵥ lam) : j (stage a) = stage (j a) := by
  have he := (H.elem.mem H.trans _ _).mpr ha
  rw [H.fixed] at he
  exact H.elem.stage_eq H.trans (H.ordinal.member ha)
    (fun _ h => H.covers _ (stage_mono (H.ordinal.trans _ he) _ h))

theorem low_fixed : ∀ z, z ∈ᵥ stage κ → j z = z := by
  have all (a : V) (ha : a ∈ᵥ κ ∨ a = κ) : ∀ z, z ∈ᵥ stage a → j z = z := by
    induction a using V.wf.induction with
    | h a ih =>
      intro z hz
      obtain ⟨b,hb,hs⟩ := mem_stage.mp hz
      have hbk : b ∈ᵥ κ := ha.elim (fun h => H.crit_ord.trans _ h b hb) (fun e => e ▸ hb)
      have e := H.rank_eq (H.ordinal.trans _ H.below _ hbk)
      rw [H.fixes _ hbk] at e
      have hsub := (bd_sub.move H.elem H.trans _ _).mpr hs
      rw [e] at hsub
      apply V.ext
      intro x
      constructor
      · intro hx
        have hfix := ih b hb (.inl hbk) _ (hsub x hx)
        exact (H.elem.mem H.trans _ _).mp (by rwa [hfix])
      · intro hx
        have hfix := ih b hb (.inl hbk) _ (hs x hx)
        exact hfix ▸ (H.elem.mem H.trans _ _).mpr hx
  exact all κ (.inr rfl)

def embedding : Embedding H.ladder where
  j := j
  target := M
  trans := H.trans
  elem := H.elem
  height := by
    change j (stage lam) = stage lam
    have he := H.elem.stage_eq H.trans H.ordinal (by rw [H.fixed]; exact H.covers)
    rwa [H.fixed] at he
  base_fixed := H.low_fixed
  shift i := H.rank_eq (H.orbit_lt i)

theorem start : Start H.embedding.restrict := H.embedding.start

end I2
end Mitchell
