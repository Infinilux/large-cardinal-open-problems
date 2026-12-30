import Mitchell.Full
import Mitchell.I2

/-! # The critical point and the *least* fixed ordinal -/
namespace Mitchell
open V
universe u

/-- The iterates of the anchor level run through the full tail of
the product-image ladder. Each ordinary level is covered. -/
theorem Start.anchorOrbit {X : Type u} [Rank X] {j : X → X} (hj : Start j)
    {S : Mask} {a} (ha : ¬ S a) (n : Nat) :
    ∀ x, x ∈ᵣ L[n] → x ∈ᵣ iter (anchor j S a) L[mark a] n := by
  have e (k) : iter (anchor j S a) L[mark a] k = prod j S L[index S a + k] := by
    induction k with
    | zero =>
      have h := hj.after S a
      rw [ite_eq_right ha] at h
      exact h.symm
    | succ k ih =>
      rw [iter, ih, anchor, braid (hj.prodGood S).toMap (hj.power _).toElementary,
        hj.powerShift (Nat.le_add_right _ _), Nat.add_assoc]
  rw [e n]
  exact fun x hx => (hj.schedule S S).approx.expands _ _ (grow (by omega) hx)

/-- The orbit of a rank map covers the original ladder cofinally. -/
def CofinalOrbit {X : Type u} [Rank X] (f : X → X) (a : X) : Prop :=
  ∀ n : Nat, ∃ k : Nat, ∀ x, x ∈ᵣ L[n] → x ∈ᵣ iter f a k

namespace Ladder
variable (A : Ladder.{u}) {f : A.Carrier → A.Carrier} (hf : Good f)

theorem J_inc (x) : J hf (A.inc x) = A.inc (f x) := by
  rw [← A.base_eq]
  exact J_base A.founded hf x

theorem J_height : J hf A.D = A.D := by
  rw [← A.segment_eq]
  exact J_segment A.founded hf

theorem J_covers : Stage.Covers (Ult hf) A.height := by
  intro x hx
  obtain ⟨y, rfl⟩ := A.exists_inc hx
  rw [← A.base_eq]
  exact segment_in_target A.founded hf _ (base_in _ _)

theorem J_iter (m n : Nat) :
    iter (J hf) (A.level m) n = A.inc (iter f L[m] n) := by
  induction n with
  | zero => exact (A.inc_level m).symm
  | succ n ih => rw [iter, ih, J_inc, iter]

theorem ordinal_fixed (ho : Ordinal A.height) : J hf A.height = A.height :=
  (elementary_J hf).rank_ordinal (transitive hf) ho ho (A.J_height hf)

theorem no_intermediate_cofinal (ho : Ordinal A.height) (m : Nat)
    (h : CofinalOrbit f L[m]) :
    ∀ x, A.κ m ∈ᵥ x → x ∈ᵥ A.height → J hf x ≠ x := by
  intro x hmx hx he
  have hstage : J hf (stage x) = stage x := by
    have hc : Stage.Covers (Ult hf) (J hf x) := by
      rw [he]
      exact fun y hy => A.J_covers hf y (stage_mono (ho.trans _ hx) _ hy)
    exact ((elementary_J hf).stage_eq (transitive hf) (ho.member hx) hc).trans (congrArg _ he)
  have ht (n) : iter (J hf) (A.level m) n ∈ᵥ stage x := by
    induction n with
    | zero => exact stage_lt hmx
    | succ n ih =>
      have e := ((elementary_J hf).mem (transitive hf) _ _).mpr ih
      rw [hstage] at e
      exact e
  obtain ⟨n, hn⟩ := A.bounded (stage_lt hx)
  obtain ⟨y, hy⟩ := A.exists_inc (stage_lt hx)
  have hy' : y ∈ᵣ L[n] := by
    change A.inc y ∈ᵥ A.inc L[n]
    rwa [hy, A.inc_level]
  obtain ⟨k,hk⟩ := h n
  have hm := hk y hy'
  change A.inc y ∈ᵥ A.inc (iter f L[m] k) at hm
  rw [hy, ← A.J_iter hf] at hm
  exact V.irr _ (stage_trans (ho.member hx).trans _ (ht k) _ hm)

theorem no_intermediate (ho : Ordinal A.height) (m : Nat)
    (h : ∀ n x, x ∈ᵣ L[n] → x ∈ᵣ iter f L[m] n) :
    ∀ x, A.κ m ∈ᵥ x → x ∈ᵥ A.height → J hf x ≠ x :=
  A.no_intermediate_cofinal hf ho m (fun n => ⟨n,h n⟩)

/-- No appeal to an identification of a generic fixed point with the
first one. The orbit hypothesis supplies a direct proof. -/
theorem J_i2_cofinal (ho : Ordinal A.height) {m : Nat} (ha : AtLevel f m)
    (h : CofinalOrbit f L[m]) :
    I2 (J hf) (Ult hf) (A.κ m) A.height where
  trans := transitive hf
  elem := elementary_J hf
  ordinal := ho
  below := (A.union _).mpr ⟨_, A.next m⟩
  fixed := A.ordinal_fixed hf ho
  covers := A.J_covers hf
  least := A.no_intermediate_cofinal hf ho m h
  fixes x hx := by
    have he := (A.limit m).self_sub _ hx
    obtain ⟨y, rfl⟩ := A.exists_inc (A.level_sub m _ he)
    have hy : y ∈ᵣ L[m] := by
      change A.inc y ∈ᵥ A.inc L[m]
      rwa [A.inc_level]
    rw [J_inc, ha.1 y hy]
  moves := by
    intro e
    have hc : Stage.Covers (Ult hf) (J hf (A.κ m)) := by
      rw [e]
      exact fun y hy => A.J_covers hf y (A.level_sub m y hy)
    have hfix := ((elementary_J hf).stage_eq (transitive hf)
      (A.limit m).toOrdinal hc).trans (congrArg stage e)
    change J hf (A.level m) = A.level m at hfix
    rw [← A.inc_level m, J_inc] at hfix
    have hm := ha.2
    rw [A.inc_inj hfix] at hm
    exact Rank.irr _ hm

theorem J_i2 (ho : Ordinal A.height) {m : Nat} (ha : AtLevel f m)
    (h : ∀ n x, x ∈ᵣ L[n] → x ∈ᵣ iter f L[m] n) : I2 (J hf) (Ult hf) (A.κ m) A.height :=
  A.J_i2_cofinal hf ho ha (fun n => ⟨n,h n⟩)

end Ladder
end Mitchell
