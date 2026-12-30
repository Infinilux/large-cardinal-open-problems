import Mitchell.Height

/-! # Rank-to-rank realization over V -/
namespace Mitchell
open V
universe u v

/-- The canonical bounded system of derived tests, as a set of
Kuratowski pairs in V. The domain of every test B lies below λ. -/
noncomputable def derived (lam : V.{u}) (j : V.{u} → V.{u}) : V.{u} :=
  let D := stage lam
  collect (fun p : {p : idx D × idx D // item D p.1 ∈ᵥ j (item D p.2)} =>
    op (item D p.val.1) (item D p.val.2))

theorem mem_derived {lam z : V.{u}} {j : V.{u} → V.{u}} :
    z ∈ᵥ derived lam j ↔ ∃ a B, a ∈ᵥ stage lam ∧ B ∈ᵥ stage lam ∧ a ∈ᵥ j B ∧ op a B = z := by
  unfold derived
  dsimp only
  rw [mem_collect]
  constructor
  · rintro ⟨⟨⟨i,k⟩,h⟩,rfl⟩
    exact ⟨_,_,item_mem _ i,item_mem _ k,h,rfl⟩
  · rintro ⟨_,_,⟨i,rfl⟩,⟨k,rfl⟩,h,rfl⟩
    exact ⟨⟨(i,k),h⟩,rfl⟩

theorem Ladder.derived_eq (A : Ladder.{u}) {f : A.Carrier → A.Carrier} (hf : Good f) :
    derived A.height (J hf) = extender A.founded f := by
  apply V.ext
  intro z
  rw [mem_derived, extender, mem_pack]
  constructor
  · rintro ⟨a,B,ha,hB,h,rfl⟩
    obtain ⟨x,rfl⟩ := A.exists_inc ha
    obtain ⟨y,rfl⟩ := A.exists_inc hB
    rw [A.J_inc] at h
    exact ⟨x,y,h,by rw [A.base_eq]; exact A.pair_inc _ _⟩
  · rintro ⟨x,y,he,rfl⟩
    exact ⟨_,_, A.inside x,A.inside y,by rw [A.J_inc]; exact he,
      by rw [A.base_eq]; exact (A.pair_inc _ _).symm⟩

/-- A presentation of an actual extender ultrapower at a specified
height. Both the target and embedding are computed from the seed tests.
The I2 property is checked on this very ultrapower. -/
structure RankExtender (lam : V.{u}) where
  A : Ladder.{u}
  height : A.height = lam
  f : A.Carrier → A.Carrier
  good : Good f
  crit : V.{u}
  rankToRank : I2 (J good) (Ult good) crit lam

namespace RankExtender
variable {lam : V.{u}}
noncomputable def code (E : RankExtender lam) := derived lam (J E.good)
def target (E : RankExtender lam) := Ult E.good
def Mitchell (E F : RankExtender lam) := F.target E.code

theorem code_eq (E : RankExtender lam) : E.code = extender E.A.founded E.f := by
  unfold code
  exact (congrArg (fun l => derived l (J E.good)) E.height.symm).trans (E.A.derived_eq E.good)

theorem wf (E : RankExtender lam) : WellFounded (Rep.Mem E.f) := Rep.wellFounded E.good

end RankExtender

variable {j : V.{u} → V.{u}} {M} {κ lam : V.{u}} {P : Type v} {r : P → P → Prop}

namespace I2
variable (H : I2 j M κ lam)

noncomputable def realize (c : P → Nat) (r : P → P → Prop) (s : P) :
    RankExtender lam where
  A := H.ladder
  height := rfl
  f := family H.embedding.restrict c r s
  good := H.start.family_good c r s
  crit := H.ladder.κ (mark (Slots.pin c s))
  rankToRank := H.ladder.J_i2 (H.start.family_good c r s) H.ordinal
    (H.start.family_at c r s) (H.start.anchorOrbit (Slots.pin_out c r s))

variable {c : P → Nat}
theorem exact_order (hc : Function.Injective c) (hr : Strict r) (s t : P) :
    (H.realize c r t).target (H.realize c r s).code ↔ r s t := by
  rw [RankExtender.code_eq]
  exact (membership_iff H.ladder.founded (H.realize c r t).good _).trans
    ((H.start.realizes hc hr).order s t)

theorem distinct (hc : Function.Injective c) (hr : Strict r) :
    Function.Injective (fun s => (H.realize c r s).code) := by
  intro s t h
  change (H.realize c r s).code = (H.realize c r t).code at h
  rw [RankExtender.code_eq,RankExtender.code_eq] at h
  exact (H.start.realizes hc hr).distinct (pack_inj H.ladder.founded h)

theorem crit_inj (hc : Function.Injective c) (r : P → P → Prop) :
    Function.Injective (fun s => (H.realize c r s).crit) := by
  intro s t h
  have e : H.ladder.level (mark (Slots.pin c s)) =
      H.ladder.level (mark (Slots.pin c t)) := congrArg stage h
  rw [← H.ladder.inc_level, ← H.ladder.inc_level] at e
  have eq := level_eq.mp (H.ladder.inc_inj e)
  apply Slots.pin_inj hc
  exact mark_inj eq

end I2

/-- The only large-cardinal input is a single elementary embedding with
the rank-to-rank property. All constructed targets are over V at lam. -/
theorem rank_to_rank_universal (H : I2 j M κ lam) (hc : AtMostCountable P) (hr : Strict r) :
    ∃ E : P → RankExtender lam,
      Function.Injective (fun s => (E s).code) ∧
      Function.Injective (fun s => (E s).crit) ∧
      ∀ s t, (E t).target (E s).code ↔ r s t := by
  obtain ⟨c, h⟩ := hc
  exact ⟨H.realize c r, H.distinct h hr, H.crit_inj h r, H.exact_order h hr⟩

/-- One rank-to-rank extender suffices, in the original orientation. -/
theorem from_one_extender (E₀ : RankExtender lam) (hc : AtMostCountable P) (hr : Strict r) :
    ∃ E : P → RankExtender lam,
      Function.Injective (fun s => (E s).code) ∧
      Function.Injective (fun s => (E s).crit) ∧
      ∀ s t, (E s).Mitchell (E t) ↔ r s t :=
  rank_to_rank_universal E₀.rankToRank hc hr

end Mitchell
