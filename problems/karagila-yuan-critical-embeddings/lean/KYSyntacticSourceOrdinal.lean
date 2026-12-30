import KYSyntacticCodedOrdinal
import KYQ42Theory

/-! The repository's existing pure ordinal formula says that the set
and each of its members are transitive. Over any model of ZF this
agrees with the membership-linear formulation, by internal Foundation. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalZF
open InternalLos KYGroundModel GroundDischarge GroundHS ZFSyntax
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 1000000

universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)

private def Incomparable (x y : A) : Prop := x≠y ∧ ¬ R x y ∧ ¬ R y x

private def incomparableAt {n} (x y : Fin n) : Formula n :=
  (Formula.not (.eq x y)).and ((Formula.not (.mem x y)).and (Formula.not (.mem y x)))

private theorem realize_incomparableAt {n} (x y : Fin n) (env : Fin n → A) :
    realize R (incomparableAt x y) env ↔ Incomparable R (env x) (env y) := by rfl

include M in
theorem CodedOrdinal.of_transitive_members {K : A} (hK : InternalTransitive R K)
    (hmem : ∀ x, R x K → InternalTransitive R x) : CodedOrdinal R K := by
  classical
  refine ⟨hK,fun a b ha hb => ?_⟩
  by_contra nlin
  have hInc : Incomparable R a b :=
    ⟨fun e => nlin (Or.inl e),fun h => nlin (Or.inr (Or.inl h)),
      fun h => nlin (Or.inr (Or.inr h))⟩
  let φ : Formula 2 := .ex ((Formula.mem 0 2).and (incomparableAt 1 0))
  have hφ : Def R (fun x => ∃ y, R y K ∧ Incomparable R x y) :=
    ⟨1,φ,![K],by
      intro x
      simp only [φ,realize,realize_incomparableAt R]
      rfl⟩
  let B := sep R M K hφ
  have hB (x : A) : R x B ↔ R x K ∧ ∃ y, R y K ∧ Incomparable R x y :=
    mem_sep R M _ _ _
  obtain ⟨x,hxB,hxmin⟩ := membership_setWF R M K B (fun z hz => ((hB z).1 hz).1)
    ⟨a,(hB a).2 ⟨ha,b,hb,hInc⟩⟩
  obtain ⟨hxK,y₀,hy₀,hIn₀⟩ := (hB x).1 hxB
  have hψ : Def R (fun y => Incomparable R x y) :=
    ⟨1,incomparableAt 1 0,![x],fun y => realize_incomparableAt R 1 0 (extend y ![x])⟩
  let C := sep R M K hψ
  have hC (y : A) : R y C ↔ R y K ∧ Incomparable R x y := mem_sep R M _ _ _
  obtain ⟨y,hyC,hymin⟩ := membership_setWF R M K C (fun z hz => ((hC z).1 hz).1)
    ⟨y₀,(hC y₀).2 ⟨hy₀,hIn₀⟩⟩
  obtain ⟨hyK,⟨hne,hnxy,hnyx⟩⟩ := (hC y).1 hyC
  have hSub₁ (z : A) (hz : R z x) : R z y := by
    by_contra hzy
    have hzy' : Incomparable R z y := ⟨fun e => hnyx (e ▸ hz),hzy,
      fun hyz => hnyx (hmem x hxK y z hyz hz)⟩
    exact hxmin z ((hB z).2 ⟨hK z x hz hxK,y,hyK,hzy'⟩) hz
  have hSub₂ (z : A) (hz : R z y) : R z x := by
    by_contra hzx
    have hzx' : Incomparable R x z := ⟨fun e => hnxy (e.symm ▸ hz),
      fun hxz => hnxy (hmem y hyK x z hxz hz),hzx⟩
    exact hymin z ((hC z).2 ⟨hK z y hz hyK,hzx'⟩) hz
  exact hne (ext R M x y (fun z => ⟨hSub₁ z,hSub₂ z⟩))

include M in
theorem realize_ordinalAt_internal {n : ℕ} (k : Fin n) (env : Fin n → A) :
    realize R (CriticalSentenceParts.ordinalAt k) env ↔ CodedOrdinal R (env k) := by
  rw [CriticalSentenceParts.ordinalAt,GroundOrbit.realize_relabel]
  change realize R vonNeumannOneFormula (fun _ => env k) ↔ _
  rw [realize_vonNeumannOne]
  constructor
  · rintro ⟨h,hmem⟩
    exact CodedOrdinal.of_transitive_members R M (fun x y hx hy => h y x hy hx)
      (fun a ha x y hx hy => hmem a y x ha hy hx)
  · intro h
    exact ⟨fun y x hy hx => h.1 x y hx hy,fun a y x ha hy hx =>
      (CodedOrdinal.member R M h ha).1 x y hx hy⟩

include M in
theorem codedOrdinal_of_internal_uncountableCardinal {n : ℕ} (k Ω : Fin n)
    (env : Fin n → A) (h : realize R (GlobalUltrapowerSentence.uncountableCardinalAt k Ω) env) :
    CodedOrdinal R (env k) :=
  (realize_ordinalAt_internal R M k env).1 h.1

#print axioms CodedOrdinal.of_transitive_members
#print axioms realize_ordinalAt_internal
end KaragilaYuan.SyntacticForcingModel.InternalZF
