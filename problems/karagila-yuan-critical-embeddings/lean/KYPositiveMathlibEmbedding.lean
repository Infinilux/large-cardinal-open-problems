import KYMembershipLanguage
import KYActualPositive

/-! The positive rank restriction is an ElementaryEmbedding in exactly
the pure Mathlib membership language used by the obstruction theorem. -/

namespace KYGroundModel.Positive

open KYForcingNames
open UniformSupportChoice.ActualNameBridge
open KYFinalRank
open KaragilaYuan.InternalLos
open scoped FirstOrder

universe u v

variable {P : Type u} {G : Type v} [Group G] [MulAction G P]

/-- The exact set of values of ground-admitted hereditarily symmetric names,
with the same support convention as the positive rank restriction. -/
abbrev actualW (V : GroundArena P) (H : ℕ → Subgroup G) (F : Set P) : Set ZFSet.{u} :=
  {a | InW V (acceptable H) F a}

/-- Flatten the proof-only nested subtypes, identifying rank < succ κ
with rank ≤ κ on the same actual W. The ambient values do not change. -/
def actualRankEquiv (V : GroundArena P) (H : ℕ → Subgroup G) (F : Set P)
    (κ : Cardinal.{u}) : ActualWRank V H F κ ≃ rankPart (actualW V H F) κ.ord where
  toFun a := ⟨a.1.1, a.1.2, Order.lt_succ_iff.mp a.2⟩
  invFun a := ⟨⟨a.1, a.2.1⟩, Order.lt_succ_iff.mpr a.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp] theorem actualRankEquiv_val (V : GroundArena P) (H : ℕ → Subgroup G) (F : Set P)
    (κ : Cardinal.{u}) (a : ActualWRank V H F κ) :
    (actualRankEquiv V H F κ a).1 = a.1.1 := rfl

@[simp] theorem actualRankEquiv_symm_val (V : GroundArena P) (H : ℕ → Subgroup G) (F : Set P)
    (κ : Cardinal.{u}) (a : rankPart (actualW V H F) κ.ord) :
    ((actualRankEquiv V H F κ).symm a).1.1 = a.1 := rfl

variable {V : GroundArena P} {H : ℕ → Subgroup G} {F : Set P}

local notation "W₀" => WType V (acceptable H) F

/-- Produce exactly the elementary embedding type required at the
Mathlib-language negative endpoint, including its lower-ordinal fixation
and critical-ordinal movement hypotheses. The theorem makes no claim
about the embedding's graph being internal or the target's closure. -/
theorem positive_restrict_to_mathlib_rank {T : Set ZFSet.{u}}
    (hT : ∀ {x y}, y ∈ T → x ∈ y → x ∈ T)
    (e : W₀ → T)
    (elem : ∀ {n} (φ : Formula n) (env : Fin n → W₀),
      realize (fun a b : T ↦ a.val ∈ b.val) φ (fun i ↦ e (env i)) ↔ realize WMem φ env)
    {κ : Cardinal.{u}} (K dom : W₀) (hK : K.val = κ.ord.toZFSet)
    (rankSpec : ∀ x : W₀, WMem x dom ↔ ZFSet.rank x.val < Order.succ κ.ord)
    (fix : ∀ x : W₀, WMem x K → (e x).val = x.val)
    (hOrd : (e K).val.IsOrdinal) (hMove : κ.ord.toZFSet ∈ (e K).val) :
    ∃ target : ZFSet.{u}, TransitivePart (target : Set ZFSet.{u}) ∧
      ∃ j : rankPart (actualW V H F) κ.ord ↪ₑ[memLanguage] (target : Set ZFSet.{u}),
        (∀ (b : rankPart (actualW V H F) κ.ord) (β : Ordinal.{u}), β < κ.ord →
          b.val = β.toZFSet → (j b).val = b.val) ∧
        (∀ b : rankPart (actualW V H F) κ.ord, b.val = κ.ord.toZFSet →
          (j b).val.IsOrdinal ∧ κ.ord.toZFSet ∈ (j b).val ∧ (j b).val ≠ b.val) := by
  obtain ⟨target, htarget, r, hr, hrfix, hord, hmove⟩ :=
    positive_restrict_to_rank hT e elem K dom hK rankSpec fix hOrd hMove
  let toPos := (actualRankEquiv V H F κ).symm
  let f (x : rankPart (actualW V H F) κ.ord) : (target : Set ZFSet.{u}) := r (toPos x)
  have hf : ∀ {n : ℕ} (φ : Formula n) (env : Fin n → rankPart (actualW V H F) κ.ord),
      realize PartMem φ (f ∘ env) ↔ realize PartMem φ env := by
    intro n φ env
    exact (hr φ (toPos ∘ env)).trans
      (realize_of_bijective_mem_map toPos toPos.bijective (fun _ _ ↦ Iff.rfl) φ env)
  let j := MembershipLanguage.elementaryEmbedding f hf
  have htr : TransitivePart (target : Set ZFSet.{u}) := fun _ _ hb ha ↦ htarget _ ha hb
  refine ⟨target, htr, j, ?_, ?_⟩
  · intro b β hβ hb
    have hbK : WMem (toPos b).1 K := by
      change b.val ∈ K.val
      rw [hb, hK, Ordinal.toZFSet_mem_toZFSet_iff]
      exact hβ
    exact hrfix (toPos b) hbK
  · intro b hb
    have he : toPos b = ⟨K, endpoint_rank_lt_succ hK⟩ :=
      Subtype.ext (Subtype.ext (hb.trans hK.symm))
    have hEq : (j b).val = (r ⟨K, endpoint_rank_lt_succ hK⟩).val := by
      change (r (toPos b)).val = _
      rw [he]
    have hm : κ.ord.toZFSet ∈ (j b).val := hEq.symm ▸ hmove
    exact ⟨hEq.symm ▸ hord, hm, fun h ↦ ZFSet.mem_irrefl _ ((h.trans hb) ▸ hm)⟩

#print axioms actualRankEquiv
#print axioms positive_restrict_to_mathlib_rank

end KYGroundModel.Positive
