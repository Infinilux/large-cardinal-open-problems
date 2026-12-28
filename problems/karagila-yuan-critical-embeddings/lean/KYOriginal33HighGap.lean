import KYOriginal33BoundedBijection
import KYSyntacticSeedMeasure
import KYOriginal33RankOrbit
import KYSyntacticRankedCollection

/-! The high point in the image of original stages from an explicit
no-cardinal-gap cut. This lemma does not assume any global extension
of the candidate rank-segment embedding. -/
namespace KYGroundModel.FiniteRowTransfer

open KaragilaYuan.InternalLos KaragilaYuan.SyntacticForcingModel
open InternalZF ZFSyntax
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 1000000
noncomputable section
universe u
variable {A : Type u} (R : A → A → Prop)

def fragmentCardAt {n} (a : Fin n) : Formula n :=
  ba a (.not (.ex (fragmentBijAt 0 1 a.succ.succ)))

theorem realize_fragmentCardAt {n} (a : Fin n) (ρ : Fin n → A) :
    realize R (fragmentCardAt a) ρ ↔
      ∀ b, R b (ρ a) → ∀ f, ¬ FragmentBij R f b (ρ a) := by
  simp only [fragmentCardAt,realize_ba,realize,
    realize_fragmentBijAt,not_exists]
  rfl

def strictCofinalAt {n} (I k : Fin n) : Formula n :=
  ba k (be I.succ (.mem 1 0))

theorem realize_strictCofinalAt {n} (I k : Fin n) (ρ : Fin n → A) :
    realize R (strictCofinalAt I k) ρ ↔
      ∀ b, R b (ρ k) → ∃ a, R a (ρ I) ∧ R b a := by
  simp only [strictCofinalAt,realize_ba,realize_be,realize]
  rfl

variable (M : WModelOfZF R) {D N : A → Prop}

theorem high_image_stage_of_rank_gap
    (trD : Transitive R D) (trN : Transitive R N)
    (e : Subtype D → Subtype N) (elm : InternalSeed.Elementary (On R) (On R) e)
    (k I : Subtype D) (kplus : A) (okp : CodedOrdinal R kplus)
    (jOrd : CodedOrdinal R (e k).val)
    (move : R k.val (e k).val)
    (oldSub : sub R I.val k.val)
    (oldCof : ∀ b, R b k.val → ∃ a, R a I.val ∧ R b a)
    (oldCard : ∀ a, R a I.val → CodedInitial R M a)
    (gap : ∀ a, R k.val a → R a kplus → N a →
      ∃ f, N f ∧ CodedBijection R M k.val a f) :
    ∃ a, R a (e I).val ∧ R kplus a := by
  let ρ : Fin 2 → Subtype D := ![I,k]
  have sub' : Subset (On R) (e I) (e k) :=
    (realize_subset (On R) 0 1 (e ∘ ρ)).1
      ((elm (subsetAt (0 : Fin 2) 1) ρ).2 ((realize_subset (On R) 0 1 ρ).2
        (fun a h => oldSub a.val h)))
  have subN : sub R (e I).val (e k).val := fun a h =>
    sub' ⟨a,trN h (e I).property⟩ h
  have cof : ∀ b, On R b (e k) → ∃ a, On R a (e I) ∧ On R b a :=
    (realize_strictCofinalAt (On R) 0 1 (e ∘ ρ)).1
      ((elm (strictCofinalAt (0 : Fin 2) 1) ρ).2
        ((realize_strictCofinalAt (On R) 0 1 ρ).2 (fun b hb => by
          obtain ⟨a,ha,hab⟩ := oldCof b.val hb
          exact ⟨⟨a,trD ha I.property⟩,ha,hab⟩)))
  let φ : Formula 1 := ba 0 (fragmentCardAt 0)
  have allCard : realize (On R) φ (fun _ : Fin 1 => I) := by
    apply (realize_ba (On R) 0 (fragmentCardAt 0) (fun _ => I)).2
    intro a ha
    exact (realize_fragmentCardAt (On R) 0 (extend a (fun _ : Fin 1 => I))).2
      (fun b hb f hf => (oldCard a.val ha).2 b.val hb
        ⟨f.val,(fragmentBij_iff_coded R M _ _ _).1 ((fragmentBij_restrict_iff R trD f b a).1 hf)⟩)
  have ct := (elm φ (fun _ : Fin 1 => I)).2 allCard
  have no (a : Subtype N) (ha : On R a (e I)) (b f : Subtype N) (hb : On R b a) :
      ¬ FragmentBij (On R) f b a :=
    (realize_fragmentCardAt (On R) 0 (extend a (e ∘ (fun _ : Fin 1 => I)))).1
      ((realize_ba (On R) 0 (fragmentCardAt 0) (e ∘ (fun _ : Fin 1 => I))).1 ct a ha) b hb f
  let jOld : Subtype N := ⟨k.val,trN move (e k).property⟩
  obtain ⟨a,ha,hka⟩ := cof jOld move
  have oa : CodedOrdinal R a.val := CodedOrdinal.member R M jOrd (subN a.val ha)
  rcases CodedOrdinal.compare R M oa okp with eq|lt|gt
  · obtain ⟨b,hb,hab⟩ := cof a (subN a.val ha)
    exact ⟨b.val,hb,eq ▸ hab⟩
  · obtain ⟨f,hf,hBib⟩ := gap a.val hka lt a.property
    exact (no a ha jOld ⟨f,hf⟩ hka ((fragmentBij_restrict_iff R trN _ _ _).2
      ((fragmentBij_iff_coded R M _ _ _).2 hBib))).elim
  · exact ⟨a.val,ha,gt⟩

#print axioms high_image_stage_of_rank_gap
end
end KYGroundModel.FiniteRowTransfer
