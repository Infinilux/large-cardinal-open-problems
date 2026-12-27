import KYCriticalSentenceParts
import KYFinalRankNoClosure
import KYSetRestriction

/-! Internal rank-domain transport along a genuine full embedding of
transitive ZF models. This identifies the actual set-sized image
domain with the rank cut of its surrounding global target. -/

namespace KYGroundModel.RankImage

open GroundDischarge GroundHS GroundRank CriticalSentenceParts
  KYFinalRank KaragilaYuan.InternalLos
universe u

variable {P Q : Type u} (S : CodedGround P) (T : CodedGround Q)
variable (MS : GroundModelZF S) (MT : GroundModelZF T)
variable (e : GroundType S → GroundType T)
variable (elem : ∀ {n : ℕ} (φ : KaragilaYuan.InternalLos.Formula n) (ρ : Fin n → GroundType S),
  realize GroundMem φ ρ ↔ realize GroundMem φ (e ∘ ρ))

include MS MT elem in
theorem image_rank_domain (κ d : GroundType S) (hκ : κ.val.IsOrdinal)
    (hD : ∀ x : GroundType S, x.val∈d.val ↔ x.val.rank≤κ.val.rank) :
    (e κ).val.IsOrdinal ∧
    ((e d).val : Set ZFSet.{u}) = rankPart T.ground (e κ).val.rank := by
  have ho₁ := (realize_ordinalAt S (0 : Fin 1) (fun _ : Fin 1 => κ)).mpr hκ
  have ho₂ := (realize_ordinalAt T (0 : Fin 1) (fun _ : Fin 1 => e κ)).mp
    ((elem (ordinalAt (0 : Fin 1)) (fun _ : Fin 1 => κ)).mp ho₁)
  have hd₁ := (realize_rankDomainAt S MS 0 1 (vec2 d κ) hκ).mpr hD
  have hd₂ := (realize_rankDomainAt T MT 0 1 (e ∘ vec2 d κ) ho₂).mp
    ((elem (rankDomainAt 0 1) (vec2 d κ)).mp hd₁)
  refine ⟨ho₂,Set.ext (fun x => ?_)⟩
  constructor
  · intro hx
    let x' : GroundType T := ⟨x,T.transitive hx (e d).property⟩
    exact ⟨x'.property,(hd₂ x').mp hx⟩
  · intro hx
    exact (hd₂ ⟨x,hx.1⟩).mpr hx.2

#print axioms KYGroundModel.RankImage.image_rank_domain


def admittedMember (d : GroundType S) (x : (d.val : Set ZFSet.{u})) : GroundType S :=
  ⟨x.val,S.transitive x.property d.property⟩

include elem in
theorem image_set_restriction (d : GroundType S) :
    ∃ f : ↥(d.val : Set ZFSet.{u}) → ↥((e d).val : Set ZFSet.{u}),
      (∀ a, (f a).val=(e (admittedMember S d a)).val) ∧
      ∀ {n} (φ : KaragilaYuan.InternalLos.Formula n) (ρ : Fin n → (d.val : Set ZFSet.{u})),
        realize PartMem φ (f ∘ ρ) ↔ realize PartMem φ ρ := by
  obtain ⟨r,hr,hE⟩ := restrictedEmbedding_actualSet (fun ha hb => T.transitive hb ha) e
    (fun φ ρ => (elem φ ρ).symm) d
  let u (a : (d.val : Set ZFSet.{u})) : {a : GroundType S // GroundMem a d} :=
    ⟨admittedMember S d a,a.property⟩
  have hu : Function.Bijective u := by
    constructor
    · intro a b h
      exact Subtype.ext (congrArg (fun z : {a : GroundType S // GroundMem a d} => z.val.val) h)
    · intro a
      exact ⟨⟨a.val.val,a.property⟩,rfl⟩
  let f := r ∘ u
  refine ⟨f,fun a => hr (u a),fun φ ρ => ?_⟩
  exact (hE φ (u ∘ ρ)).trans (realize_of_bijective_mem_map u hu (fun _ _ => Iff.rfl) φ ρ)

#print axioms KYGroundModel.RankImage.image_set_restriction

end KYGroundModel.RankImage
