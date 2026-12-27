import KYPriorLiteralSeed
import KYPriorEastonTransport

set_option maxHeartbeats 1200000
set_option Elab.async false

namespace KYGroundModel.PriorEastonTransport
open GroundDischarge GroundHS GroundOrbit
open KaragilaYuan.InternalLos
open KYGroundModel.UltrapowerSentence
open KYGroundModel.CriticalSentenceParts
open KYGroundModel.PriorGroundUltrapower
open KYGroundModel.ActualPriorGroundCollapse
open KYGroundModel.WBaseClosure (modelSep)
open scoped Classical
universe u
variable {P : Type u} {C : CodedGround P} (M : GroundModelZF C)
variable {K Ω U : GroundType C}
variable (AC : GroundWellOrdering C) (hΩ : Ω.val = KYFinalRank.ωSet)
variable (hΩK : Ω.val ∈ K.val) (hU : NormalOn C K U)

local notation "V₁" => liftedGround M AC hΩ hΩK hU
local notation "Z₁" => liftedZF M AC hΩ hΩK hU
local notation "J" => j M AC hΩ hΩK hU
local notation "c" => collapse (M:=M) AC hΩ hΩK hU

theorem j_mem_j (a b : GroundType C) : (J a).val ∈ (J b).val ↔ a.val ∈ b.val :=
  (collapse_mem (M:=M) AC hΩ hΩK hU _ _).trans (cls_diag_mem_iff hU a b)

theorem j_pair_mem_j (F x y : GroundType C) :
    ZFSet.pair (J x).val (J y).val ∈ (J F).val ↔ ZFSet.pair x.val y.val ∈ F.val := by
  let φ := pairMemAt (0 : Fin 3) 1 2
  let ρ := vec3 F x y
  exact ((realize_pairMemAt V₁ Z₁ 0 1 2 (fun i => J (ρ i))).symm.trans
    (j_elementary M AC hΩ hΩK hU φ ρ)).trans
      (realize_pairMemAt C M 0 1 2 ρ)

theorem j_pair_value (p x y : GroundType C) (hp : p.val = ZFSet.pair x.val y.val) :
    (J p).val = ZFSet.pair (J x).val (J y).val :=
  (ground_realize_pairAt V₁ Z₁ (0 : Fin 3) 1 2 (fun i => J (vec3 p x y i))).1
    ((j_elementary M AC hΩ hΩK hU (pairAt 0 1 2) (vec3 p x y)).2
      ((ground_realize_pairAt C M 0 1 2 (vec3 p x y)).2 hp))

private def traceMember (F x K U : Fin 4) : Formula 4 :=
  boundedEx U (traceAt K.succ 0 (.ex ((pairMemAt F.succ.succ.succ 1 0).and
    (.mem x.succ.succ.succ 0))))

private theorem realize_traceMember (F a : GroundType C) (f : FunCode K M)
    (hF : ∀ i y, ZFSet.pair i.val y.val ∈ F.val ↔ y = f.val i) :
    realize GroundMem (traceMember 1 0 2 3) (extend a (vec3 F K U)) ↔
      traceSet K (related GroundMem (IFun.constant (data C M K) a) f) ∈ U.val := by
  simp only [traceMember,realize_boundedEx C,realize_traceAt C,realize,realize_pairMemAt C M]
  let S := related GroundMem (IFun.constant (data C M K) a) f
  change (∃ A : GroundType C, A.val ∈ U.val ∧ ∀ i : GroundType C,
    i.val ∈ A.val ↔ i.val ∈ K.val ∧ ∃ y : GroundType C,
      ZFSet.pair i.val y.val ∈ F.val ∧ a.val ∈ y.val) ↔ _
  have hRead (i : Index C K) :
      (∃ y : GroundType C, ZFSet.pair i.val y.val ∈ F.val ∧ a.val ∈ y.val) ↔ S i := by
    constructor
    · rintro ⟨y,hy,hy'⟩
      change a.val ∈ (f.val i).val
      rwa [← (hF i y).1 hy]
    · exact fun h => ⟨f.val i,(hF i _).2 rfl,h⟩
  constructor
  · rintro ⟨A,hA,hAr⟩
    have hSub : A.val ⊆ K.val := fun z hz => ((hAr ⟨z,C.transitive hz A.property⟩).1 hz).1
    have he : A.val = traceSet K S := by
      apply trace_ext hSub (trace_subset _)
      intro i
      exact (hAr (idx C K i)).trans ((and_iff_right i.property).trans
        ((hRead i).trans (mem_traceSet _ i).symm))
    exact he ▸ hA
  · intro h
    let A : GroundType C := ⟨traceSet K S,
      traceSet_ground (M:=M) (baseClosure.relatedOK (IFun.constant (data C M K) a) f)⟩
    refine ⟨A,h,fun i => ?_⟩
    constructor
    · intro hi
      let i' : Index C K := ⟨i.val,trace_subset S hi⟩
      exact ⟨i'.property,(hRead i').2 ((mem_traceSet _ i').1 hi)⟩
    · rintro ⟨hi,hp⟩
      let i' : Index C K := ⟨i.val,hi⟩
      exact (mem_traceSet _ i').2 ((hRead i').1 hp)

/-- Pull the membership relation of any target set back along the actual
relative j on a prior set B. Separation evaluates the internal U on
the real comparison trace of a prior-coded representative. -/
theorem prior_target_trace (B : GroundType C) (s : GroundType V₁) :
    ∃ t : GroundType C, ∀ a : GroundType C,
      a.val ∈ t.val ↔ a.val ∈ B.val ∧ (J a).val ∈ s.val := by
  obtain ⟨x,hx⟩ := s.property
  obtain ⟨f,he⟩ := cls_surjective (M:=M) hU x
  obtain ⟨F,hF⟩ := graph_reads (fun _ : Fin 1 => f)
  obtain ⟨t,hT⟩ := modelSep (n:=3) C M (traceMember 1 0 2 3) (vec3 (F 0) K U) B
  refine ⟨t,fun a => (hT a).trans (Iff.rfl.and ?_)⟩
  refine (realize_traceMember M (F 0) a f (hF 0)).trans ?_
  have e : (c) (cls hU f) = s.val := (congrArg c he).trans hx
  rw [← e]
  exact (mem_cls hU (IFun.constant (data C M K) a) f).symm.trans
    (collapse_mem (M:=M) AC hΩ hΩK hU _ _).symm

/-- No new target subsets of any pointwise-fixed prior set. No
claim that the target itself is a prior-owned set is used. -/
theorem target_subset_ground_of_pointwise_fixed (B : GroundType C) (s : GroundType V₁)
    (hs : s.val ⊆ B.val)
    (fix : ∀ a : GroundType C, a.val ∈ B.val → (J a).val = a.val) :
    s.val ∈ C.ground := by
  obtain ⟨t,ht⟩ := prior_target_trace M AC hΩ hΩK hU B s
  have e : t.val = s.val := by
    ext z
    constructor
    · intro hz
      let a : GroundType C := ⟨z,C.transitive hz t.property⟩
      obtain ⟨ha,he⟩ := (ht a).1 hz
      have eq : (J a).val = z := fix a ha
      rwa [eq] at he
    · intro hz
      let a : GroundType C := ⟨z,C.transitive (hs hz) B.property⟩
      exact (ht a).2 ⟨hs hz,(fix a (hs hz)).symm ▸ hz⟩
  exact e ▸ t.property

theorem target_subset_index_in_prior (hK : K.val.IsOrdinal) (s : GroundType V₁)
    (hs : s.val ⊆ K.val) : s.val ∈ C.ground :=
  target_subset_ground_of_pointwise_fixed M AC hΩ hΩK hU K s hs
    (relativeJ_fixes_below AC hΩ hΩK hU hK)

theorem seed_mem_image_iff_large (hK : K.val.IsOrdinal) (A : GroundType C)
    (hA : A.val ⊆ K.val) : K.val ∈ (J A).val ↔ A.val ∈ U.val := by
  have he : traceSet K (related GroundMem (indexIdentity (K:=K) (M:=M))
      (IFun.constant (data C M K) A)) = A.val := by
    apply trace_ext (trace_subset _) hA
    intro i
    exact mem_traceSet _ i
  change K.val ∈ (c) (diagonal (measure M hU) A) ↔ A.val ∈ U.val
  rw [← collapse_ordinalIdentitySeed AC hΩ hΩK hU hK,collapse_mem]
  change reducedMem (measure M hU) (cls hU indexIdentity)
    (cls hU (IFun.constant (data C M K) A)) ↔ A.val ∈ U.val
  rw [mem_cls,he]

/-- An actual prior onto graph from α<κ ensures j(s) contains exactly
images of members of s. No ambient enumeration is substituted. -/
theorem j_members_of_ground_enumerated (hK : K.val.IsOrdinal) (α s F : GroundType C)
    (hα : α.val ∈ K.val) (hF : GraphFunction F.val α.val s.val)
    (onto : ∀ y : GroundType C, y.val ∈ s.val → ∃ x : GroundType C,
      x.val ∈ α.val ∧ ZFSet.pair x.val y.val ∈ F.val)
    (b : GroundType V₁) :
    b.val ∈ (J s).val ↔ ∃ a : GroundType C, a.val ∈ s.val ∧ J a = b := by
  let ρ := vec3 F α s
  let η := fun i => J (ρ i)
  have h₁ := (realize_arrowAt V₁ Z₁ 0 1 2 η).1
    ((j_elementary M AC hΩ hΩK hU (arrowAt 0 1 2) ρ).2
      ((realize_arrowAt C M 0 1 2 ρ).2 hF))
  have ontoF {Q : Type u} (E : CodedGround Q) (N : GroundModelZF E) (η' : Fin 3 → GroundType E) :
      realize GroundMem (ontoAt 0 1 2) η' ↔ ∀ y : GroundType E, y.val ∈ (η' 2).val →
        ∃ x : GroundType E, x.val ∈ (η' 1).val ∧ ZFSet.pair x.val y.val ∈ (η' 0).val := by
    simp only [ontoAt,realize_boundedAll E,realize_boundedEx E,realize_pairMemAt E N]
    rfl
  have h₂ := (ontoF V₁ Z₁ η).1 ((j_elementary M AC hΩ hΩK hU (ontoAt 0 1 2) ρ).2
    ((ontoF C M ρ).2 onto))
  constructor
  · intro hb
    obtain ⟨x,hx,he⟩ := h₂ b hb
    have halpha : (J α).val = α.val := relativeJ_fixes_below AC hΩ hΩK hU hK α hα
    have hx' : x.val ∈ α.val := halpha ▸ hx
    let x' : GroundType C := ⟨x.val,C.transitive hx' α.property⟩
    have hJx : J x' = x :=
      Subtype.ext (relativeJ_fixes_below AC hΩ hΩK hU hK x' (hK.isTransitive.mem_trans hx' hα))
    obtain ⟨y,hy,hyF⟩ := hF.total x.val hx'
    let a : GroundType C := ⟨y,C.transitive hy s.property⟩
    have haF : ZFSet.pair (J x').val (J a).val ∈ (J F).val :=
      (j_pair_mem_j M AC hΩ hΩK hU F x' a).2 hyF
    have hA : ZFSet.pair x.val (J a).val ∈ (J F).val := hJx ▸ haF
    exact ⟨a,hy,Subtype.ext (h₁.single _ _ _ hA he)⟩
  · rintro ⟨a,ha,rfl⟩
    exact (j_mem_j M AC hΩ hΩK hU a s).2 ha

/-- Lower-rank fixation conditional only on genuine prior ordinal
enumerations of the lower-rank sets in question. -/
theorem j_value_of_prior_rank_enumerations (hK : K.val.IsOrdinal)
    (enum : ∀ s : GroundType C, s.val.rank < K.val.rank →
      ∃ α F : GroundType C, α.val ∈ K.val ∧ GraphFunction F.val α.val s.val ∧
      (∀ y : GroundType C, y.val ∈ s.val →
        ∃ x : GroundType C, x.val ∈ α.val ∧ ZFSet.pair x.val y.val ∈ F.val))
    (s : GroundType C) (hs : s.val.rank < K.val.rank) : (J s).val = s.val := by
  have hAll (v : ZFSet.{u}) : ∀ hv : v ∈ C.ground, v.rank < K.val.rank →
      (J ⟨v,hv⟩).val = v := by
    induction v using ZFSet.mem_wf.induction with
    | h v ih =>
      intro hv hr
      let s' : GroundType C := ⟨v,hv⟩
      obtain ⟨α,F,hα,hF,hOn⟩ := enum s' hr
      apply ZFSet.ext
      intro z
      constructor
      · intro hz
        let b : GroundType V₁ := ⟨z,(V₁).transitive hz (J s').property⟩
        obtain ⟨a,ha,e⟩ := (j_members_of_ground_enumerated M AC hΩ hΩK hU hK
          α s' F hα hF hOn b).1 hz
        have he : (J a).val = a.val := ih a.val ha a.property ((ZFSet.rank_lt_of_mem ha).trans hr)
        have ee : a.val = z := he.symm.trans (congrArg Subtype.val e)
        rwa [ee] at ha
      · intro hz
        let a : GroundType C := ⟨z,C.transitive hz hv⟩
        have he : (J a).val = z := ih z hz a.property ((ZFSet.rank_lt_of_mem hz).trans hr)
        exact he ▸ (j_mem_j M AC hΩ hΩK hU a s').2 hz
  exact hAll s.val s.property hs

#print axioms prior_target_trace
#print axioms target_subset_index_in_prior
#print axioms seed_mem_image_iff_large
#print axioms j_members_of_ground_enumerated
#print axioms j_value_of_prior_rank_enumerations

end KYGroundModel.PriorEastonTransport
