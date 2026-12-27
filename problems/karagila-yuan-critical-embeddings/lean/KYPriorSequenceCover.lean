import KYPriorShortSequence

/-! From literal κ-indexed closure to a prior-coded sequence on any
target-owned domain with a prior-owned cover by κ. Both recoding and
recovering use genuine internal graph operations, not ambient sizes. -/
namespace KYGroundModel.ActualPriorGroundCollapse

open Set
open GroundDischarge GroundHS GroundOrbit
open KaragilaYuan.InternalLos
open PriorGroundUltrapower PriorEastonTransport
open UltrapowerSentence (NormalOn)
open CriticalSentenceParts (GraphFunction ordinalAt realize_ordinalAt)
open WBaseClosure (modelSep)
open scoped Classical

universe u
variable {P : Type u} {C : CodedGround P} {M : GroundModelZF C}
variable {K Ω U : GroundType C}
variable (AC : GroundWellOrdering C) (hΩ : Ω.val = KYFinalRank.ωSet)
    (hΩK : Ω.val ∈ K.val) (hU : NormalOn C K U)

local notation "V₁" => liftedGround M AC hΩ hΩK hU
local notation "Z₁" => liftedZF M AC hΩ hΩK hU
local notation "J" => j M AC hΩ hΩK hU

/-- A common middle coordinate of two genuine graphs. Flipping the
first graph recovers the original value along a surjective cover. -/
def graphJoinF (flip : Bool) : Formula 3 :=
  .ex <| .ex <| .ex <|
    (pairAt 3 2 0).and ((pairMemAt 4 (if flip then 1 else 2) (if flip then 2 else 1)).and
      (pairMemAt 5 1 0))

theorem realize_graphJoinF (A : CodedGround P) (Z : GroundModelZF A)
    (p F G i y : GroundType A) (hp : p.val = ZFSet.pair i.val y.val) (flip : Bool) :
    realize GroundMem (graphJoinF flip) (vec3 p F G) ↔
      ∃ j : GroundType A,
        ZFSet.pair (if flip then j.val else i.val) (if flip then i.val else j.val) ∈ F.val ∧
        ZFSet.pair j.val y.val ∈ G.val := by
  cases flip <;>
    simp only [graphJoinF,realize,ground_realize_pairAt A Z,realize_pairMemAt A Z,
      Bool.false_eq_true,ite_false,ite_true]
  · change (∃ a b c : GroundType A, p.val = ZFSet.pair a.val c.val ∧
      ZFSet.pair a.val b.val ∈ F.val ∧ ZFSet.pair b.val c.val ∈ G.val) ↔ _
    constructor
    · rintro ⟨a,b,c,he,ha,hc⟩
      obtain ⟨ha',hc'⟩ := ZFSet.pair_inj.1 (hp.symm.trans he)
      exact ⟨b,ha'.symm ▸ ha,hc'.symm ▸ hc⟩
    · rintro ⟨b,ha,hc⟩
      exact ⟨i,b,y,hp,ha,hc⟩
  · change (∃ a b c : GroundType A, p.val = ZFSet.pair a.val c.val ∧
      ZFSet.pair b.val a.val ∈ F.val ∧ ZFSet.pair b.val c.val ∈ G.val) ↔ _
    constructor
    · rintro ⟨a,b,c,he,ha,hc⟩
      obtain ⟨ha',hc'⟩ := ZFSet.pair_inj.1 (hp.symm.trans he)
      exact ⟨b,ha'.symm ▸ ha,hc'.symm ▸ hc⟩
    · rintro ⟨b,ha,hc⟩
      exact ⟨i,b,y,hp,ha,hc⟩

/-- Exact bounded join exists in any of the genuine transitive ZF
models. It is not closure under arbitrary ambient subsets. -/
theorem ground_graphJoin (A : CodedGround P) (Z : GroundModelZF A)
    (B D F G : GroundType A) (flip : Bool) :
    ∃ S : GroundType A, ∀ z : ZFSet.{u}, z ∈ S.val ↔
      ∃ i ∈ B.val, ∃ y ∈ D.val, z = ZFSet.pair i y ∧
        ∃ j : ZFSet.{u}, ZFSet.pair (if flip then j else i) (if flip then i else j) ∈ F.val ∧
          ZFSet.pair j y ∈ G.val := by
  let bound : GroundType A := ⟨ZFSet.prod B.val D.val,prod_ground A Z B.property D.property⟩
  obtain ⟨S,hS⟩ := modelSep (n:=2) A Z (graphJoinF flip) (vec2 F G) bound
  refine ⟨S,fun z => ?_⟩
  constructor
  · intro hz
    let p : GroundType A := ⟨z,A.transitive hz S.property⟩
    obtain ⟨i,hi,y,hy,he⟩ := ZFSet.mem_prod.mp ((hS p).mp hz).1
    let i' : GroundType A := ⟨i,A.transitive hi B.property⟩
    let y' : GroundType A := ⟨y,A.transitive hy D.property⟩
    obtain ⟨j,hj₁,hj₂⟩ := (realize_graphJoinF A Z p F G i' y' he flip).mp ((hS p).mp hz).2
    exact ⟨i,hi,y,hy,he,j.val,hj₁,hj₂⟩
  · rintro ⟨i,hi,y,hy,rfl,j,hj₁,hj₂⟩
    let i' : GroundType A := ⟨i,A.transitive hi B.property⟩
    let y' : GroundType A := ⟨y,A.transitive hy D.property⟩
    let j' : GroundType A := ⟨j,(pair_components_ground A G.property hj₂).1⟩
    let p : GroundType A := ⟨_,rawPair_ground A Z i'.property y'.property⟩
    exact (hS p).mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hi,hy⟩,
      (realize_graphJoinF A Z p F G i' y' rfl flip).mpr ⟨j',hj₁,hj₂⟩⟩

/-- The target contains every prior ordinal. Its image is an ordinal
not smaller than the original, and the target is transitive. -/
theorem prior_ordinal_in_target (a : GroundType C) (ha : a.val.IsOrdinal) :
    a.val ∈ (V₁).ground := by
  have ord (b : GroundType C) (hb : b.val.IsOrdinal) : ((J) b).val.IsOrdinal :=
    (realize_ordinalAt V₁ 0 (fun _ : Fin 1 => (J) b)).mp
      ((j_elementary M AC hΩ hΩK hU (ordinalAt (0 : Fin 1)) (fun _ => b)).mpr
        ((realize_ordinalAt C 0 (fun _ : Fin 1 => b)).mpr hb))
  have claim (z : ZFSet.{u}) : ∀ hz : z ∈ C.ground, z.IsOrdinal → z ⊆ ((J) ⟨z,hz⟩).val := by
    induction z using ZFSet.mem_wf.induction with
    | h z ih =>
      intro hz hzo y hy
      let a : GroundType C := ⟨z,hz⟩
      let b : GroundType C := ⟨y,C.transitive hy hz⟩
      have hyo := hzo.mem hy
      have hJ := (j_mem_j M AC hΩ hΩK hU b a).mpr hy
      rcases hyo.eq_or_mem_of_subset (ord b hyo) (ih y hy b.property hyo) with h|h
      · exact h.symm ▸ hJ
      · exact (ord a hzo).isTransitive.mem_trans h hJ
  rcases ha.eq_or_mem_of_subset (ord a ha) (claim a.val a.property ha) with h|h
  · exact h.symm ▸ ((J) a).property
  · exact (V₁).transitive h ((J) a).property

set_option maxHeartbeats 1100000 in
/-- Cover-based short sequence closure. A coded surjection from κ
is a native prior hypothesis (e.g. the internal size bound for an
ordinal γ < κ⁺); the theorem does not use an ambient cardinal claim.
The original literal sequence graph, not just the recoding, belongs
to the actual target. -/
theorem prior_coded_covered_sequence_in_target (hK : K.val.IsOrdinal)
    (I b : GroundType V₁) (S cover : GroundType C)
    (hS : GraphFunction S.val I.val b.val)
    (hCover : GraphFunction cover.val K.val I.val)
    (coverSurj : ∀ i ∈ I.val, ∃ k ∈ K.val, ZFSet.pair k i ∈ cover.val) :
    S.val ∈ (V₁).ground := by
  have sub := lifted_ground_subset_prior (M:=M) AC hΩ hΩK hU
  let b₀ : GroundType C := ⟨b.val,sub b.property⟩
  obtain ⟨T,hT⟩ := ground_graphJoin C M K b₀ cover S false
  have codeT : ∀ z : ZFSet.{u}, z ∈ T.val ↔
      ∃ k ∈ K.val, ∃ y ∈ b.val, z = ZFSet.pair k y ∧
        ∃ i : ZFSet.{u}, ZFSet.pair k i ∈ cover.val ∧ ZFSet.pair i y ∈ S.val := by
    intro z
    simpa only [Bool.false_eq_true,ite_false] using hT z
  have funcT : GraphFunction T.val K.val b.val := by
    refine ⟨?_,?_,?_⟩
    · intro k hk
      obtain ⟨i,hi,hci⟩ := hCover.total k hk
      obtain ⟨y,hy,hsy⟩ := hS.total i hi
      exact ⟨y,hy,(codeT _).mpr ⟨k,hk,y,hy,rfl,i,hci,hsy⟩⟩
    · intro z hz
      obtain ⟨k,hk,y,hy,he,_,_,_⟩ := (codeT z).mp hz
      exact ⟨k,hk,y,hy,he⟩
    · intro k y z hy hz
      obtain ⟨k₁,_,v,_,e₁,i,hi,hv⟩ := (codeT _).mp hy
      obtain ⟨k₂,_,w,_,e₂,j,hj,hw⟩ := (codeT _).mp hz
      obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.mp e₁
      obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.mp e₂
      have e := hCover.single k i j hi hj
      exact hS.single i y z hv (e.symm ▸ hw)
  have hCoverM := prior_coded_bounded_sequence_in_target (M:=M) AC hΩ hΩK hU hK I K cover
    (fun _ h => h) hCover
  have hTM := prior_coded_bounded_sequence_in_target (M:=M) AC hΩ hΩK hU hK b K T
    (fun _ h => h) funcT
  let cover' : GroundType V₁ := ⟨cover.val,hCoverM⟩
  let T' : GroundType V₁ := ⟨T.val,hTM⟩
  obtain ⟨S',hS'⟩ := ground_graphJoin V₁ Z₁ I b cover' T' true
  have codeS' : ∀ z : ZFSet.{u}, z ∈ S'.val ↔
      ∃ i ∈ I.val, ∃ y ∈ b.val, z = ZFSet.pair i y ∧
        ∃ k : ZFSet.{u}, ZFSet.pair k i ∈ cover.val ∧ ZFSet.pair k y ∈ T.val := by
    intro z
    simpa only [ite_true] using hS' z
  have eq : S'.val = S.val := by
    ext z
    constructor
    · intro hz
      obtain ⟨i,_,y,_,rfl,k,hci,ht⟩ := (codeS' z).mp hz
      obtain ⟨k',_,y',_,he,j,hcj,hsy⟩ := (codeT _).mp ht
      obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.1 he
      have e := hCover.single k j i hcj hci
      exact e ▸ hsy
    · intro hz
      obtain ⟨i,hi,y,hy,rfl⟩ := hS.entries z hz
      obtain ⟨k,hk,hci⟩ := coverSurj i hi
      exact (codeS' _).mpr ⟨i,hi,y,hy,rfl,k,hci,
        (codeT _).mpr ⟨k,hk,y,hy,rfl,i,hci,hz⟩⟩
  exact eq ▸ S'.property

#print axioms ground_graphJoin
#print axioms prior_ordinal_in_target
#print axioms prior_coded_covered_sequence_in_target
end KYGroundModel.ActualPriorGroundCollapse
