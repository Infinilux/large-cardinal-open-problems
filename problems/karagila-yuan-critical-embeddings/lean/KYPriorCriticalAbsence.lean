import KYPriorTargetTraces
import KYPriorEastonAssembly

set_option maxHeartbeats 1000000
set_option Elab.async false

namespace KYGroundModel.PriorEastonTransport
open GroundDischarge GroundHS GroundOrbit
open KaragilaYuan.InternalLos
open KYGroundModel.UltrapowerSentence (NormalOn)
open KYGroundModel.PriorGroundUltrapower
open KYGroundModel.ActualPriorGroundCollapse
open KYGroundModel.PriorEastonStages
open KYGroundModel.PriorEastonAssembly (StageData)
open KYGroundModel.CriticalSentenceParts (ordinalAt realize_ordinalAt)
open scoped Classical
universe u
variable {P Q : Type u} {C : CodedGround P} {D : CodedGround Q}

theorem unbounded_absolute {s b : GroundType C} {s' b' : GroundType D}
    (es : s.val = s'.val) (eb : b.val = b'.val) :
    UnboundedIn C s b → UnboundedIn D s' b' := by
  intro h x hx
  have hx' : x.val ∈ b.val := eb.symm ▸ hx
  let a : GroundType C := ⟨x.val,C.transitive hx' b.property⟩
  obtain ⟨y,hy,hxy,hyb⟩ := h a hx'
  have hys : y.val ∈ s'.val := es ▸ hy
  exact ⟨⟨y.val,D.transitive hys s'.property⟩,hys,hxy,eb ▸ hyb⟩

theorem limit_absolute {b : GroundType C} {b' : GroundType D} (eb : b.val = b'.val) :
    Limit C b → Limit D b' :=
  fun h => ⟨eb ▸ h.1,unbounded_absolute eb eb h.2⟩

theorem club_absolute {s b : GroundType C} {s' b' : GroundType D}
    (es : s.val = s'.val) (eb : b.val = b'.val) :
    Club C s b → Club D s' b' := by
  rintro ⟨hsub,hu,hclosed⟩
  refine ⟨by simpa only [es,eb] using hsub,unbounded_absolute es eb hu,?_⟩
  intro γ hγ hlim
  have hγ' : γ.val ∈ b.val := eb.symm ▸ hγ
  let a : GroundType C := ⟨γ.val,C.transitive hγ' b.property⟩
  have hh : a.val ∈ s.val := hclosed a hγ'
    ⟨limit_absolute (b:=γ) (b':=a) rfl hlim.1,
      unbounded_absolute (b:=γ) (b':=a) es.symm rfl hlim.2⟩
  exact es ▸ hh

variable (M : GroundModelZF C)
variable {K Ω U : GroundType C}
variable (AC : GroundWellOrdering C) (hΩ : Ω.val = KYFinalRank.ωSet)
variable (hΩK : Ω.val ∈ K.val) (hU : NormalOn C K U)

local notation "V₁" => liftedGround M AC hΩ hΩK hU
local notation "Z₁" => liftedZF M AC hΩ hΩK hU
local notation "J" => j M AC hΩ hΩK hU

def literalIndexInTarget (hK : K.val.IsOrdinal) : GroundType V₁ :=
  ⟨K.val,literal_index_in_target (M:=M) AC hΩ hΩK hU hK⟩

theorem j_index_ordinal (hK : K.val.IsOrdinal) : (J K).val.IsOrdinal :=
  (realize_ordinalAt V₁ (0 : Fin 1) (fun _ => J K)).1
    ((j_elementary M AC hΩ hΩK hU (ordinalAt (0 : Fin 1)) (fun _ => K)).2
      ((realize_ordinalAt C (0 : Fin 1) (fun _ => K)).2 hK))

theorem j_index_subset_trace (hK : K.val.IsOrdinal)
    (A : GroundType C) (hA : A.val ⊆ K.val) :
    ZFSet.sep (fun a => a ∈ K.val) (J A).val = A.val := by
  ext z
  rw [ZFSet.mem_sep]
  constructor
  · rintro ⟨hja,hzk⟩
    let a : GroundType C := ⟨z,C.transitive hzk K.property⟩
    have hfix : (J a).val = z := relativeJ_fixes_below AC hΩ hΩK hU hK a hzk
    exact (j_mem_j M AC hΩ hΩK hU a A).1 (hfix.symm ▸ hja)
  · intro hz
    have hzk := hA hz
    let a : GroundType C := ⟨z,C.transitive hzk K.property⟩
    have hfix : (J a).val = z := relativeJ_fixes_below AC hΩ hΩK hU hK a hzk
    exact ⟨hfix ▸ (j_mem_j M AC hΩ hΩK hU a A).2 hz,hzk⟩

include M AC hΩ hΩK hU in
/-- Every actual prior κ-club contains the literal critical ordinal in
its transported image. This proves measure-one by the actual [id] test. -/
theorem prior_club_large (hK : K.val.IsOrdinal) (S : GroundType C)
    (hS : Club C S K) : S.val ∈ U.val := by
  let κt := literalIndexInTarget M AC hΩ hΩK hU hK
  let φ := clubAt (0 : Fin 2) 1
  have ht := (j_elementary M AC hΩ hΩK hU φ (vec2 S K)).2
    ((realize_clubAt C 0 1 (vec2 S K)).2 hS)
  have hClub := (realize_clubAt V₁ 0 1 (fun i => J (vec2 S K i))).1 ht
  have hUnbounded : UnboundedIn (V₁) (J S) κt := by
    intro x hx
    let a : GroundType C := ⟨x.val,C.transitive hx K.property⟩
    obtain ⟨b,hb,hab,hbK⟩ := hS.2.1 a hx
    have he : (J b).val = b.val := relativeJ_fixes_below AC hΩ hΩK hU hK b hbK
    exact ⟨J b,(j_mem_j M AC hΩ hΩK hU b S).2 hb,
      he.symm ▸ hab,he.symm ▸ hbK⟩
  have hκLim : Limit (V₁) κt := by
    refine ⟨fun e => ZFSet.notMem_empty Ω.val (e ▸ hΩK),?_⟩
    intro x hx
    obtain ⟨b,_,hxb,hb⟩ := hUnbounded x hx
    exact ⟨b,hb,hxb,hb⟩
  have hκJ : κt.val ∈ (J K).val := literal_index_in_j_image AC hΩ hΩK hU hK
  exact (seed_mem_image_iff_large M AC hΩ hΩK hU hK S hS.1).1
    (hClub.2.2 κt hκJ ⟨hκLim,hUnbounded⟩)

/-- The literal critical ordinal is not an active stage in the actual
prior-relative transported forcing. A putative κ in j(A) gives
inaccessibility at κ in the target. Every actual target κ-club is a
prior club by the actual trace theorem; intersecting its measure-one
set with A yields a still-inaccessible fixed ordinal in that club. -/
theorem literal_critical_stage_absent (hK : K.val.IsOrdinal)
    (A L R : GroundType C) (hS : StageData C Ω K A L R) :
    K.val ∉ (J A).val := by
  let κt := literalIndexInTarget M AC hΩ hΩK hU hK
  intro h
  have H := PriorEastonAssembly.stage_data_transfer C M AC hΩ hΩK hU A L R hS
  obtain ⟨_,hInacc,hNotMahlo⟩ := (H.active κt).1 h
  have hAK : A.val ⊆ K.val := fun z hz => ((hS.active ⟨z,C.transitive hz A.property⟩).1 hz).1
  have hAU : A.val ∈ U.val := (seed_mem_image_iff_large M AC hΩ hΩK hU hK A hAK).1 h
  apply hNotMahlo
  refine ⟨hInacc,?_⟩
  intro S hS'
  let S₀ : GroundType C := ⟨S.val,target_subset_index_in_prior M AC hΩ hΩK hU hK S hS'.1⟩
  have hS₀ : Club C S₀ K := club_absolute (s:=S) (b:=κt) (s':=S₀) (b':=K) rfl rfl hS'
  have hSU : S₀.val ∈ U.val := prior_club_large M AC hΩ hΩK hU hK S₀ hS₀
  obtain ⟨I,hI,hIR⟩ := hU.inter A hAU S₀ hSU
  obtain ⟨z,hz⟩ : ∃ z, z ∈ I.val := by
    by_contra he
    exact (hU.proper.2 I hI).2 ((ZFSet.eq_empty _).2 fun z hz => he ⟨z,hz⟩)
  let a : GroundType C := ⟨z,C.transitive hz I.property⟩
  obtain ⟨haK,haA,haS⟩ := (hIR a).1 hz
  have haInacc := ((hS.active a).1 haA).2.1
  have t := (j_elementary M AC hΩ hΩK hU (inaccessibleAt 0 1) (vec2 Ω a)).2
    ((realize_inaccessibleAt C (M:=M) 0 1 (vec2 Ω a)).2 haInacc)
  have he : (J a).val = a.val := relativeJ_fixes_below AC hΩ hΩK hU hK a haK
  exact ⟨J a,he.symm ▸ haS,
    (realize_inaccessibleAt V₁ (M:=Z₁) 0 1 (fun i => J (vec2 Ω a i))).1 t⟩

theorem literal_active_slice (hK : K.val.IsOrdinal)
    (A L R : GroundType C) (hS : StageData C Ω K A L R) :
    (J A).val = A.val ∪ ZFSet.sep (fun x => K.val ∈ x) (J A).val := by
  have hAK : A.val ⊆ K.val := fun z hz => ((hS.active ⟨z,C.transitive hz A.property⟩).1 hz).1
  have he := j_index_subset_trace M AC hΩ hΩK hU hK A hAK
  have hNo := literal_critical_stage_absent M AC hΩ hΩK hU hK A L R hS
  have H := PriorEastonAssembly.stage_data_transfer C M AC hΩ hΩK hU A L R hS
  ext z
  rw [ZFSet.mem_union]
  constructor
  · intro hz
    let a : GroundType V₁ := ⟨z,(V₁).transitive hz (J A).property⟩
    have hzOrd := (j_index_ordinal M AC hΩ hΩK hU hK).mem ((H.active a).1 hz).1
    rcases ZFSet.IsOrdinal.mem_trichotomous hzOrd hK with hlo | heq | hhi
    · exact .inl (he ▸ ZFSet.mem_sep.2 ⟨hz,hlo⟩)
    · exact (hNo (heq ▸ hz)).elim
    · exact .inr (ZFSet.mem_sep.2 ⟨hz,hhi⟩)
  · rintro (hz|hz)
    · exact (ZFSet.mem_sep.1 (he.symm ▸ hz)).1
    · exact (ZFSet.mem_sep.1 hz).1

#print axioms literal_critical_stage_absent
#print axioms literal_active_slice

end KYGroundModel.PriorEastonTransport
