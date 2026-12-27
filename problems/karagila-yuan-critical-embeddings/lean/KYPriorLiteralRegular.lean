import KYPriorCriticalAbsence

set_option maxHeartbeats 1000000
set_option Elab.async false

namespace KYGroundModel.PriorEastonTransport
open GroundDischarge GroundHS GroundOrbit
open KYGroundModel.UltrapowerSentence (NormalOn)
open KYGroundModel.PriorGroundUltrapower
open KYGroundModel.ActualPriorGroundCollapse
open KYGroundModel.PriorEastonStages
open KYGroundModel.CriticalSentenceParts (GraphFunction)
open scoped Classical
universe u
variable {P Q : Type u} {C : CodedGround P} {D : CodedGround Q}

theorem bij_absolute {F A B : GroundType C} {F' A' B' : GroundType D}
    (eF : F.val = F'.val) (eA : A.val = A'.val) (eB : B.val = B'.val) :
    Bij C F A B → Bij D F' A' B' := by
  intro h
  refine ⟨by simpa only [eF,eA,eB] using h.fn,?_ ,?_⟩
  · intro y hy
    have hy' : y.val ∈ B.val := eB.symm ▸ hy
    let z : GroundType C := ⟨y.val,C.transitive hy' B.property⟩
    obtain ⟨x,hx,he⟩ := h.onto z hy'
    have hx' : x.val ∈ A'.val := eA ▸ hx
    exact ⟨⟨x.val,D.transitive hx' A'.property⟩,hx',eF ▸ he⟩
  · intro x hx y hy z hz hxy
    have hx' : x.val ∈ A.val := eA.symm ▸ hx
    have hy' : y.val ∈ A.val := eA.symm ▸ hy
    have hz' : z.val ∈ B.val := eB.symm ▸ hz
    let x' : GroundType C := ⟨x.val,C.transitive hx' A.property⟩
    let y' : GroundType C := ⟨y.val,C.transitive hy' A.property⟩
    let z' : GroundType C := ⟨z.val,C.transitive hz' B.property⟩
    have he : x'.val = y'.val := congrArg Subtype.val
      (h.one x' hx' y' hy' z' hz' (eF.symm ▸ hxy))
    exact Subtype.ext he

theorem cofinal_absolute {F A B : GroundType C} {F' A' B' : GroundType D}
    (eF : F.val = F'.val) (eA : A.val = A'.val) (eB : B.val = B'.val) :
    CofinalGraph C F A B → CofinalGraph D F' A' B' := by
  intro h z hz
  have hz' : z.val ∈ B.val := eB.symm ▸ hz
  let q : GroundType C := ⟨z.val,C.transitive hz' B.property⟩
  obtain ⟨x,y,hx,hy,he,hco⟩ := h q hz'
  have hx' : x.val ∈ A'.val := eA ▸ hx
  have hy' : y.val ∈ B'.val := eB ▸ hy
  let x' : GroundType D := ⟨x.val,D.transitive hx' A'.property⟩
  let y' : GroundType D := ⟨y.val,D.transitive hy' B'.property⟩
  refine ⟨x',y',hx',hy',eF ▸ he,?_⟩
  rcases hco with h|h
  · exact .inl h
  · have he' : q.val = y.val := congrArg Subtype.val h
    exact .inr (Subtype.ext he')

variable (M : GroundModelZF C)
variable {K Ω U : GroundType C}
variable (AC : GroundWellOrdering C) (hΩ : Ω.val = KYFinalRank.ωSet)
variable (hΩK : Ω.val ∈ K.val) (hU : NormalOn C K U)

local notation "V₁" => liftedGround M AC hΩ hΩK hU
local notation "J" => j M AC hΩ hΩK hU

def groundProduct (A B : GroundType C) : GroundType C :=
  ⟨ZFSet.prod A.val B.val,prod_ground C M A.property B.property⟩

theorem j_pointwise_product (A B : GroundType C)
    (hA : ∀ a : GroundType C, a.val ∈ A.val → (J a).val = a.val)
    (hB : ∀ b : GroundType C, b.val ∈ B.val → (J b).val = b.val)
    (z : GroundType C) (hz : z.val ∈ (groundProduct M A B).val) : (J z).val = z.val := by
  obtain ⟨a,ha,b,hb,he⟩ := ZFSet.mem_prod.1 hz
  let a' : GroundType C := ⟨a,C.transitive ha A.property⟩
  let b' : GroundType C := ⟨b,C.transitive hb B.property⟩
  exact (j_pair_value M AC hΩ hΩK hU z a' b' he).trans (by
    rw [hA a' ha,hB b' hb]
    exact he.symm)

theorem prior_code_of_target_graph (A B : GroundType C)
    (hA : ∀ a : GroundType C, a.val ∈ A.val → (J a).val = a.val)
    (hB : ∀ b : GroundType C, b.val ∈ B.val → (J b).val = b.val)
    (F : GroundType V₁) (hF : GraphFunction F.val A.val B.val) :
    F.val ∈ C.ground := by
  refine target_subset_ground_of_pointwise_fixed M AC hΩ hΩK hU (groundProduct M A B) F
    (fun z hz => ?_) (j_pointwise_product M AC hΩ hΩK hU A B hA hB)
  exact ZFSet.mem_prod.2 (hF.entries z hz)

theorem prior_code_of_target_index_graph (hK : K.val.IsOrdinal)
    (A B : GroundType C) (hA : A.val ⊆ K.val) (hB : B.val ⊆ K.val)
    (F : GroundType V₁) (hF : GraphFunction F.val A.val B.val) : F.val ∈ C.ground :=
  prior_code_of_target_graph M AC hΩ hΩK hU A B
    (fun a ha => relativeJ_fixes_below AC hΩ hΩK hU hK a (hA ha))
    (fun b hb => relativeJ_fixes_below AC hΩ hΩK hU hK b (hB hb)) F hF

/-- Literal κ stays regular in the target because any putative target
cofinal sequence (or cardinal collapse) below κ is already an actual
prior ground graph. No apparent rank or ambient cardinality is used. -/
theorem literalIndex_regular (hK : Regular C K) :
    Regular (V₁) (literalIndexInTarget M AC hΩ hΩK hU hK.1.1) := by
  let κt := literalIndexInTarget M AC hΩ hΩK hU hK.1.1
  have hOrd := hK.1.1
  refine ⟨⟨hOrd,?_⟩,?_⟩
  · rintro α ha ⟨F,hF⟩
    let a : GroundType C := ⟨α.val,C.transitive ha K.property⟩
    have hfg : F.val ∈ C.ground := prior_code_of_target_index_graph M AC hΩ hΩK hU hOrd
      a K (fun _ hz => hOrd.isTransitive.mem_trans hz ha) (fun _ hz => hz) F hF.fn
    let f : GroundType C := ⟨F.val,hfg⟩
    exact hK.1.2 a ha ⟨f,bij_absolute (F:=F) (A:=α) (B:=κt) (F':=f) (A':=a) (B':=K)
      rfl rfl rfl hF⟩
  · rintro α ha ⟨F,hF,hC⟩
    let a : GroundType C := ⟨α.val,C.transitive ha K.property⟩
    have hfg : F.val ∈ C.ground := prior_code_of_target_index_graph M AC hΩ hΩK hU hOrd
      a K (fun _ hz => hOrd.isTransitive.mem_trans hz ha) (fun _ hz => hz) F hF
    let f : GroundType C := ⟨F.val,hfg⟩
    exact hK.2 a ha ⟨f,hF,cofinal_absolute (F:=F) (A:=α) (B:=κt) (F':=f) (A':=a) (B':=K)
      rfl rfl rfl hC⟩

#print axioms prior_code_of_target_graph
#print axioms literalIndex_regular

end KYGroundModel.PriorEastonTransport
