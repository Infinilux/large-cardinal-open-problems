import KYPriorCollapseTransfer
import KYPriorOrdinalShift

set_option maxHeartbeats 850000
set_option Elab.async false

/-! Pure membership preservation of the same normal measure. Given
no new literal subsets of K in the actual extension, the source-owned
product injection recovers every relevant family and regressive graph,
so completeness/normality need no additional closure assumption. -/
namespace KYGroundModel.PriorCollapseTransfer
open KYForcingNames GroundDischarge GroundHS
open KYGroundModel.UltrapowerSentence (NormalOn)
open KYGroundModel.PriorInternalInjection
open KYGroundModel.CriticalSentenceParts (GraphFunction)
universe u
variable {P P' : Type u} {C : CodedGround P} {E : CodedGround P'}
variable (M : GroundModelZF C) (N : GroundModelZF E)
variable (sub : C.ground⊆E.ground)
local notation "T" => GroundType C
local notation "v" => includeGround sub

include N in
theorem normalOn_of_same_power {K U Sq : T}
    (hK : K.val.IsOrdinal) (hSq : Injection C Sq (Product M K K) K)
    (samePower : ∀ s : GroundType E, s.val⊆K.val → s.val∈C.ground)
    (μ : NormalOn C K U) : NormalOn E (v K) (v U) := by
  have ownU (s : GroundType E) (hs : s.val∈U.val) : s.val∈C.ground :=
    C.transitive hs U.property
  have smallU (s : GroundType E) (hs : s.val∈U.val) : s.val⊆K.val :=
    (μ.proper.2 ⟨s.val,ownU s hs⟩ hs).1
  refine ⟨⟨μ.proper.1,fun s hs => μ.proper.2 ⟨s.val,ownU s hs⟩ hs⟩,?_,?_,?_,?_,?_,?_⟩
  · intro s hs t ht
    exact μ.upward ⟨s.val,ownU s hs⟩ hs ⟨t.val,samePower t ht.1⟩ ht
  · intro s hs t ht
    let s₀ : T := ⟨s.val,ownU s hs⟩
    let t₀ : T := ⟨t.val,ownU t ht⟩
    obtain ⟨w,hw,hDef⟩ := μ.inter s₀ hs t₀ ht
    refine ⟨v w,hw,fun i => ?_⟩
    have go (hi : i.val∈K.val) := hDef ⟨i.val,C.transitive hi K.property⟩
    constructor
    · intro h
      exact (go ((μ.proper.2 w hw).1 h)).1 h
    · intro h
      exact (go h.1).2 h
  · intro s hs
    let s₀ : T := ⟨s.val,samePower s hs⟩
    rcases μ.ultra s₀ hs with hu|⟨t,ht,hDef⟩
    · exact Or.inl hu
    · refine Or.inr ⟨v t,ht,fun i => ?_⟩
      have go (hi : i.val∈K.val) := hDef ⟨i.val,C.transitive hi K.property⟩
      exact ⟨fun h => (go ((μ.proper.2 t ht).1 h)).1 h,fun h => (go h.1).2 h⟩
  · intro j hj
    let j₀ : T := ⟨j.val,C.transitive hj K.property⟩
    obtain ⟨s,hs,hDef⟩ := μ.nonprincipal j₀ hj
    refine ⟨v s,hs,fun i => ?_⟩
    have go (hi : i.val∈K.val) := hDef ⟨i.val,C.transitive hi K.property⟩
    constructor
    · intro h
      obtain ⟨hi,hne⟩ := (go ((μ.proper.2 s hs).1 h)).1 h
      exact ⟨hi,fun e => hne (Subtype.ext (congrArg (fun x : GroundType E => x.val) e))⟩
    · rintro ⟨hi,hne⟩
      exact (go hi).2 ⟨hi,fun e => hne (Subtype.ext (congrArg (fun x : T => x.val) e))⟩
  · intro α hα f hf
    let α₀ : T := ⟨α.val,C.transitive hα K.property⟩
    obtain ⟨I,hI⟩ := identity_injection C M U
    obtain ⟨g,hg⟩ := short_graph_owned M N sub (K:=K) (A:=α₀)
      (fun _ hx => hK.isTransitive.mem_trans hx hα) samePower hSq hI
      (fun s hs => (μ.proper.2 s hs).1) f hf
    have hfg : GraphFunction g.val α₀.val U.val := hg.symm ▸ hf
    obtain ⟨s,hs,hDef⟩ := μ.complete α₀ hα g hfg
    refine ⟨v s,hs,fun i => ?_⟩
    constructor
    · intro hi
      have hiK := (μ.proper.2 s hs).1 hi
      let i₀ : T := ⟨i.val,C.transitive hiK K.property⟩
      have H := (hDef i₀).1 hi
      refine ⟨hiK,fun j hj t he => ?_⟩
      obtain ⟨a,_,w,hw,eq⟩ := hf.entries _ he
      have ht : t.val∈U.val := (ZFSet.pair_inj.1 eq).2.symm ▸ hw
      let j₀ : T := ⟨j.val,C.transitive hj α₀.property⟩
      let t₀ : T := ⟨t.val,C.transitive ht U.property⟩
      exact H.2 j₀ hj t₀ (hg.symm ▸ he)
    · rintro ⟨hi,h⟩
      let i₀ : T := ⟨i.val,C.transitive hi K.property⟩
      exact (hDef i₀).2 ⟨hi,fun j hj t he => h (v j) hj (v t) (hg ▸ he)⟩
  · intro f hf s hs hReg
    let s₀ : T := ⟨s.val,ownU s hs⟩
    obtain ⟨I,hI⟩ := identity_injection C M K
    obtain ⟨g,hg⟩ := short_graph_owned M N sub (K:=K) (A:=K)
      (fun _ hx => hx) samePower hSq hI
      (fun _ hs => fun _ hx => hK.isTransitive.mem_trans hx hs) f hf
    have hfg : GraphFunction g.val K.val K.val := hg.symm ▸ hf
    obtain ⟨y,hy,t,ht,hDef⟩ := μ.normal g hfg s₀ hs
      (fun i hi x he => hReg (v i) hi (v x) (hg ▸ he))
    refine ⟨v y,hy,v t,ht,fun i => ?_⟩
    have go (hi : i.val∈K.val) := hDef ⟨i.val,C.transitive hi K.property⟩
    constructor
    · intro hi
      have h := (go ((μ.proper.2 t ht).1 hi)).1 hi
      exact ⟨h.1,hg ▸ h.2⟩
    · rintro ⟨hi,he⟩
      exact (go hi).2 ⟨hi,hg.symm ▸ he⟩

#print axioms normalOn_of_same_power

end KYGroundModel.PriorCollapseTransfer
