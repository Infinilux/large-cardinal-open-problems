import KYPortableStageClub
import KYPortableStageTail
import KYSyntacticInaccessibleReflection
import KYPortableInaccessibleReflection

/-! The critical-point club argument and bounded reflection.  The
inaccessibility of the target critical point is a separate input. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableEaston
open InternalLos InternalZF InternalSeed
open KYGroundModel ZFSyntax GroundDischarge GroundHS GroundOrbit
open UltrapowerSentence (boundedEx)
open PriorEastonStages (clubAt inaccessibleAt mahloAt)
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 430000
universe u v
variable {A : Type u} {B : Type v} (R : A → A → Prop) (S : B → B → Prop)

def inaccessibleIn : Formula 2 := boundedEx 1 (inaccessibleAt 1 0)

theorem realize_inaccessibleIn {T : Type*} (r : T → T → Prop) (ω d : T) :
    realize r inaccessibleIn ![ω,d] ↔ ∃ a, r a d ∧ IsInaccessible r ω a := by
  simp only [inaccessibleIn,realize_model_boundedEx r]
  apply exists_congr
  intro a
  let ρ : Fin 3 → T := extend a ![ω,d]
  change r a d ∧ realize r (inaccessibleAt 1 0) ρ ↔
    r a d ∧ realize r (inaccessibleAt 0 1) ![ω,a]
  let pm : Fin 2 → Fin 3 := ![1,0]
  have code : relabel pm (inaccessibleAt 0 1) = inaccessibleAt 1 0 := rfl
  rw [← code,realize_relabel]
  have he : ρ ∘ pm = (![ω,a] : Fin 2 → T) := by funext i; fin_cases i <;> rfl
  rw [he]

theorem realize_mahlo_internal {T : Type*} (r : T → T → Prop) (ω k : T) :
    realize r (mahloAt 0 1) ![ω,k] ↔
    IsInaccessible r ω k ∧ ∀ d, ClosedUnbounded r d k → ∃ a, r a d ∧ IsInaccessible r ω a := by
  change IsInaccessible r ω k ∧
    realize r (Axioms.all (Axioms.imp (clubAt (0 : Fin 3) 2)
      (boundedEx 0 (inaccessibleAt 2 0)))) ![ω,k] ↔ _
  rw [Axioms.realize_all]
  apply and_congr_right
  intro _
  apply forall_congr'
  intro d
  rw [Axioms.realize_imp,realize_club r]
  apply imp_congr_right
  intro _
  let ρ : Fin 3 → T := extend d ![ω,k]
  let pm : Fin 2 → Fin 3 := ![1,0]
  have hc : relabel pm inaccessibleIn = boundedEx 0 (inaccessibleAt 2 0) := rfl
  change realize r (boundedEx 0 (inaccessibleAt 2 0)) ρ ↔ _
  rw [← hc,realize_relabel]
  have he : ρ ∘ pm = (![ω,d] : Fin 2 → T) := by funext i; fin_cases i <;> rfl
  rw [he,realize_inaccessibleIn]

/-- If literal κ is inaccessible in the genuine target, each ground club
meets the inaccessibles: the target image of the club contains κ. -/
theorem source_mahlo_of_literal_target (e : EndExtension S R)
    (j : A → B) (jElem : Elementary R S j)
    {ω K : A} {k : B} (hCut : e.map k=K) (move : S k (j K))
    (fix : ∀ x, R x K → e.map (j x)=x)
    (hLimit : Unbounded R K K) (hOld : IsInaccessible R ω K)
    (hNew : IsInaccessible S (j ω) k) :
    realize R (mahloAt (0 : Fin 2) 1) ![ω,K] := by
  apply (realize_mahlo_internal R ω K).2
  refine ⟨hOld,?_⟩
  intro d hd
  have hClub := (jElem (clubAt (0 : Fin 2) 1) ![d,K]).2
    ((realize_club R 0 1 ![d,K]).2 hd)
  have readClub : ClosedUnbounded S (j d) (j K) := by
    apply (realize_club S 0 1 ![j d,j K]).1
    have he : j ∘ (![d,K] : Fin 2 → A) = (![j d,j K] : Fin 2 → B) := by
      funext i
      fin_cases i <;> rfl
    exact he ▸ hClub
  have hAbove (x : B) (hx : S x k) : R (e.map x) K := hCut ▸ (e.mem_iff x k).2 hx
  have jmem (y : A) (hy : R y d) : S (j y) (j d) := by
    have hh := (jElem (.mem (0 : Fin 2) 1) ![y,d]).2 hy
    exact hh
  have original_between (x : B) (y : A) (hy : R y K)
      (hxy : R (e.map x) y) : S x (j y) ∧ S (j y) k := by
    constructor
    · apply (e.mem_iff x (j y)).1
      rw [fix y hy]
      exact hxy
    · apply (e.mem_iff (j y) k).1
      rw [fix y hy,hCut]
      exact hy
  have hCo : Unbounded S (j d) k := by
    intro x hx
    obtain ⟨y,hyd,hxy,hyK⟩ := hd.2.1 _ (hAbove x hx)
    exact ⟨j y,jmem y hyd,original_between x y hyK hxy⟩
  have hKlim : (∃ z, S z k) ∧ Unbounded S k k := by
    refine ⟨⟨j ω,hNew.1⟩,?_⟩
    intro x hx
    obtain ⟨y,hyK,hxy,_⟩ := hLimit _ (hAbove x hx)
    have h := original_between x y hyK hxy
    exact ⟨j y,h.2,h⟩
  have hkD : S k (j d) := readClub.2.2 k move ⟨hKlim,hCo⟩
  apply (realize_inaccessibleIn R ω d).1
  apply (jElem inaccessibleIn ![ω,d]).1
  have he : j ∘ (![ω,d] : Fin 2 → A) = (![j ω,j d] : Fin 2 → B) := by
    funext i
    fin_cases i <;> rfl
  rw [he]
  exact (realize_inaccessibleIn S (j ω) (j d)).2 ⟨k,hkD,hNew⟩

theorem EndExtension.club_map (e : EndExtension S R) {d a : B}
    (h : ClosedUnbounded S d a) : ClosedUnbounded R (e.map d) (e.map a) := by
  have transUnbounded (x y : B) (hh : Unbounded S x y) : Unbounded R (e.map x) (e.map y) := by
    intro a' ha'
    obtain ⟨a,ha,he⟩ := e.lift_member y a' ha'
    obtain ⟨b,hb,hab,hby⟩ := hh a ha
    exact ⟨e.map b,(e.mem_iff b x).2 hb,he ▸ (e.mem_iff a b).2 hab,(e.mem_iff b y).2 hby⟩
  refine ⟨?_,transUnbounded d a h.2.1,?_⟩
  · intro z hz
    obtain ⟨z₀,hz₀,he⟩ := e.lift_member d z hz
    exact he ▸ (e.mem_iff z₀ a).2 (h.1 z₀ hz₀)
  · intro γ hγ hh
    rcases hh with ⟨hlim,hco⟩
    obtain ⟨γ₀,hγ₀,eγ⟩ := e.lift_member a γ hγ
    have pull (a₀ b₀ : B) (h : Unbounded R (e.map a₀) (e.map b₀)) :
        Unbounded S a₀ b₀ := by
      intro x hx
      obtain ⟨y,hy,hxy,hyB⟩ := h _ ((e.mem_iff x b₀).2 hx)
      obtain ⟨y₀,hy₀,ey⟩ := e.lift_member a₀ y hy
      exact ⟨y₀,hy₀,(e.mem_iff x y₀).1 (ey.symm ▸ hxy),(e.mem_iff y₀ b₀).1 (ey.symm ▸ hyB)⟩
    have hlim' : (∃ z, S z γ₀) ∧ Unbounded S γ₀ γ₀ := by
      obtain ⟨z,hz⟩ := hlim.1
      obtain ⟨z₀,hz₀,_⟩ := e.lift_member γ₀ z (eγ.symm ▸ hz)
      exact ⟨⟨z₀,hz₀⟩, pull γ₀ γ₀ (eγ.symm ▸ hlim.2)⟩
    exact eγ ▸ (e.mem_iff γ₀ d).2 (h.2.2 γ₀ hγ₀ ⟨hlim',pull d γ₀ (eγ.symm ▸ hco)⟩)

#print axioms source_mahlo_of_literal_target
#print axioms EndExtension.club_map
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableEaston
