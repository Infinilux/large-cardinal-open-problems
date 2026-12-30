import KYSyntacticLiteralEastonConditions

/-! The original §§3.1–3.2 forcing uses Add(α,α) at each active α,
not the α⁺-wide, countably blocked forcing used for Q4.2. The old tuple
codec is reused with a single literal padding coordinate. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableEaston.Original

open InternalLos InternalZF
open KYGroundModel ZFSyntax FiniteRowTransfer GroundHS GroundDischarge
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 850000
noncomputable section
universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)
local notation "z₀" => InternalOmega.zero R M
local notation "z₁" => InternalOmega.succ R M z₀
local notation "Bit" => upair R M z₀ z₁
local notation "entry" => PortableCohen.tuple R M

def WidthIdentity (D L : A) : Prop :=
  ∀ a b, Edge R L a b ↔ R a D ∧ b = a

def identityPairF : Formula 1 := .ex (pairAt 1 0 0)

include M in
theorem exists_width_identity (D : A) : ∃ L, WidthIdentity R D L ∧ GraphOn R D L := by
  let ψ : Def R (fun z => realize R identityPairF (extend z Fin.elim0)) :=
    ⟨0,identityPairF,Fin.elim0,fun _ => Iff.rfl⟩
  let L := sep R M (product R M D D) ψ
  have hL (z : A) : R z L ↔ ∃ a, R a D ∧ z = pair R M a a := by
    rw [mem_sep R M]
    have identity (z : A) : realize R identityPairF (extend z Fin.elim0) ↔
        ∃ a, z = pair R M a a := by
      simp only [identityPairF,realize,realize_pairAt_any R M]
      rfl
    rw [identity]
    constructor
    · rintro ⟨hp,a,rfl⟩
      exact ⟨a,((pair_mem_product R M _ _ _ _).1 hp).1,rfl⟩
    · rintro ⟨a,ha,rfl⟩
      exact ⟨(pair_mem_product R M _ _ _ _).2 ⟨ha,ha⟩,a,rfl⟩
  have edges (a b : A) : Edge R L a b ↔ R a D ∧ b = a := by
    constructor
    · rintro ⟨p,hp,h⟩
      obtain ⟨c,hc,hpc⟩ := (hL p).1 hp
      have e := (PortableCheck.nativePair_iff_pair R M p a b).1 h
      obtain ⟨ha,hb⟩ := pair_inj R M (e.symm.trans hpc)
      exact ⟨ha.symm ▸ hc,hb.trans ha.symm⟩
    · rintro ⟨ha,e⟩
      subst b
      exact ⟨pair R M a a,(hL _).2 ⟨a,ha,rfl⟩,
        (PortableCheck.nativePair_iff_pair R M _ _ _).2 rfl⟩
  refine ⟨L,edges,⟨?_,?_,?_⟩⟩
  · intro p hp
    obtain ⟨a,ha,e⟩ := (hL p).1 hp
    exact ⟨a,a,ha,(PortableCheck.nativePair_iff_pair R M _ _ _).2 e⟩
  · intro a ha
    exact ⟨a,(edges a a).2 ⟨ha,rfl⟩⟩
  · intro a b c hb hc
    exact ((edges a b).1 hb).2.trans ((edges a c).1 hc).2.symm

def AddEastonCondition (p D Cuts : A) : Prop :=
  (∀ z, R z p → ∃ a i δ b, z = entry a z₀ i δ b ∧
    R a D ∧ R i a ∧ R δ a ∧ R b Bit) ∧
  (∀ a i δ b b', R (entry a z₀ i δ b) p → R (entry a z₀ i δ b') p → b = b') ∧
  Bounded R M p D Cuts ∧
  (∀ a, R a D → ∃ E J β, R β a ∧ CoordinateSlice R M p a E ∧ CodedInjection R M E β J)

theorem condition_iff_add (p D L Cuts : A) (width : WidthIdentity R D L) :
    Condition R M p D (single R M z₀) L Bit Cuts ↔ AddEastonCondition R M p D Cuts := by
  constructor
  · intro h
    refine ⟨?_,?_,h.support,?_⟩
    · intro z hz
      obtain ⟨a,n,i,δ,b,e,ha,hn,hb,bound,hL,hi,hδ⟩ := h.valid z hz
      have en := (mem_single R M _ _).1 hn
      have el := ((width a bound).1 hL).2
      exact ⟨a,i,δ,b,en ▸ e,ha,el ▸ hi,el ▸ hδ,hb⟩
    · intro a i δ b b' h₁ h₂
      exact h.single a z₀ i δ b b' h₁ h₂
    · intro a ha
      obtain ⟨bound,E,J,β,hβ,hL,hE,hJ⟩ := h.small a ha
      exact ⟨E,J,β,((width a bound).1 hL).2 ▸ hβ,hE,hJ⟩
  · rintro ⟨valid,single',support,small⟩
    refine ⟨?_,?_,support,?_⟩
    · intro z hz
      obtain ⟨a,i,δ,b,e,ha,hi,hδ,hb⟩ := valid z hz
      exact ⟨a,z₀,i,δ,b,e,ha,(mem_single R M _ _).2 rfl,hb,a,(width a a).2 ⟨ha,rfl⟩,hi,hδ⟩
    · intro a n i δ b b' h₁ h₂
      obtain ⟨a',i',δ',b₀,he,_,_,_,_⟩ := valid _ h₁
      have hp := (pair_inj R M he).2
      have en := (pair_inj R M hp).1
      subst n
      exact single' a i δ b b' h₁ h₂
    · intro a ha
      obtain ⟨E,J,β,hβ,hE,hJ⟩ := small a ha
      exact ⟨a,E,J,β,hβ,(width a a).2 ⟨ha,rfl⟩,hE,hJ⟩

theorem exists_original_condition_pool (D Cuts : A) :
    ∃ Q L, WidthIdentity R D L ∧ GraphOn R D L ∧
      ∀ p, R p Q ↔ AddEastonCondition R M p D Cuts := by
  obtain ⟨L,width,hL⟩ := exists_width_identity R M D
  obtain ⟨Q,hQ⟩ := exists_pool R M D (single R M z₀) L Bit Cuts
  exact ⟨Q,L,width,hL,fun p => (hQ p).trans (condition_iff_add R M p D L Cuts width)⟩

#print axioms exists_original_condition_pool
end
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableEaston.Original
