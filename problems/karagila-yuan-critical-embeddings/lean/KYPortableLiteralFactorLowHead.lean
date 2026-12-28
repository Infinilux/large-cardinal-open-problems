import KYPortableLiteralFactorEndCondition
import KYPortableLiteralFactorProduct

/-! Identifying the true low factor with the original forcing. The
original stage/cutoff graph is recovered below the critical point, and
regular-cut bounds use the lifted cut (including the seed cut κ). -/
namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableEaston

open InternalLos InternalZF KYGroundModel ZFSyntax GroundDischarge FiniteRowTransfer
open InternalSeed
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 1400000

universe u v
variable {A : Type u} {B : Type v} (R : A → A → Prop) (M : WModelOfZF R)
variable (S : B → B → Prop) (N : WModelOfZF S)
variable (J : B → A) (ele : Elementary S R J) (E : EndExtension R S)
local notation "ω₀" => InternalOmega.omega S N
local notation "zz₀" => InternalOmega.zero S N
local notation "z₁" => InternalOmega.succ S N zz₀
local notation "z₂" => InternalOmega.succ S N z₁
local notation "bits" => upair S N zz₀ z₁

theorem bits_mem_omega : S bits ω₀ := by
  have e : bits=z₂ := by
    apply ext S N
    intro b
    rw [mem_upair S N,InternalOmega.mem_succ S N,InternalOmega.mem_succ S N]
    exact ⟨fun h => h.elim (fun x => .inr (.inl x)) Or.inl,
      fun h => h.elim Or.inr (fun h => h.elim Or.inl (fun h => (InternalOmega.not_mem_zero S N b h).elim))⟩
  rw [e]
  exact (InternalOmega.omega_inductive S N).2 z₁
    ((InternalOmega.omega_inductive S N).2 zz₀ (InternalOmega.omega_inductive S N).1)

include M ele in
theorem ActualSource.image_low_conditions {D C Cuts κ : B} (T : ActualSource S N D C Cuts κ)
    {k P : A} (hk : E.map k=κ) (hP : E.map P=T.Q)
    (fix : ∀ x, S x κ → E.map (J x)=x)
    (fixHead : ∀ p, S p T.Q → E.map (J p)=p)
    (cutLift : ∀ δ, S δ Cuts → ∃ d, R d (J Cuts) ∧ E.map d=δ) :
    SidePool R M true k (J T.Q) P := by
  let read := ActualSource.low_image_parameters R M S N J ele E T fix
  have fixedΩ : E.map (J ω₀)=ω₀ := fix ω₀ T.geometry.omegaKappa
  have fixedBit : E.map (J bits)=bits :=
    fix bits (T.geometry.kappaInitial.1.1 bits ω₀ (bits_mem_omega S N) T.geometry.omegaKappa)
  have hJpool := image_literal_condition_pool R M S N J ele T.conditions
  intro p
  constructor
  · intro hp
    have hpS : S (E.map p) T.Q := hP ▸ (E.mem_iff _ _).2 hp
    have eq : J (E.map p)=p := E.map.injective (fixHead (E.map p) hpS)
    have hpJJ : R (J (E.map p)) (J T.Q) :=
      (E.mem_iff _ _).1 ((composite_literal_mem R S J ele E (E.map p) T.Q).2 hpS)
    have hpJ : R p (J T.Q) := eq ▸ hpJJ
    have hpR := (hJpool p).1 hpJ
    refine ⟨hpJ,fun w hw => ?_⟩
    obtain ⟨a,n,i,δ,b,rfl,_⟩ := hpR.valid w hw
    have hx : S (PortableCohen.tuple S N (E.map a) (E.map n) (E.map i) (E.map δ) (E.map b))
        (E.map p) :=
      end_tuple_value R M S N E a n i δ b ▸ (E.mem_iff _ _).2 hw
    obtain ⟨a',n',i',δ',b',e,ha,_⟩ := ((T.conditions _).1 hpS).valid _ hx
    have ea : E.map a=a' := (PortableCohen.tuple_inj S N e).1
    exact ⟨a,_,rfl,(E.mem_iff _ _).1 (hk.symm ▸ ea.symm ▸ T.geometry.below a' ha)⟩
  · rintro ⟨hp,lw⟩
    have pInner := (hJpool p).1 hp
    have pImage : Condition S N (E.map p) (E.map (J D)) ω₀ (E.map (J C)) bits (E.map (J Cuts)) := by
      simpa only [fixedΩ,fixedBit] using end_condition_map R M S N E pInner
    have low : SideOnly S N true κ (E.map p) := by
      intro w hw
      obtain ⟨x,hx,rfl⟩ := E.lift_member p w hw
      obtain ⟨a,y,rfl,ha⟩ := lw x hx
      exact ⟨E.map a,E.map y,E.pair_map R S M N a y,hk ▸ (E.mem_iff _ _).2 ha⟩
    have source : Condition S N (E.map p) D ω₀ C bits Cuts := by
      refine ⟨?_,pImage.single,?_,?_⟩
      · intro w hw
        obtain ⟨a,n,i,δ,b,rfl,ha,hn,hb,L,hL,hi,hδ⟩ := pImage.valid w hw
        have hA : S a κ := tuple_side S N low hw
        exact ⟨a,n,i,δ,b,rfl,(read a hA).1.1 ha,hn,hb,L,((read a hA).2 L).1 hL,hi,hδ⟩
      · intro δ hδ
        obtain ⟨d,hd,hdEq⟩ := cutLift δ hδ
        obtain ⟨β,hβ,hB⟩ := pImage.support δ (hdEq ▸ (E.mem_iff _ _).2 hd)
        exact ⟨β,hβ,fun a ha haδ hActive =>
          hB a ((read a (T.geometry.below a ha)).1.2 ha) haδ hActive⟩
      · intro a ha
        have hA := T.geometry.below a ha
        obtain ⟨L,F,J₀,β,hβ,hL,hF,hJ⟩ := pImage.small a ((read a hA).1.2 ha)
        exact ⟨L,F,J₀,β,hβ,((read a hA).2 L).1 hL,hF,hJ⟩
    exact (E.mem_iff _ _).1 (hP.symm ▸ (T.conditions _).2 source)

#print axioms ActualSource.image_low_conditions
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableEaston
