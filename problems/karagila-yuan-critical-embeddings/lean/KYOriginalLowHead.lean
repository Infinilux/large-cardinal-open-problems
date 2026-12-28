import KYOriginalEastonAction
import KYPortableSameHeadFixedConditions
import KYPortableActualLiteralFactor

/-! Literal old head of the ordinary Add(α,α) factor. Its size and pointwise
fixation use only bounded old tuples; no condition is assumed fixed. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableEaston.Original

open InternalLos InternalZF InternalSeed KYGroundModel ZFSyntax GroundDischarge GroundHS FiniteRowTransfer
open PortableCohen (tuple)
open PortableTail
open scoped Classical
attribute [local instance] memOrder
set_option Elab.async false
set_option maxHeartbeats 1800000
noncomputable section
universe u v
variable {A : Type u} {B : Type v}
variable (R : A → A → Prop) (M : WModelOfZF R)

theorem OriginalAction.condition_tupleBound {D Cuts κ p : A} (X : OriginalAction R M D Cuts)
    (hκ : CodedOrdinal R κ) (κCut : R κ Cuts) (below : sub R D κ)
    (cofinal : ∀ b, R b κ → ∃ a, R a D ∧ R b a)
    (active : ∀ a, R a D → R (InternalOmega.omega R M) a)
    (hp : R p X.Q) : ∃ β, R β κ ∧ TupleBound R M p β := by
  have pc := ((X.pool R M) p).1 hp
  obtain ⟨s,hsκ,hS⟩ := pc.support κ κCut
  obtain ⟨β,hβD,hsβ⟩ := cofinal s hsκ
  have hβκ := below β hβD
  have βOrd := CodedOrdinal.member R M hκ hβκ
  let z := InternalOmega.zero R M
  let o := InternalOmega.succ R M z
  let ω := InternalOmega.omega R M
  have hbΩ (b : A) (hb : R b (upair R M z o)) : R b ω := by
    rcases (mem_upair R M z o b).1 hb with e|e
    · exact e.symm ▸ (InternalOmega.omega_inductive R M).1
    · exact e.symm ▸ (InternalOmega.omega_inductive R M).2 _ (InternalOmega.omega_inductive R M).1
  refine ⟨β,hβκ,fun x hx => ?_⟩
  obtain ⟨a,n,i,δ,b,ex,haD,hn,hbit,L,hL,hi,hδ⟩ := pc.valid x hx
  have hAct : Active R M p a := ⟨_,ex ▸ hx⟩
  have haβ := (hS a haD (below a haD) hAct).elim
    (fun h => βOrd.1 a s h hsβ) (fun e => e.symm ▸ hsβ)
  have eL := ((X.width a L).1 hL).2
  have hn' : n=z := (mem_single R M z n).1 hn
  exact ⟨a,n,i,δ,b,haβ,
    hn'.symm ▸ βOrd.1 z ω (InternalOmega.omega_inductive R M).1 (active β hβD),
    βOrd.1 i a (eL ▸ hi) haβ,βOrd.1 δ a (eL ▸ hδ) haβ,βOrd.1 b ω (hbΩ b hbit) (active β hβD),ex⟩

variable (S : B → B → Prop) (N : WModelOfZF S)
variable (J : B → A) (ele : Elementary S R J) (E : EndExtension R S)

include M ele in
theorem OriginalAction.ground_image_fixes_conditions {D Cuts κ : B} (X : OriginalAction S N D Cuts)
    (hκ : CodedOrdinal S κ) (κCut : S κ Cuts) (below : sub S D κ)
    (cofinal : ∀ b, S b κ → ∃ a, S a D ∧ S b a)
    (active : ∀ a, S a D → S (InternalOmega.omega S N) a)
    (fix : ∀ b, S b κ → E.map (J b)=b) :
    ∀ p, S p X.Q → E.map (J p)=p := by
  intro p hp
  obtain ⟨β,hβ,hP⟩ := X.condition_tupleBound S N hκ κCut below cofinal active hp
  exact composite_fixes_bounded_tuple_set R M S N E J ele hP (fix β hβ)
    (fun x hx => fix x (hκ.1 x β hx hβ))

def widthIdentityAt {n} (D C : Fin n) : Formula n :=
  Axioms.all (Axioms.all (Axioms.equiv (pairMemAt C.succ.succ 1 0)
    ((Formula.mem 1 D.succ.succ).and (.eq 0 1))))

theorem realize_widthIdentityAt {n} (D C : Fin n) (ρ : Fin n → A) :
    realize R (widthIdentityAt D C) ρ ↔ WidthIdentity R (ρ D) (ρ C) := by
  simp only [widthIdentityAt,WidthIdentity,Axioms.realize_all,Axioms.realize_equiv,
    realize,realize_edge]
  rfl

include ele in
theorem image_widthIdentity {D C : B} (hw : WidthIdentity S D C) :
    WidthIdentity R (J D) (J C) :=
  (realize_widthIdentityAt R 0 1 (J ∘ (![D,C] : Fin 2 → B))).1
    ((ele (widthIdentityAt 0 1) ![D,C]).2 ((realize_widthIdentityAt S 0 1 _).2 hw))

include M ele in
theorem OriginalAction.low_image_parameters {D Cuts κ : B} (X : OriginalAction S N D Cuts)
    (fix : ∀ x, S x κ → E.map (J x)=x) :
    ∀ a, S a κ → (S a (E.map (J D)) ↔ S a D) ∧
      ∀ L, Edge S (E.map (J X.L)) a L ↔ Edge S X.L a L := by
  intro a ha
  have read : S a (E.map (J D)) ↔ S a D := by
    simpa only [fix a ha] using composite_literal_mem R S J ele E a D
  have hc := end_graph_image R M S N E (image_literal_graphOn R S N J ele X.widths)
  have forward {L : B} (hL : Edge S X.L a L) : Edge S (E.map (J X.L)) a L := by
    have he := ((X.width a L).1 hL).2
    simpa only [fix a ha,fix L (he.symm ▸ ha)] using
      (composite_literal_edge R M S N J ele E X.L a L).2 hL
  refine ⟨read,fun L => ⟨fun hL => ?_,forward⟩⟩
  obtain ⟨L₀,hL₀⟩ := X.widths.total a (read.1 (hc.edge_index hL))
  exact (hc.functional a L₀ L (forward hL₀) hL) ▸ hL₀

local notation "ω₀" => InternalOmega.omega S N
local notation "zz₀" => InternalOmega.zero S N
local notation "z₁" => InternalOmega.succ S N zz₀
local notation "bits" => upair S N zz₀ z₁
local notation "cell" => single S N zz₀

include M ele in
theorem OriginalAction.image_low_conditions {D Cuts κ : B} (X : OriginalAction S N D Cuts)
    {k P : A} (hk : E.map k=κ) (hP : E.map P=X.Q)
    (hκ : CodedOrdinal S κ) (hω : S ω₀ κ) (below : sub S D κ)
    (fix : ∀ x, S x κ → E.map (J x)=x)
    (fixHead : ∀ p, S p X.Q → E.map (J p)=p)
    (cutLift : ∀ δ, S δ Cuts → ∃ d, R d (J Cuts) ∧ E.map d=δ) :
    SidePool R M true k (J X.Q) P := by
  let read := X.low_image_parameters R M S N J ele E fix
  have eqCell : cell=z₁ := by
    apply ext S N
    intro b
    rw [mem_single S N,InternalOmega.mem_succ S N]
    exact ⟨Or.inl,fun h => h.elim id (fun hb => (InternalOmega.not_mem_zero S N b hb).elim)⟩
  have fixedCell : E.map (J cell)=cell :=
    fix cell (hκ.1 _ _ (eqCell.symm ▸ (InternalOmega.omega_inductive S N).2 zz₀
      (InternalOmega.omega_inductive S N).1) hω)
  have fixedBit : E.map (J bits)=bits := fix bits (hκ.1 _ _ (bits_mem_omega S N) hω)
  have hJpool := image_literal_condition_pool R M S N J ele (X.pool S N)
  intro p
  constructor
  · intro hp
    have hpS : S (E.map p) X.Q := hP ▸ (E.mem_iff _ _).2 hp
    have eq : J (E.map p)=p := E.map.injective (fixHead (E.map p) hpS)
    have hpJJ : R (J (E.map p)) (J X.Q) :=
      (E.mem_iff _ _).1 ((composite_literal_mem R S J ele E (E.map p) X.Q).2 hpS)
    have hpJ : R p (J X.Q) := eq ▸ hpJJ
    have hpR := (hJpool p).1 hpJ
    refine ⟨hpJ,fun w hw => ?_⟩
    obtain ⟨a,n,i,δ,b,rfl,_⟩ := hpR.valid w hw
    have hx : S (tuple S N (E.map a) (E.map n) (E.map i) (E.map δ) (E.map b)) (E.map p) :=
      end_tuple_value R M S N E a n i δ b ▸ (E.mem_iff _ _).2 hw
    obtain ⟨a',n',i',δ',b',e,ha,_⟩ := (((X.pool S N) _).1 hpS).valid _ hx
    have ea : E.map a=a' := (PortableCohen.tuple_inj S N e).1
    exact ⟨a,_,rfl,(E.mem_iff _ _).1 (hk.symm ▸ ea.symm ▸ below a' ha)⟩
  · rintro ⟨hp,lw⟩
    have pInner := (hJpool p).1 hp
    have pImage : Condition S N (E.map p) (E.map (J D)) cell (E.map (J X.L)) bits (E.map (J Cuts)) := by
      simpa only [fixedCell,fixedBit] using end_condition_map R M S N E pInner
    have low : SideOnly S N true κ (E.map p) := by
      intro w hw
      obtain ⟨x,hx,rfl⟩ := E.lift_member p w hw
      obtain ⟨a,y,rfl,ha⟩ := lw x hx
      exact ⟨E.map a,E.map y,E.pair_map R S M N a y,hk ▸ (E.mem_iff _ _).2 ha⟩
    have source : Condition S N (E.map p) D cell X.L bits Cuts := by
      refine ⟨?_,pImage.single,?_,?_⟩
      · intro w hw
        obtain ⟨a,n,i,δ,b,rfl,ha,hn,hb,L,hL,hi,hδ⟩ := pImage.valid w hw
        have hA : S a κ := tuple_side S N low hw
        exact ⟨a,n,i,δ,b,rfl,(read a hA).1.1 ha,hn,hb,L,((read a hA).2 L).1 hL,hi,hδ⟩
      · intro δ hδ
        obtain ⟨d,hd,hdEq⟩ := cutLift δ hδ
        obtain ⟨β,hβ,hB⟩ := pImage.support δ (hdEq ▸ (E.mem_iff _ _).2 hd)
        exact ⟨β,hβ,fun a ha haδ hActive => hB a ((read a (below a ha)).1.2 ha) haδ hActive⟩
      · intro a ha
        have hA := below a ha
        obtain ⟨L,F,J₀,β,hβ,hL,hF,hJ⟩ := pImage.small a ((read a hA).1.2 ha)
        exact ⟨L,F,J₀,β,hβ,((read a hA).2 L).1 hL,hF,hJ⟩
    exact (E.mem_iff _ _).1 (hP.symm ▸ ((X.pool S N) _).2 source)

#print axioms OriginalAction.ground_image_fixes_conditions
#print axioms OriginalAction.image_low_conditions
end
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableEaston.Original

