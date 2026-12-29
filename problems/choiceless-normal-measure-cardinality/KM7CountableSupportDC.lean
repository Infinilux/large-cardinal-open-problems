import Karagila7Kaplan.KaplanHS
import YesMetaZFC.SetTheory.Card.CountablePair
import Karagila7Kaplan.NowhereStationaryClosure
import YesMetaZFC.Model.Forcing.Distributive.Extension
import YesMetaZFC.Model.Forcing.Closed.Basic
import KM7NativeGeneric
import YesMetaZFC.Model.Forcing.Names.SequenceForcing
import KM7CountableAmorphous
import YesMetaZFC.Model.Forcing.Proper.Generic.Evaluation
import YesMetaZFC.Model.Forcing.Distributive.NoNewCountable
import YesMetaZFC.Model.Forcing.Extension.Choice
import YesMetaZFC.Model.SetTheory.DependentChoice

/-! Countable-support DC model supplement to the verified Karagila #7 archive.
Copy this file and KM7CountableAmorphous.lean into the extracted project.
This proves internal DC for the actual countable-support Kaplan model.
The countable-support measure orbit and upper classification remain separate. -/


/-! Countable-support analogue of the actual Kaplan symmetry basis. The
support bound is internal cardinal ≤ ω, rather than external countability. -/
set_option autoImplicit false
namespace Karagila7.Native
open YesMetaZFC YesMetaZFC.SetTheory
open Definitional.Project Model.Forcing.Internal InnerModel
open KY.Guarded
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
include Z
variable {X L J A E D B R H Q : M.Domain}
theorem countable_supports_common_refinement
    (unionSmall : ∀ d d' w, M.mem d J → M.mem d' J →
      (∀ x, M.mem x w ↔ M.mem x d ∨ M.mem x d') → M.mem w J)
    {ω E' D' : M.Domain} (hw : M.IsOmega ω)
    (hE : M.CardinalLessOrEqual I E ω) (hE' : M.CardinalLessOrEqual I E' ω)
    (hD : M.mem D J) (hD' : M.mem D' J) :
    ∃ e d, M.CardinalLessOrEqual I e ω ∧ M.mem d J ∧
      ∀ A, FixesCoordinates (M := M) X A e d →
        FixesCoordinates (M := M) X A E D ∧ FixesCoordinates (M := M) X A E' D' := by
  obtainₛ e, he := ⟪E ∪ E'⟫
  obtainₛ d, hd := ⟪D ∪ D'⟫
  exact ⟨e,d,ZF.countable_union_two_l I Z hw hE hE' he,unionSmall D D' d hD hD' hd,
    fun _ h => ⟨fixesCoordinates_refine (fun x hx => (he x).mpr (Or.inl hx))
      (fun x hx => (hd x).mpr (Or.inl hx)) h, fixesCoordinates_refine
      (fun x hx => (he x).mpr (Or.inr hx)) (fun x hx => (hd x).mpr (Or.inr hx)) h⟩⟩

/-- Take the image of the protected letters under one fixed coordinate.
The image is finite *inside the model* by an actual inverse injection. -/
theorem countable_coordImage {ω x₀ : M.Domain}
    (perm : CoordPerm (M := M) X L A) (finiteE : M.CardinalLessOrEqual I E ω) :
    ∃ e, M.CardinalLessOrEqual I e ω ∧ ∀ b, M.mem b e ↔
      M.mem b L ∧ ∃ a, M.mem a E ∧ CoordValue_d (M := M) A x₀ a b := by
  let I := kpair_interpretation_l M Z.1 (KP.exists_pair (ZF.modelsKP Z))
  obtainₛ e, he := ⟪b ∈ L | ∃ a ∈ E, CoordValue_d(A,x₀,a,b)⟫
  obtainₛ (point) f, hf, ef := ⟪b ∈ e ↦ a ∈ E | CoordValue_d(A,x₀,a,b)⟫ using I
  case value =>
    intro b hb
    obtain ⟨_, a, ha, hab⟩ := (he b).mp hb
    refine ⟨a, ha, hab, ?_⟩
    intro c hc
    exact perm.injective x₀ a c b hab hc
  have inj : M.IsSetInjectionFromTo I f e E := ⟨hf, fun b c a hb hc =>
    perm.functional x₀ a b c ((ef b a).mp hb).2 ((ef c a).mp hc).2⟩
  obtain ⟨g,hg⟩ := finiteE
  exact ⟨e,ZF.exists_compositionInjection Z I inj hg,he⟩

/-- The exact conjugation clause used by the support basis. The exceptional
coordinates are incorporated by union; elsewhere one coordinate computes
the eventual label permutation. -/
theorem countable_support_conjugation {ω K x₀ : M.Domain}
    (perm : CoordPerm (M := M) X L A) (finE : M.CardinalLessOrEqual I E ω)
    (eventual : ∀ x a b, M.mem x X → ¬ M.mem x K →
      (CoordValue_d (M := M) A x a b ↔ CoordValue_d (M := M) A x₀ a b)) :
    ∃ e d, M.CardinalLessOrEqual I e ω ∧ (∀ x, M.mem x d ↔ M.mem x D ∨ M.mem x K) ∧
      ∀ Q C, FixesCoordinates (M := M) X Q e d →
        (∀ x a b, CoordValue_d (M := M) C x a b ↔
          ∃ u v, CoordValue_d (M := M) A x a u ∧ CoordValue_d (M := M) Q x u v ∧
            CoordValue_d (M := M) A x b v) →
        FixesCoordinates (M := M) X C E D := by
  obtain ⟨e, he, img⟩ := countable_coordImage (x₀ := x₀) Z perm finE
  obtainₛ d, hd := ⟪D ∪ K⟫
  refine ⟨e,d,he,hd,fun Q C fix compose => ⟨?_,?_⟩⟩
  · intro x a b hx h
    obtain ⟨u,v,au,uv,bv⟩ := (compose x a b).mp h
    have eq := fix.1 x u v ((hd x).mpr (Or.inl hx)) uv
    exact perm.injective x a b u au (eq.symm ▸ bv)
  · intro x a b hx ha h
    obtain ⟨u,v,au,uv,bv⟩ := (compose x a b).mp h
    by_cases hk : M.mem x K
    · have eq := fix.1 x u v ((hd x).mpr (Or.inr hk)) uv
      exact perm.injective x a b u au (eq.symm ▸ bv)
    · have hu := (img u).mpr ⟨(perm.bounds x a u au).2.2, a, ha, (eventual x a u hx hk).mp au⟩
      have eq := fix.2 x u v hx hu uv
      exact perm.injective x a b u au (eq.symm ▸ bv)


theorem groundGroup_countable_conjugacy {ω E D F : M.Domain}
    (pool : ∀ p, M.mem p B ↔ KapCondition_d I X L J p)
    (rel : ∀ p q, Entry_d M p q R ↔ M.mem p B ∧ M.mem q B ∧ M.MemberSubset q p)
    (hH : ∀ F, M.mem F H ↔ GroupGraphCode_d (M := M) X L J B F)
    (unionSmall : ∀ d d' w, M.mem d J → M.mem d' J →
      (∀ x, M.mem x w ↔ M.mem x d ∨ M.mem x d') → M.mem w J)
    (properSmall : ∀ K, M.mem K J → ∃ x, M.mem x X ∧ ¬ M.mem x K)
    (hF : M.mem F H) (finiteE : M.CardinalLessOrEqual I E ω) (hD : M.mem D J) :
    ∃ e d, M.CardinalLessOrEqual I e ω ∧ M.mem d J ∧ ∀ G, CoordSupportLevel (M := M) X L J B e d G →
      ∃ C P, M.mem C H ∧ CoordSupportLevel (M := M) X L J B E D C ∧
        ActsProduct C F P ∧ ActsProduct F G P := by
  obtain ⟨A,pa₀,ev,fa⟩ := (hH F).mp hF
  have pa := coordPermCode_iff.mp pa₀
  obtain ⟨K,hK,k⟩ := ev
  obtain ⟨x₀,hx₀,hxK⟩ := properSmall K hK
  obtain ⟨e,d,he,hd,syntactic⟩ := countable_support_conjugation (D := D) (K := K) (x₀ := x₀) Z pa finiteE
    (fun x a b hx hxk => k x hx x₀ hx₀ hxk hxK a b)
  obtain ⟨A', F',pa',ev',_,fa',inv,rdInv⟩ := actualAction_inverse Z pool hH pa ⟨K,hK,k⟩ fa
  have autF := GroundGroupSet_aut Z pool rel ((hH F).mp hF)
  refine ⟨e,d,he,unionSmall D K d hD hK hd,?_⟩
  intro G g
  obtain ⟨Q,pq,evQ,fg,fix⟩ := g
  obtain ⟨AQ,P,paq,eaq,_,faq,m1,r1⟩ := actualAction_compose Z pool rel hH unionSmall pa pq ⟨K,hK,k⟩ evQ fa fg
  obtain ⟨C,Cg,pc,ec,hCg,fc,m2,r2⟩ := actualAction_compose Z pool rel hH unionSmall paq pa' eaq ev' faq fa'
  have rd x a b : CoordValue_d (M := M) C x a b ↔
          ∃ u v, CoordValue_d (M := M) A x a u ∧ CoordValue_d (M := M) Q x u v ∧
            CoordValue_d (M := M) A x b v := by
    rw [r2]
    constructor
    · rintro ⟨v,h1,h2⟩
      obtain ⟨u,hu,hv⟩ := (r1 x a v).mp h1
      exact ⟨u,v,hu,hv,(rdInv x v b).mp h2⟩
    · rintro ⟨u,v,hu,hv,hvb⟩
      exact ⟨v,(r1 x a v).mpr ⟨u,hu,hv⟩,(rdInv x v b).mpr hvb⟩
  refine ⟨Cg,P,hCg,⟨C,pc,ec,fc,syntactic Q C fix rd⟩,fun p r => ⟨?_,?_⟩,m1⟩
  · intro hp
    have pr := (m1 p r).mp hp
    obtain ⟨q, _, g⟩ := pr
    have autG := GroundGroupSet_aut Z pool rel ⟨Q,coordPermCode_iff.mpr pq,evQ,fg⟩
    have rB := (autG.domain q r g).2
    obtain ⟨s,hs⟩ := autF.onto r rB
    exact ⟨s,(m2 p s).mpr ⟨r,hp,(inv r s).mpr hs⟩,hs⟩
  · rintro ⟨s,hps,hsr⟩
    obtain ⟨u,hpu,hF'⟩ := (m2 p s).mp hps
    exact (autF.functional s u r ((inv u s).mp hF') hsr) ▸ hpu


end Karagila7.Native

namespace Karagila7.Native
open YesMetaZFC YesMetaZFC.SetTheory
open Definitional.Project Model.Forcing.Internal InnerModel
open KY.Guarded
universe u
variable {M : Structure.{u}}
section
variable {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)
set_predicate KapCountableGuard_d / kap_countable_guard_m[𝒞] (t z B) in M using I, (Extensional M) :=
  ⟪∃ X L J H ω, KapGuardTag_d(z,B,X,L,J,H,ω) ∧
      ∃ E D, Formula.satisfies_cardinalLessOrEqual_iff(E,ω) ∧ D ∈ J ∧ (∀ F ∈ H, KapLevel_d(X,L,J,B,E,D,F) → Nmap_d(F,t,t))⟫
end

variable (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
include Z
theorem kapCountableGuard_read {z B X L J H ω t : M.Domain}
    (tag : KapGuardTag_d (M := M) z B X L J H ω) :
    KapCountableGuard_d I t z B ↔
      ∃ E D, M.CardinalLessOrEqual I E ω ∧ M.mem D J ∧
        ∀ F, M.mem F H → CoordSupportLevel (M := M) X L J B E D F → Nmap_d M F t t := by
  constructor
  · rintro ⟨X',L',J',H',ω',tag',E,D,hE,hD,h⟩
    obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := kapGuardTag_unique tag tag'
    exact ⟨E,D,hE,hD,fun F hF l => h F hF (kapLevel_iff.mpr l)⟩
  · rintro ⟨E,D,hE,hD,h⟩
    exact ⟨X,L,J,H,ω,tag,E,D,hE,hD,fun F hF l => h F hF (kapLevel_iff.mp l)⟩


end Karagila7.Native

namespace Karagila7.Native
open YesMetaZFC YesMetaZFC.SetTheory
open Definitional.Project Model.Forcing.Internal InnerModel
open KY.Guarded
universe u
variable {M : Structure.{u}}
noncomputable def kaplanCountableGuard : KY.Guarded.Guard where
  body := kap_countable_guard_m kpair_convention_l (.bound 0) (.bound 1) (.bound 3)
  closed := by simp -implicitDefEqProofs

variable (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
include Z
variable {X L J H ω : M.Domain}

structure KaplanCountableSupport (ω J : M.Domain) where
  labels : M.Domain
  coords : M.Domain
  countable : M.CardinalLessOrEqual I labels ω
  small : M.mem coords J

theorem kaplanCountableGuard_read (P : KY.Order M)
    (tag : KapGuardTag_d (M := M) P.z P.B X L J H ω) {t : M.Domain}
    (nt : Name_d M P.B t) :
    Allowed kaplanCountableGuard P t ↔
      ∃ d : KaplanCountableSupport Z ω J, ∀ F, M.mem F H →
        CoordSupportLevel (M := M) X L J P.B d.labels d.coords F → Nmap_d M F t t := by
  have h (ρ : Env M 4) :
      Formula.satisfies ρ kaplanCountableGuard.body ↔
        KapCountableGuard_d I (ρ.bound 0) (ρ.bound 1) (ρ.bound 3) := by
    exact kap_countable_guard_sat_l (M := M) I Z.1 ρ (.bound 0) (.bound 1) (.bound 3)
  have read : Allowed kaplanCountableGuard P t ↔ Name_d M P.B t ∧ KapCountableGuard_d I t P.z P.B := by
    change Name_d M P.B t ∧ Formula.satisfies
      (fenv_l (⟨Fin.elim0,fun _ => t⟩ : Env M 0) P.B P.R P.z t) kaplanCountableGuard.body ↔ _
    exact and_congr_right fun _ => h _
  rw [read, and_iff_right nt, kapCountableGuard_read Z tag]
  exact ⟨fun ⟨e,d,he,hd,fix⟩ => ⟨⟨e,d,he,hd⟩,fix⟩,
    fun ⟨d,fix⟩ => ⟨d.labels,d.coords,d.countable,d.small,fix⟩⟩

/-- The actual finite-support basis for the internally constructed group.
The ideal hypotheses are binary union closure and nonempty exterior. -/
noncomputable def kaplanCountableBasis (P : KY.Order M)
    (tag : KapGuardTag_d (M := M) P.z P.B X L J H ω) (properTag : ¬ M.mem P.z P.B)
    (pool : ∀ p, M.mem p P.B ↔ KapCondition_d I X L J p)
    (rel : ∀ p q, Entry_d M p q P.R ↔ M.mem p P.B ∧ M.mem q P.B ∧ M.MemberSubset q p)
    (hH : ∀ F, M.mem F H ↔ GroupGraphCode_d (M := M) X L J P.B F)
    (hw : M.IsOmega ω) {e : M.Domain}
    (eSmall : M.mem e J) (empty : ∀ x, ¬ M.mem x e)
    (unionSmall : ∀ d d' w, M.mem d J → M.mem d' J →
      (∀ x, M.mem x w ↔ M.mem x d ∨ M.mem x d') → M.mem w J)
    (properSmall : ∀ K, M.mem K J → ∃ x, M.mem x X ∧ ¬ M.mem x K) :
    KY.Guarded.Basis kaplanCountableGuard P H (KaplanCountableSupport Z ω J) := by
  have group := groundGroupSet_laws Z pool rel hH unionSmall
  have top := kapCondition_top Z pool rel hH eSmall empty
  refine {
    act := fun F hF => retag_aut (group.aut F hF) properTag
    ident := groundGroupSet_ident Z hH pool ⟨e,eSmall⟩
    inverse := group.inv
    compose := fun F hF G hG => group.mul F G hF hG
    top := ⟨⟨e,top.1,fun h => properTag (h ▸ top.1)⟩, fun p => top.2.1 p.val p.property.1,top.2.2⟩
    level := fun d F => CoordSupportLevel (M := M) X L J P.B d.labels d.coords F
    inhabited := ⟨⟨e,e,ZF.finite_countable_l I Z hw (ZF.finite_empty_l I Z hw empty),eSmall⟩⟩
    refines := ?_
    conjugate := ?_
    read := fun t nt => kaplanCountableGuard_read Z P tag nt }
  · intro d d'
    obtain ⟨e',k,fin,ks,rf⟩ :=
      countable_supports_common_refinement (X := X) Z unionSmall hw d.countable d'.countable d.small d'.small
    refine ⟨⟨e',k,fin,ks⟩,fun F _ h => ?_⟩
    obtain ⟨A,pa,ev,act,fix⟩ := h
    have hs := rf A fix
    exact ⟨⟨A,pa,ev,act,hs.1⟩,⟨A,pa,ev,act,hs.2⟩⟩
  · intro F hF d
    obtain ⟨e',k,fin,ks,conj⟩ := groundGroup_countable_conjugacy Z pool rel hH unionSmall properSmall hF d.countable d.small
    exact ⟨⟨e',k,fin,ks⟩,fun J _ h => conj J h⟩

/-- The compiled KY theorem hence supplies a ZF model on the actual
hereditarily symmetric-name quotient for this Kaplan forcing. -/
theorem kaplanCountableHS_satisfiesZF (P : KY.Order M)
    (basis : KY.Guarded.Basis kaplanCountableGuard P H (KaplanCountableSupport Z ω J))
    {G : M.Domain → Prop} (gen : Generic_d M P.B P.R P.z G) :
    (KY.Guarded.model (basis.pool Z) G).Models ZF :=
  basis.zf Z gen



#print axioms kaplanCountableBasis
#print axioms kaplanCountableHS_satisfiesZF
end Karagila7.Native


/-! Actual ω-closedness of the Kaplan product in the internally ZFC ground.
All descending sequences, domain lists and common lower bounds are sets
of that ground model. -/
set_option autoImplicit false
namespace Karagila7.Native
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open LargeCardinal Ideal InnerModel Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (ZC : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l ZC
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

theorem kaplanOmegaClosed {ω κ X J L B R z : M.Domain}
    (hw : M.IsOmega ω) (hwκ : M.mem ω κ)
    (reg : M.IsRegularCardinal I κ)
    (localReg : ∀ γ, M.mem γ X → M.mem ω γ ∧ M.IsRegularCardinal I γ)
    (hJ : ∀ D, M.mem D J ↔ KaplanSmall_d κ X D)
    (pool : ∀ p, M.mem p B ↔ KapCondition_d I X L J p)
    (rel : ∀ p q, Entry_d M p q R ↔ M.mem p B ∧ M.mem q B ∧ M.MemberSubset q p)
    (hz : ¬ M.mem z B) (ord : Cond_order_d M B R z) : Closed_d I B R z ω := by
  let Z := ZFC.models_zf_l ZC
  intro f chain
  obtainₛ (point) g,gf,gr := ⟪i ∈ ω ↦ d ∈ J | ∃ p, ⟨i,p⟩[_] ∈ f ∧ ∀ x, x ∈ d ↔ ∃ a, Entry_d(x,a,p)⟫ using I
  case value =>
    intro i hi
    obtain ⟨p,pB,ip⟩ := chain.1.2.2 i hi
    obtain ⟨d,dJ,dom⟩ := ((pool p).mp pB).2
    refine ⟨d,dJ,⟨p,ip,dom⟩,?_⟩
    intro d' h
    obtain ⟨p',ip',dom'⟩ := h
    have pp := chain.1.1.2 i p p' ip ip'
    subst p'
    exact Z.1.eq_of_same_members d d' (fun x => (dom x).trans (dom' x).symm)
  have g0 := fn0_of_function_l (ZF.modelsKP Z) gf
  obtain ⟨D,dJ,dRead⟩ := kaplanSmall_union_sequence ZC hw hwκ reg localReg hJ hwκ (fun γ hγ => (localReg γ hγ).1) g0
  obtainₛ F,hF := ⟪p ∈ B | ∃ i, Entry_d(i,p,f)⟫
  have hF' p : M.mem p F ↔ ∃ i, M.PairMember I i p f := (hF p).trans ⟨And.right,fun ⟨i,ip⟩ => ⟨chain.1.output_mem_of_pairMember ip,i,ip⟩⟩
  obtainₛ q,hq := ⟪⋃F⟫
  have qr x a : Entry_d M x a q ↔ ∃ i p, M.mem i ω ∧ M.PairMember I i p f ∧ Entry_d M x a p := by
    constructor
    · rintro ⟨v,tag,hv⟩
      obtain ⟨p,pF,vp⟩ := (hq v).mp hv
      obtain ⟨i,ip⟩ := (hF' p).mp pF
      exact ⟨i,p,chain.1.input_mem_of_pairMember ip,ip,v,tag,vp⟩
    · rintro ⟨i,p,_,ip,v,tag,vp⟩
      exact ⟨v,tag,(hq v).mpr ⟨p,(hF' p).mpr ⟨i,ip⟩,vp⟩⟩
  have extendsP i p (ip : M.PairMember I i p f) : M.MemberSubset p q :=
    fun x hx => (hq x).mpr ⟨p,(hF' p).mpr ⟨i,ip⟩,hx⟩
  have bounds x a (xa : Entry_d M x a q) : M.mem x X ∧ M.mem a L := by
    obtain ⟨i,p,_,ip,xp⟩ := (qr x a).mp xa
    exact ((pool p).mp (chain.1.output_mem_of_pairMember ip)).1.2 x a xp
  have dom : ∀ x, M.mem x D ↔ ∃ a, Entry_d M x a q := by
    intro x
    constructor
    · intro xD
      obtain ⟨_,i,A,hi,iA,xa⟩ := (dRead x).mp xD
      obtain ⟨p,ip,dom⟩ := ((gr i A).mp iA).2
      obtain ⟨a,pa⟩ := (dom x).mp xa
      exact ⟨a,(qr x a).mpr ⟨i,p,hi,ip,pa⟩⟩
    · rintro ⟨a,xa⟩
      obtain ⟨i,p,hi,ip,pa⟩ := (qr x a).mp xa
      obtain ⟨A,_,iA⟩ := gf.2.2 i hi
      obtain ⟨p',ip',dom⟩ := ((gr i A).mp iA).2
      have eq := chain.1.1.2 i p p' ip ip'
      subst p'
      exact (dRead x).mpr ⟨(bounds x a xa).1,i,A,hi,iA,(dom x).mpr ⟨a,pa⟩⟩
  have kp : KapCondition_d I X L J q := by
    refine ⟨⟨⟨?_,?_⟩,bounds⟩,D,dJ,dom⟩
    · intro v vq
      obtain ⟨p,pF,hp⟩ := (hq v).mp vq
      obtain ⟨i,ip⟩ := (hF' p).mp pF
      exact ((pool p).mp (chain.1.output_mem_of_pairMember ip)).1.1.1 v hp
    · intro x a b xa xb
      obtain ⟨i,p,hi,ip,pa⟩ := (qr x a).mp xa
      obtain ⟨j,r,hj,jr,rb⟩ := (qr x b).mp xb
      have pP := (pool p).mp (chain.1.output_mem_of_pairMember ip)
      have rP := (pool r).mp (chain.1.output_mem_of_pairMember jr)
      rcases (hw.isOrdinal (ZF.modelsKP Z)).compare_eq_l Z.1 hi hj with eq|lt|gt
      · subst j
        have eq := chain.1.1.2 i p r ip jr
        subst r
        exact pP.1.1.2 x a b pa rb
      · have rp := ((rel r p).mp (chain_lower_l ord Z hw chain i j p r lt ip jr)).2.2
        exact rP.1.1.2 x a b (K7.Native.entryOfSub rp pa) rb
      · have pr := ((rel p r).mp (chain_lower_l ord Z hw chain j i r p gt jr ip)).2.2
        exact pP.1.1.2 x a b pa (K7.Native.entryOfSub pr rb)
  have qB := (pool q).mpr kp
  exact ⟨q,qB,fun e => hz (e ▸ qB),fun i p ip => (rel q p).mpr ⟨qB,chain.1.output_mem_of_pairMember ip,extendsP i p ip⟩⟩

#print axioms kaplanOmegaClosed
end Karagila7.Native


/-! Assemble an internally indexed sequence of HS names with one common
support into an actual HS sequence name. No external enumeration of the
indices is used. Works for any verified KY symmetry basis. -/
set_option autoImplicit false
namespace KY.Guarded
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project InnerModel Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
variable {K : Guard} {P : Order M} {H : M.Domain} {D : Type v}
variable (basis : Basis K P H D)
include Z

theorem npair_fixed_name {F a b t : M.Domain} (au : Aut_d M P.B P.R P.z F)
    (na : Name_d M P.B a) (nb : Name_d M P.B b) (nt : Npair_d M P.B a b t)
    (fa : Nmap_d M F a a) (fb : Nmap_d M F b b) : Nmap_d M F t t := by
  have name := npair_name_l M Z na nb nt
  obtain ⟨v,vm⟩ := nmap_exists_l M Z F t
  have nv := nmap_name_l M Z (fun p q pq => (au.domain p q pq).2) vm
  have graph {s : M.Domain} (ns : Name_d M P.B s) : ∀ x, M.mem x s → ∃ a p, KPair_d M x a p := by
    intro x hx
    obtain ⟨a,p,tag,_,_⟩ := (name_unfold_l M (name_ops_l M Z) P.B s).mp ns x hx
    exact ⟨a,p,tag⟩
  have entr := npair_entry_l M Z.1 (KP.exists_pair (ZF.modelsKP Z)) nt
  have eq : v = t := entry_ext_l M Z.1 (graph nv) (graph name) (fun x q => by
    rw [nmap_entry_l M Z.1 (check_ind_l M Z) (KP.exists_pair (ZF.modelsKP Z)) vm]
    constructor
    · rintro ⟨s,p,sp,sx,pq⟩
      obtain ⟨_,sa|sb⟩ := (entr s p).mp sp
      · subst s
        exact (entr x q).mpr ⟨(au.domain p q pq).2,.inl (nmap_unique_l M Z.1 (check_ind_l M Z) F a x a sx fa)⟩
      · subst s
        exact (entr x q).mpr ⟨(au.domain p q pq).2,.inr (nmap_unique_l M Z.1 (check_ind_l M Z) F b x b sx fb)⟩
    · intro xq
      obtain ⟨hq,xa|xb⟩ := (entr x q).mp xq
      · subst x
        obtain ⟨p,pq⟩ := au.onto q hq
        exact ⟨a,p,(entr a p).mpr ⟨(au.domain p q pq).1,.inl rfl⟩,fa,pq⟩
      · subst x
        obtain ⟨p,pq⟩ := au.onto q hq
        exact ⟨b,p,(entr b p).mpr ⟨(au.domain p q pq).1,.inr rfl⟩,fb,pq⟩)
  exact eq ▸ vm

include basis in
theorem hsNpair {a b t : M.Domain} (ha : Allowed (hsGuard K) P a) (hb : Allowed (hsGuard K) P b)
    (nt : Npair_d M P.B a b t) : Allowed (hsGuard K) P t := by
  obtain ⟨da,fa⟩ := (basis.read a ha.1).mp (hsRoot Z ha)
  obtain ⟨db,fb⟩ := (basis.read b hb.1).mp (hsRoot Z hb)
  obtain ⟨d,rf⟩ := basis.refines da db
  have name := npair_name_l M Z ha.1 hb.1 nt
  refine hsBuild Z ((basis.read t name).mpr ⟨d,fun F hF lev => ?_⟩) ?_
  · exact npair_fixed_name Z (basis.act F hF) ha.1 hb.1 nt (fa F hF (rf F hF lev).1) (fb F hF (rf F hF lev).2)
  · intro s p sp
    rcases ((npair_entry_l M Z.1 (KP.exists_pair (ZF.modelsKP Z)) nt s p).mp sp).2 with rfl|rfl
    · exact ha
    · exact hb

include basis in
theorem hsNkpair {a b t : M.Domain} (ha : Allowed (hsGuard K) P a) (hb : Allowed (hsGuard K) P b)
    (nt : Nkpair_d M P.B a b t) : Allowed (hsGuard K) P t := by
  obtain ⟨s,v,hs,hv,ht⟩ := nt
  exact hsNpair Z basis (hsNpair Z basis ha ha hs) (hsNpair Z basis ha hb hv) ht

include basis in
/-- A name for a sequence whose components share an internal support.
The check-name inputs are assumed admitted, as supplied by the basis. -/
theorem hsSequence {b ω S f : M.Domain} (hb : M.mem b P.B)
    (fixB : ∀ F, M.mem F H → Entry_d M b b F)
    (checkHS : ∀ a t, Check_d M b a t → Allowed (hsGuard K) P t)
    (hf : M.IsSetFunctionFromTo I f ω S)
    (hs : ∀ i t, Entry_d M i t f → Allowed (hsGuard K) P t)
    (common : ∃ d : D, ∀ F, M.mem F H → basis.level d F → ∀ i t, Entry_d M i t f → Nmap_d M F t t) :
    ∃ t, Nseq_d M P.B b f t ∧ Allowed (hsGuard K) P t := by
  obtain ⟨t,nt⟩ := nseq_exists_l M Z hb hf (fun i t h => (hs i t h).1)
  obtain ⟨d,fix⟩ := common
  have kid q (h : ∃ i, Nseq_pair_d M P.B b f i q) : Allowed (hsGuard K) P q := by
    obtain ⟨i,s,c,is,check,kp⟩ := h
    exact hsNkpair Z basis (checkHS i c check) (hs i s is) kp
  have fixedChild F (hF : M.mem F H) (lev : basis.level d F) q
      (h : ∃ i, Nseq_pair_d M P.B b f i q) : Nmap_d M F q q := by
    obtain ⟨i,s,c,is,check,a,v,ha,hv,hq⟩ := h
    have aut := basis.act F hF
    have fc := aut_check_fixed_l Z aut (fixB F hF) check
    have fs := fix F hF lev i s is
    have nc := (checkHS i c check).1
    have ns := (hs i s is).1
    exact npair_fixed_name Z aut (npair_name_l M Z nc nc ha) (npair_name_l M Z nc ns hv) hq
      (npair_fixed_name Z aut nc nc ha fc fc) (npair_fixed_name Z aut nc ns hv fc fs)
  have fixedRoot F (hF : M.mem F H) (lev : basis.level d F) : Nmap_d M F t t := by
    have aut := basis.act F hF
    obtain ⟨v,vm⟩ := nmap_exists_l M Z F t
    have nv := nmap_name_l M Z (fun p q pq => (aut.domain p q pq).2) vm
    have graph {s : M.Domain} (ns : Name_d M P.B s) : ∀ x, M.mem x s → ∃ a p, KPair_d M x a p := by
      intro x hx
      obtain ⟨a,p,tag,_,_⟩ := (name_unfold_l M (name_ops_l M Z) P.B s).mp ns x hx
      exact ⟨a,p,tag⟩
    have eq : v = t := entry_ext_l M Z.1 (graph nv) (graph nt.1) (fun x q => by
      rw [nmap_entry_l M Z.1 (check_ind_l M Z) (KP.exists_pair (ZF.modelsKP Z)) vm]
      constructor
      · rintro ⟨s,p,sp,sx,pq⟩
        have sPair := ((nt.2 s p).mp sp).2
        have eq := nmap_unique_l M Z.1 (check_ind_l M Z) F s x s sx (fixedChild F hF lev s sPair)
        subst x
        exact (nt.2 s q).mpr ⟨(aut.domain p q pq).2,sPair⟩
      · intro xq
        obtain ⟨qB,xPair⟩ := (nt.2 x q).mp xq
        obtain ⟨p,pq⟩ := aut.onto q qB
        exact ⟨x,p,(nt.2 x p).mpr ⟨(aut.domain p q pq).1,xPair⟩,fixedChild F hF lev x xPair,pq⟩)
    exact eq ▸ vm
  exact ⟨t,nt,hsBuild Z ((basis.read t nt.1).mpr ⟨d,fixedRoot⟩)
     (fun q p qp => kid q ((nt.2 q p).mp qp).2)⟩

#print axioms npair_fixed_name
#print axioms hsSequence
end KY.Guarded


/-! A countable family of actual HS names in the ground has one common
countable support. This uses internal ZFC selection and ideal closure,
not the external model's countability. -/
set_option autoImplicit false
namespace Karagila7.Native
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open LargeCardinal Ideal InnerModel Model.Forcing.Internal KY.Guarded
universe u
variable {M : Structure.{u}} (ZC : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l ZC
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
variable {X L J H ω : M.Domain}

theorem countableCommonSupport (P : KY.Order M)
    (basis : Basis kaplanCountableGuard P H (KaplanCountableSupport Z ω J))
    (level : ∀ d F, basis.level d F ↔ CoordSupportLevel (M := M) X L J P.B d.labels d.coords F)
    (hw : M.IsOmega ω)
    (idealUnion : ∀ f, Fn0_d ω J f → ∃ D, M.mem D J ∧ ∀ i A x, M.mem i ω → Rd_entry_d i A f → M.mem x A → M.mem x D)
    {S f : M.Domain} (hf : M.IsSetFunctionFromTo I f ω S)
    (hs : ∀ i t, Entry_d M i t f → Allowed (hsGuard kaplanCountableGuard) P t) :
    ∃ d : KaplanCountableSupport Z ω J, ∀ F, M.mem F H → basis.level d F → ∀ i t, Entry_d M i t f → Nmap_d M F t t := by
  let Z := ZFC.models_zf_l ZC
  obtainₛ PL,hPL := ⟪𝒫(L)⟫
  obtainₛ T,hT := ⟪PL × J⟫ using I
  obtainₛ W,hW := ⟪ω × T⟫ using I
  let B := P.B
  obtainₛ R,hR := ⟪p ∈ W | ∃ i q t E D, KPair_d(p,i,q) ∧ KPair_d(q,E,D) ∧ Entry_d(i,t,f) ∧
      Formula.satisfies_cardinalLessOrEqual_iff(E,ω) ∧ (∀ F ∈ H, KapLevel_d(X,L,J,B,E,D,F) → Nmap_d(F,t,t))⟫ using I
  have read i q : M.PairMember I i q R ↔ M.mem i ω ∧ M.mem q T ∧
      ∃ t E D, KPair_d M q E D ∧ Entry_d M i t f ∧ M.CardinalLessOrEqual I E ω ∧
        ∀ F, M.mem F H → CoordSupportLevel (M := M) X L J P.B E D F → Nmap_d M F t t := by
    constructor
    · rintro ⟨p,tag,pr⟩
      obtain ⟨pw,i',q',t,E,D,tag',qd,it,fin,fix⟩ := (hR p).mp pr
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M tag tag'
      obtain ⟨i',hi,q',hq,tag'⟩ := (hW p).mp pw
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M tag tag'
      exact ⟨hi,hq,t,E,D,qd,it,fin,fun F hF lev => fix F hF (kapLevel_iff.mpr lev)⟩
    · rintro ⟨hi,hq,t,E,D,qd,it,fin,fix⟩
      obtain ⟨p,tag⟩ := I.total i q
      exact ⟨p,tag,(hR p).mpr ⟨(hW p).mpr ⟨i,hi,q,hq,tag⟩,i,q,t,E,D,tag,qd,it,fin,
        fun F hF lev => fix F hF (kapLevel_iff.mp lev)⟩⟩
  have total i (hi : M.mem i ω) : ∃ q, M.mem q T ∧ M.PairMember I i q R := by
    obtain ⟨t,_,it⟩ := hf.2.2 i hi
    have ht := hs i t it
    obtain ⟨d,fix⟩ := (basis.read t ht.1).mp (hsRoot Z ht)
    obtainₛ E,hE := ⟪a ∈ d.labels | a ∈ L⟫
    have fin := K7.Countable.smallSubset Z d.countable (fun a ha => ((hE a).mp ha).1)
    obtain ⟨q,qd⟩ := I.total E d.coords
    have qt := (hT q).mpr ⟨E,(hPL E).mpr (fun a ha => ((hE a).mp ha).2),d.coords,d.small,qd⟩
    refine ⟨q,qt,(read i q).mpr ⟨hi,qt,t,E,d.coords,qd,it,fin,?_⟩⟩
    intro F hF lev
    obtain ⟨A,perm,ev,act,fixed⟩ := lev
    exact fix F hF ((level d F).mpr ⟨A,perm,ev,act,fixed.1,fun x a b hx ha ab =>
      fixed.2 x a b hx ((hE a).mpr ⟨ha,(perm.bounds x a b ab).2.1⟩) ab⟩)
  obtain ⟨g,gf,gr⟩ := ZFC.uniformize_l I ZC total
  obtainₛ (point) left,lf,lr := ⟪i ∈ ω ↦ E ∈ PL | ∃ q D, ⟨i,q⟩[_] ∈ g ∧ KPair_d(q,E,D)⟫ using I
  case value =>
    intro i hi
    obtain ⟨q,qt,iq⟩ := gf.2.2 i hi
    obtain ⟨E,hE,D,_,qd⟩ := (hT q).mp qt
    refine ⟨E,hE,⟨q,D,iq,qd⟩,?_⟩
    intro E' he
    obtain ⟨q',D',iq',qd'⟩ := he
    have eq := gf.1.2 i q q' iq iq'
    subst q'
    exact (kpair_injective_l M qd qd').1
  obtainₛ (point) right,rf,rr := ⟪i ∈ ω ↦ D ∈ J | ∃ q E, ⟨i,q⟩[_] ∈ g ∧ KPair_d(q,E,D)⟫ using I
  case value =>
    intro i hi
    obtain ⟨q,qt,iq⟩ := gf.2.2 i hi
    obtain ⟨E,_,D,dJ,qd⟩ := (hT q).mp qt
    refine ⟨D,dJ,⟨q,E,iq,qd⟩,?_⟩
    intro D' hd
    obtain ⟨q',E',iq',qd'⟩ := hd
    have eq := gf.1.2 i q q' iq iq'
    subst q'
    exact (kpair_injective_l M qd qd').2
  have info i q E D (iq : M.PairMember I i q g) (qd : KPair_d M q E D) :
      ∃ t, Entry_d M i t f ∧ M.CardinalLessOrEqual I E ω ∧ ∀ F, M.mem F H →
        CoordSupportLevel (M := M) X L J P.B E D F → Nmap_d M F t t := by
    obtain ⟨_,_,t,E',D',qd',it,fin,fix⟩ := (read i q).mp (gr i q iq)
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M qd qd'
    exact ⟨t,it,fin,fix⟩
  obtainₛ A,hA := ⟪ranₛ(left)⟫ using I
  obtainₛ E,hE := ⟪⋃A⟫
  have leftFn : M.IsSetFunctionFromTo I left ω A := ⟨lf.1,lf.2.1,fun i hi =>
    (lf.2.2 i hi).imp fun a h => ⟨(hA a).mpr ⟨i,h.2⟩,h.2⟩⟩
  have on : M.IsSetSurjectiveOnto I left ω A := fun a ha =>
    ((hA a).mp ha).imp fun i ia => ⟨lf.input_mem_of_pairMember ia,ia⟩
  obtainₛ id,idf := ⟪idₛ(ω)⟫ using I
  have aSmall := ZF.ordinal_image_bound_l I Z (hw.isOrdinal (ZF.modelsKP Z)) ⟨id,idf.1⟩ leftFn on
  have finE := ZFC.countable_union_l I ZC hw aSmall hE (fun a ha => by
    obtain ⟨i,ia⟩ := (hA a).mp ha
    obtain ⟨_,q,D,iq,qd⟩ := (lr i a).mp ia
    obtain ⟨_,_,fin,_⟩ := info i q a D iq qd
    exact fin)
  obtain ⟨D,dJ,unionD⟩ := idealUnion right (fn0_of_function_l (ZF.modelsKP Z) rf)
  refine ⟨⟨E,D,finE,dJ⟩,?_⟩
  intro F hF lev i t it
  obtain ⟨q,qt,iq⟩ := gf.2.2 i (hf.input_mem_of_pairMember it)
  obtain ⟨E',hE',D',dJ',qd⟩ := (hT q).mp qt
  obtain ⟨t',it',_,fix⟩ := info i q E' D' iq qd
  have tt := hf.1.2 i t t' it it'
  subst t'
  obtain ⟨Q,perm,ev,act,fixed⟩ := (level _ F).mp lev
  have il := (lr i E').mpr ⟨hf.input_mem_of_pairMember it,q,D',iq,qd⟩
  have ir := (rr i D').mpr ⟨hf.input_mem_of_pairMember it,q,E',iq,qd⟩
  have es : M.MemberSubset E' E := fun a ha => (hE a).mpr ⟨E',(hA E').mpr ⟨i,il⟩,ha⟩
  have ds : M.MemberSubset D' D := fun a ha => unionD i D' a (hf.input_mem_of_pairMember it) ir ha
  exact fix F hF ⟨Q,perm,ev,act,fixesCoordinates_refine es ds fixed⟩

#print axioms countableCommonSupport
end Karagila7.Native


/-! Closure under actual internal sequences using distributivity and
internally common supports, not external countability. -/
set_option autoImplicit false
namespace KY.Guarded
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project InnerModel Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} (ZC : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l ZC
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
variable {K : Guard} {P : Order M} {H : M.Domain} {D : Type v}
variable (basis : Basis K P H D)
variable {G : M.Domain → Prop} (gen : Generic_d M P.B P.R P.z G)
local_alias "Ex" => extension_l M Z P.B P.R P.z G
local_alias "W" => model (basis.pool Z) G
local_alias "EZ" => ZFC.models_zf_l (preserves_zfc_l P.laws ZC gen)
local_alias "J" => kp_pair_l (ZF.modelsKP EZ)

theorem hsClosedUnderSequence {b ω : M.Domain}
    (hb : G b) (hDis : Distributive_d (M := M) P.B P.R P.z ω)
    (fixB : ∀ F, M.mem F H → Entry_d M b b F)
    (checkHS : ∀ a t, Check_d M b a t → Allowed (hsGuard K) P t)
    (commonSupport : ∀ {S f}, M.IsSetFunctionFromTo I f ω S →
      (∀ i t, Entry_d M i t f → Allowed (hsGuard K) P t) →
      ∃ d : D, ∀ F, M.mem F H → basis.level d F → ∀ i t, Entry_d M i t f → Nmap_d M F t t)
    (j : M.Domain → Ex.Domain)
    (jv : ∀ a t, Check_d M b a t → Qval_d M P.B P.R P.z G t (j a))
    (jf : ∀ a y, Ex.mem y (j a) ↔ ∃ x, M.mem x a ∧ j x = y)
    (ji : Function.Injective j)
    (X : W.Domain) (g : Ex.Domain) (hg : Ex.IsSetFunctionFromTo J g (j ω) X.val) :
    ∃ v : W.Domain, v.val = g := by
  let Z := ZFC.models_zf_l ZC
  let EC := preserves_zfc_l P.laws ZC gen
  let EZ := ZFC.models_zf_l EC
  have hbB := (gen.proper b hb).1
  obtain ⟨t,ht⟩ := representative (basis.pool Z) X
  obtain ⟨T,ts,supp⟩ := ht.1.1
  obtainₛ S,hS := ⟪s ∈ T | ∃ p, Entry_d(s,p,t)⟫
  have hs s (h : M.mem s S) : Allowed (hsGuard K) P s := by
    obtain ⟨_,p,sp⟩ := (hS s).mp h
    exact hsChild Z ht.1 sp
  have cover y (hy : Ex.mem y X.val) : ∃ s, M.mem s S ∧ Qval_d M P.B P.R P.z G s y := by
    obtain ⟨s,p,sp,_,sy⟩ := (qval_mem_l P.laws Z gen ht.2).mp hy
    exact ⟨s,(hS s).mpr ⟨(supp_entry_l M supp ts sp).1,p,sp⟩,sy⟩
  obtain ⟨A,_,read⟩ := ng_graph_l P.laws Z gen hbB (fun s h => (hs s h).1) j jv
  let w := j ω
  let V := j S
  obtainₛ U,hU := ⟪w × V⟫ using J
  obtainₛ R,hR := ⟪p ∈ U | ∃ i s y, KPair_d(p,i,s) ∧ Entry_d(i,y,g) ∧ Entry_d(s,y,A)⟫
  have rel i s : Ex.PairMember J i s R ↔ Ex.mem i w ∧ Ex.mem s V ∧
      ∃ y, Entry_d Ex i y g ∧ Entry_d Ex s y A := by
    constructor
    · rintro ⟨p,pair,pr⟩
      obtain ⟨pu,i',s',y,pair',iy,sy⟩ := (hR p).mp pr
      obtain ⟨rfl,rfl⟩ := kpair_injective_l Ex pair pair'
      obtain ⟨i',hi,s',hsv,pair'⟩ := (hU p).mp pu
      obtain ⟨rfl,rfl⟩ := kpair_injective_l Ex pair pair'
      exact ⟨hi,hsv,y,iy,sy⟩
    · rintro ⟨hi,hsv,y,iy,sy⟩
      obtain ⟨p,pair⟩ := J.total i s
      exact ⟨p,pair,(hR p).mpr ⟨(hU p).mpr ⟨i,hi,s,hsv,pair⟩,i,s,y,pair,iy,sy⟩⟩
  have total i (hi : Ex.mem i w) : ∃ s, Ex.mem s V ∧ Ex.PairMember J i s R := by
    obtain ⟨y,hy,iy⟩ := hg.2.2 i hi
    obtain ⟨s,ss,sy⟩ := cover y hy
    have sV := (jf S (j s)).mpr ⟨s,ss,rfl⟩
    exact ⟨j s,sV,(rel i (j s)).mpr ⟨hi,sV,y,iy,(read (j s) y).mpr ⟨s,ss,rfl,sy⟩⟩⟩
  obtain ⟨g',gg,sel⟩ := ZFC.uniformize_l J EC total
  obtain ⟨f,ff,eqf⟩ := no_new_functions_l P.laws Z gen hDis hb j jv jf gg
  have ee i s := image_entry_iff_l j ji jf (KP.exists_pair (ZF.modelsKP Z)) EZ.1 i s f
  have allowed i s (is : Entry_d M i s f) : Allowed (hsGuard K) P s :=
    hs s (ff.output_mem_of_pairMember is)
  obtain ⟨n,nn,ha⟩ := hsSequence Z basis hbB fixB checkHS ff allowed (commonSupport ff allowed)
  obtain ⟨v,vn⟩ := valExists (G := G) (basis.pool Z) ha
  obtain ⟨graph,vr⟩ := nseq_value_l P.laws Z gen hbB nn vn.2 j jv
  refine ⟨v,entry_ext_l Ex EZ.1 graph hg.1.1 (fun i y => ?_)⟩
  constructor
  · intro h
    obtain ⟨a,s,as,ai,sy⟩ := (vr i y).mp h
    have es := (ee a s).mp as
    rw [eqf,ai] at es
    obtain ⟨_,_,y',iy',sy'⟩ := (rel i (j s)).mp (sel i (j s) es)
    obtain ⟨s',_,eq,sy''⟩ := (read (j s) y').mp sy'
    have ss := ji eq
    subst s'
    have e := qval_unique_l sy sy''
    exact e.symm ▸ iy'
  · intro iy
    have hi : Ex.mem i (j ω) := hg.input_mem_of_pairMember iy
    obtain ⟨a,aw,ai⟩ := (jf ω i).mp hi
    obtain ⟨s,sv,is⟩ := gg.2.2 i hi
    obtain ⟨s',ss,sj⟩ := (jf S s).mp sv
    obtain ⟨_,_,y',iy',sy'⟩ := (rel i s).mp (sel i s is)
    obtain ⟨s'',_,eq,sy''⟩ := (read s y').mp sy'
    have es := ji (eq.trans sj.symm)
    subst s''
    have yeq := hg.1.2 i y y' iy iy'
    subst y'
    have is' : Entry_d Ex (j a) (j s') (j f) := by
      rw [eqf,ai,sj]
      exact is
    exact (vr i y).mpr ⟨a,s',(ee a s').mpr is',ai,sy''⟩

include gen in
theorem hsDC {b ω : M.Domain} (hw : M.IsOmega ω)
    (hb : G b) (hDis : Distributive_d (M := M) P.B P.R P.z ω)
    (fixB : ∀ F, M.mem F H → Entry_d M b b F)
    (checkHS : ∀ a t, Check_d M b a t → Allowed (hsGuard K) P t)
    (commonSupport : ∀ {S f}, M.IsSetFunctionFromTo I f ω S →
      (∀ i t, Entry_d M i t f → Allowed (hsGuard K) P t) →
      ∃ d : D, ∀ F, M.mem F H → basis.level d F → ∀ i t, Entry_d M i t f → Nmap_d M F t t) :
    W.Models ZFDC := by
  let Z := ZFC.models_zf_l ZC
  let EC := preserves_zfc_l P.laws ZC gen
  let EZ := ZFC.models_zf_l EC
  let WZ := basis.zf Z gen
  let WI := kp_pair_l (ZF.modelsKP WZ)
  let Wmod := model (basis.pool Z) G
  let e : Wmod.Domain → Ex.Domain := Subtype.val
  have ei : Function.Injective e := fun _ _ h => Subtype.ext h
  have ef (a : Wmod.Domain) (y : Ex.Domain) : Ex.mem y (e a) ↔ ∃ c, Wmod.mem c a ∧ e c = y := by
    constructor
    · intro hy
      obtain ⟨c,eq⟩ := transitive (basis.pool Z) Z gen a hy
      exact ⟨c,by change c.val ∈ a.val; rw [eq]; exact hy,eq⟩
    · rintro ⟨c,h,rfl⟩; exact h
  have em {x a : Wmod.Domain} := KP.kp_mem_image_l e ei ef (x := x) (a := a)
  have ee (i y f : Wmod.Domain) := image_entry_iff_l e ei ef (KP.exists_pair (ZF.modelsKP WZ)) EZ.1 i y f
  obtain ⟨j,jv,jf,ji⟩ := check_map_l P.laws Z gen hb
  have jw := image_omega_kp_l j ji jf Z (ZF.modelsKP EZ) hw
  refine ⟨WZ.1,fun s ss => ?_⟩
  cases ss with
  | zf ss => exact WZ.2 s ss
  | dc =>
    apply (dc_axiom_sat_l WI WZ.1).mpr
    intro w ww X R a ha serial
    have eqw := KP.kp_omega_image_eq_l (ZF.modelsKP WZ) (ZF.modelsKP EZ) e ei ef ww jw
    have extSerial x (hx : Ex.mem x (e X)) : ∃ y, Ex.mem y (e X) ∧ Ex.PairMember J x y (e R) := by
      obtain ⟨x',hx',rfl⟩ := (ef X x).mp hx
      obtain ⟨y,hy,xy⟩ := serial x' hx'
      exact ⟨e y,em.mpr hy,(ee x' y R).mp xy⟩
    obtain ⟨g,gc⟩ := ZFC.dc_l J EC jw (e X) (e R) (e a) (em.mpr ha) extSerial
    obtain ⟨v,vg⟩ := hsClosedUnderSequence ZC basis gen hb hDis fixB checkHS commonSupport j jv jf ji X g gc.1
    have ev : e v = g := vg
    have fullFn : Ex.IsSetFunctionFromTo J (e v) (e w) (e X) := by rw [ev,eqw]; exact gc.1
    have reflectFn : Wmod.IsSetFunctionFromTo WI v w X := by
      refine ⟨⟨?_,?_⟩,?_,?_⟩
      · intro p hp
        obtain ⟨i,y,tag⟩ := fullFn.1.1 (e p) (em.mpr hp)
        have row : Entry_d Ex i y (e v) := ⟨e p,tag,em.mpr hp⟩
        obtain ⟨i',_,ie⟩ := (ef w i).mp (fullFn.input_mem_of_pairMember row)
        obtain ⟨y',_,ye⟩ := (ef X y).mp (fullFn.output_mem_of_pairMember row)
        exact ⟨i',y',(KP.kp_code_image_l (ZF.modelsKP WZ) (ZF.modelsKP EZ) e ei ef).mp (ie.symm ▸ ye.symm ▸ tag)⟩
      · intro i y z iy iz
        exact ei (fullFn.1.2 (e i) (e y) (e z) ((ee i y v).mp iy) ((ee i z v).mp iz))
      · intro i
        constructor
        · intro hi
          obtain ⟨y,hy,iy⟩ := fullFn.2.2 (e i) (em.mpr hi)
          obtain ⟨y',_,rfl⟩ := (ef X y).mp hy
          exact ⟨y',(ee i y' v).mpr iy⟩
        · rintro ⟨y,iy⟩
          exact em.mp (fullFn.input_mem_of_pairMember ((ee i y v).mp iy))
      · intro i hi
        obtain ⟨y,hy,iy⟩ := fullFn.2.2 (e i) (em.mpr hi)
        obtain ⟨y',hy',rfl⟩ := (ef X y).mp hy
        exact ⟨y',hy',(ee i y' v).mpr iy⟩
    refine ⟨v,reflectFn,?_,?_⟩
    · intro z empty
      have empty' x : ¬ Ex.mem x (e z) := fun h => by
        obtain ⟨x',hx',_⟩ := (ef z x).mp h
        exact empty x' hx'
      apply (ee z a v).mpr
      rw [ev]
      exact gc.2.1 (e z) empty'
    · intro i k x y suc ix ky
      have suc' := image_successor_l (hEN := EZ.1) e ei ef WZ.1 suc
      have ix' := (ee i x v).mp ix
      have ky' := (ee k y v).mp ky
      rw [ev] at ix' ky'
      exact (ee x y R).mpr (gc.2.2 (e i) (e k) (e x) (e y) suc' ix' ky')

#print axioms hsClosedUnderSequence
#print axioms hsDC
end KY.Guarded


/-! Actual Kaplan countable-support model of ZF+DC. The closure of the
nowhere-stationary ideal over internal omega-sequences and the original
forcing product discharge the abstract closure hypotheses. -/
set_option autoImplicit false
namespace Karagila7.Native
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open LargeCardinal Ideal InnerModel Model.Forcing.Internal KY.Guarded
universe u
variable {M : Structure.{u}} (ZC : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l ZC
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
variable {X L J H ω κ : M.Domain}

theorem kaplanCountableHS_satisfiesZFDC (P : KY.Order M)
    (basis : Basis kaplanCountableGuard P H (KaplanCountableSupport Z ω J))
    (level : ∀ d F, basis.level d F ↔ CoordSupportLevel (M := M) X L J P.B d.labels d.coords F)
    (hw : M.IsOmega ω) (hwκ : M.mem ω κ)
    (reg : M.IsRegularCardinal I κ)
    (localReg : ∀ γ, M.mem γ X → M.mem ω γ ∧ M.IsRegularCardinal I γ)
    (hJ : ∀ D, M.mem D J ↔ KaplanSmall_d κ X D)
    (pool : ∀ p, M.mem p P.B ↔ KapCondition_d I X L J p)
    (rel : ∀ p q, Entry_d M p q P.R ↔ M.mem p P.B ∧ M.mem q P.B ∧ M.MemberSubset q p)
    (hz : ¬ M.mem P.z P.B)
    {G : M.Domain → Prop} (gen : Generic_d M P.B P.R P.z G)
    {b : M.Domain} (hb : G b)
    (fixB : ∀ F, M.mem F H → Entry_d M b b F)
    (checkHS : ∀ a t, Check_d M b a t → Allowed (hsGuard kaplanCountableGuard) P t) :
    (model (basis.pool Z) G).Models ZFDC := by
  have closed := kaplanOmegaClosed ZC hw hwκ reg localReg hJ pool rel hz P.laws
  have dis := closed_distributive_l P.laws Z (ZFC.dc_l I ZC hw) hw closed
  have idealUnion f (fn : Fn0_d ω J f) : ∃ D, M.mem D J ∧ ∀ i A x, M.mem i ω →
      Rd_entry_d i A f → M.mem x A → M.mem x D := by
    obtain ⟨D,ds,dr⟩ := kaplanSmall_union_sequence ZC hw hwκ reg localReg hJ hwκ
      (fun γ hγ => (localReg γ hγ).1) fn
    refine ⟨D,ds,fun i A x hi ia xa => ?_⟩
    have aJ := (fn0_function_l (ZF.modelsKP Z) fn).output_mem_of_pairMember ia
    exact (dr x).mpr ⟨((hJ A).mp aJ).1 x xa,i,A,hi,ia,xa⟩
  exact hsDC ZC basis gen hw hb dis fixB checkHS
    (fun ff hs => countableCommonSupport ZC P basis level hw idealUnion ff hs)

/-- Construct the actual countable-support model using the existing internal
Kaplan group and actual generic through the top. -/
theorem kaplanCountableModel_from_prepared (L : M.Domain)
    (enumerate : Nat → M.Domain) (surj : Function.Surjective enumerate)
    (hw : M.IsOmega ω) (hwκ : M.mem ω κ)
    (reg : M.IsRegularCardinal I κ)
    (localReg : ∀ γ, M.mem γ X → M.mem ω γ ∧ M.IsRegularCardinal I γ)
    (hJ : ∀ D, M.mem D J ↔ KaplanSmall_d κ X D)
    {emptyD : M.Domain}
    (eSmall : M.mem emptyD J) (empty : ∀ x, ¬ M.mem x emptyD)
    (unionSmall : ∀ d d' w, M.mem d J → M.mem d' J →
      (∀ x, M.mem x w ↔ M.mem x d ∨ M.mem x d') → M.mem w J)
    (properSmall : ∀ K, M.mem K J → ∃ x, M.mem x X ∧ ¬ M.mem x K) :
    ∃ (N : Structure.{u}), N.Models ZFDC := by
  let Z := ZFC.models_zf_l ZC
  obtain ⟨B,kap⟩ := kapConditionPool_exists Z X L J
  obtain ⟨R,O,rel⟩ := kapConditionOrder_exists Z B
  obtain ⟨H,hH⟩ := groundGroupSet_exists Z X L J B
  obtain ⟨z,hz,tag⟩ := kapGuardTag_exists Z B X L J H ω
  let P : KY.Order M := ⟨B,R,z,retag_order O rel hz⟩
  let basis := kaplanCountableBasis Z P tag hz kap rel hH hw eSmall empty unionSmall properSmall
  obtain ⟨b,bt,checks⟩ := (basis.system Z).checks Z
  obtain ⟨b',bt',fb'⟩ := basis.top
  have eb : b.val = b'.val := Z.1.eq_of_same_members _ _ (fun x =>
    ⟨((rel b'.val b.val).mp (bt b')).2.2 x,((rel b.val b'.val).mp (bt' b)).2.2 x⟩)
  have fixed F (hF : M.mem F H) : Entry_d M b.val b.val F := eb.symm ▸ fb' F hF
  obtain ⟨G,g,hb⟩ := P.through enumerate surj b
  exact ⟨model (basis.pool Z) G,kaplanCountableHS_satisfiesZFDC ZC P basis (fun _ _ => Iff.rfl)
    hw hwκ reg localReg hJ kap rel hz g hb fixed checks⟩

#print axioms kaplanCountableHS_satisfiesZFDC
#print axioms kaplanCountableModel_from_prepared
end Karagila7.Native
