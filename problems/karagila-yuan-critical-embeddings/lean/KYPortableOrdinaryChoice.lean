import KYPortableOrbitFamily
import KYPortableCheckOmega
import KYPortableSlicePairs
import KYSyntacticCollapseReady
import KYSyntacticOrdinaryChoiceOrder

/-! Ordinary forcing Choice, for the same literal term quotient as the
preparatory forcing. Immediate labelled entries of each name are
ordinal-indexed in the source, then one actual Replacement instance
constructs their check-index/image graph name. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableCheck
open InternalLos InternalZF InternalFoundation KYGroundModel ZFSyntax GroundDischarge GroundHS
open GroundNameAction PortableSlice
open KYGroundModel.PortableMeasure (NamedChoice realize_namedChoice replace_range)
open KYGroundModel.PriorGroundWellOrderTransfer (groundWellOrderingSentence)
open KYForcingNames.Atomic (GenericOver)
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 2200000

noncomputable section
universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)

def EnumRow (top L e w : A) : Prop :=
  ∃ p a i c, e=pair R M p a ∧ ordEdge R M L e i ∧ Check R top i c ∧
    w=pair R M p (pairName R M top c a)

private def enumRowF : Formula 4 :=
  .ex (.ex (.ex (.ex ((pairAt 5 3 2).and ((pairMemAt 7 5 1).and
    ((checkAt 6 1 0).and (.ex ((pairNameAt 7 1 3 0).and (pairAt 5 4 0)))))))))

private theorem realize_enumRowF (top L e w : A) :
    realize R enumRowF (extend w (extend e ![top,L])) ↔ EnumRow R M top L e w := by
  simp only [enumRowF,realize,realize_pairAt_any R M,realize_pairMemAt_any R M,
    realize_checkAt R,realize_pairNameAt R M]
  change (∃ p a i c, e=pair R M p a ∧ ordEdge R M L e i ∧ Check R top i c ∧
    ∃ z, z=pairName R M top c a ∧ w=pair R M p z) ↔ _
  constructor
  · rintro ⟨p,a,i,c,he,hi,hc,z,rfl,hw⟩
    exact ⟨p,a,i,c,he,hi,hc,hw⟩
  · rintro ⟨p,a,i,c,he,hi,hc,hw⟩
    exact ⟨p,a,i,c,he,hi,hc,_,rfl,hw⟩

def EnumRoot (top L d t : A) : Prop :=
  ∀ w, R w t ↔ ∃ p a i c, R (pair R M p a) d ∧ ordEdge R M L (pair R M p a) i ∧
    Check R top i c ∧ w=pair R M p (pairName R M top c a)

theorem exists_enumRoot {Q top L d rel b : A} (hL : InternalOrderIso R M d rel b L)
    (hn : PortableMove.Labelled R M Q d) : ∃ t, EnumRoot R M top L d t := by
  obtain ⟨t,ht⟩ := replace_range R M d enumRowF ![top,L] (by
    intro e he
    obtain ⟨p,a,_,hpa⟩ := hn e he
    obtain ⟨i,_,hi⟩ := hL.total e he
    obtain ⟨c,hc⟩ := exists_check R M top i
    let w := pair R M p (pairName R M top c a)
    refine ⟨w,(realize_enumRowF R M top L e w).2 ⟨p,a,i,c,hpa,hi,hc,rfl⟩,?_⟩
    intro w' hw
    obtain ⟨p',a',i',c',he',hi',hc',hw'⟩ := (realize_enumRowF R M top L e w').1 hw
    obtain ⟨rfl,rfl⟩ := pair_inj R M (he'.symm.trans hpa)
    have eqi := hL.single e i' i hi' hi
    subst i'
    have eqc := check_unique R M hc' hc
    subst c'
    exact hw')
  refine ⟨t,fun w => (ht w).trans ?_⟩
  constructor
  · rintro ⟨e,he,hw⟩
    obtain ⟨p,a,i,c,rfl,hi,hc,hw'⟩ := (realize_enumRowF R M top L e w).1 hw
    exact ⟨p,a,i,c,he,hi,hc,hw'⟩
  · rintro ⟨p,a,i,c,he,hi,hc,hw⟩
    exact ⟨_,he,(realize_enumRowF R M top L _ w).2 ⟨p,a,i,c,rfl,hi,hc,hw⟩⟩

theorem enumRoot_entry {top L d t : A} (h : EnumRoot R M top L d t) (p a : A) :
    R (pair R M p a) t ↔ ∃ y i c, R (pair R M p y) d ∧ ordEdge R M L (pair R M p y) i ∧
      Check R top i c ∧ a=pairName R M top c y := by
  rw [h]
  constructor
  · rintro ⟨p',y,i,c,he,hi,hc,hw⟩
    obtain ⟨rfl,ha⟩ := pair_inj R M hw
    exact ⟨y,i,c,he,hi,hc,ha⟩
  · rintro ⟨y,i,c,he,hi,hc,rfl⟩
    exact ⟨p,y,i,c,he,hi,hc,rfl⟩

variable (Q G I Inc Act top : A)
local notation "z₀" => InternalOmega.zero R M
local notation "d" => nativeValues R M Q G I Inc Act
local notation "P₀" => Cond R nativeLanguage d
local notation "A₀" => HSCode R nativeLanguage d
local notation "Laws" => native_code_laws R M Q G I Inc Act
local notation "B₀" => codeFrame R nativeLanguage d Laws
local instance : Preorder P₀ := codePreorder R nativeLanguage d Laws
local instance : Fact (CodeLaws R (codeLanguage nativeHSGuard)
    (codeValues Q (canonicalTags R M) ![G,I,Inc,Act,z₀])) := ⟨Laws⟩

variable (ht : R top Q) (htop : ∀ p, R p Q → le R p top)
variable (j₀ : A) (hj₀ : R j₀ I)
variable (fixed : ∀ g, R g G → ∀ p, R p Q → PortableMove.CondMove R M Act g p p)
variable (hSupp : MeetSupports R M G I Inc)
local notation "ck" => literalCheck R M Q G I Inc Act top ht j₀ hj₀ (fun g hg => fixed g hg top ht)

theorem ordinary_name_labelled (a : A₀) : PortableMove.Labelled R M Q a.val := by
  have hs := (native_iff_closedHS R M Q G I Inc Act _).1 a.property
  obtain ⟨D,ha,_,hD⟩ := hs
  exact (PortableMove.realize_labelled R M 0 1 (![a.val,Q,G,I,Inc,Act,z₀] : Fin 7 → A)).1
    (hD a.val ha).1

include ht hj₀ fixed hSupp in
theorem enumRoot_closedHS (a : A₀) {L t : A} (h : EnumRoot R M top L a.val t) :
    ClosedHS R M t Q G I Inc Act z₀ := by
  have labelled := ordinary_name_labelled R M Q G I Inc Act a
  apply closedHS_of_local_children R M
  · refine localOK_of_rows R M (fun w hw => ?_) ⟨j₀,hj₀,fun g hg _ => ?_⟩
    · obtain ⟨p,y,i,c,he,_,_,rfl⟩ := (h w).1 hw
      obtain ⟨r,x,hr,e⟩ := labelled _ he
      exact ⟨p,((pair_inj R M e).1).symm ▸ hr,_,rfl⟩
    · exact PortableMove.identity_moves R M Q Act g z₀ t (fixed g hg)
  · rintro q ⟨p,hp,hq⟩
    obtain ⟨y,i,c,he,_,hc,rfl⟩ := (enumRoot_entry R M h p q).1 hq
    have hy := (native_iff_closedHS R M Q G I Inc Act y).1
      (native_HSCode_child R M Q G I Inc Act a y ⟨p,hp,he⟩)
    have hc' : ClosedHS R M c Q G I Inc Act z₀ :=
      check_closedHS R M hc ht hj₀ (fun g hg => fixed g hg top ht)
    exact doubleName_closedHS R M ht (fun g hg => fixed g hg top ht) hSupp
      (doubleName_closedHS R M ht (fun g hg => fixed g hg top ht) hSupp hc' hc')
      (doubleName_closedHS R M ht (fun g hg => fixed g hg top ht) hSupp hc' hy)

include ht htop j₀ hj₀ fixed hSupp in
theorem enumRoot_eval
    (F : Set P₀) (hF : GenericOver (obligations B₀) F)
    (meet : ∀ E : A, (∀ p : P₀, ∃ q≤p, R q.val E) → ∃ q∈F, R q.val E)
    (N : WModelOfZF (genericMem B₀ F hF)) (a t : A₀) (L : A) (h : EnumRoot R M top L a.val t.val)
    (u : GenericModel B₀ F hF) :
    (genericMem B₀ F hF) u ((classOf B₀ F hF) t) ↔ ∃ p∈F, ∃ (y : A₀) (i : A), R (pair R M p.val y.val) a.val ∧
      ordEdge R M L (pair R M p.val y.val) i ∧ u=pair (genericMem B₀ F hF) N ((classOf B₀ F hF) (ck i)) ((classOf B₀ F hF) y) := by
  refine (root_eval_atomic_ground R M nativeHSGuard Q (canonicalTags R M)
    ![G,I,Inc,Act,z₀] t
    (fun p x hx => native_HSCode_child R M Q G I Inc Act t x ⟨p.val,p.property,hx⟩)
    F hF meet u).trans ?_
  let mkPair := pairHS R M Q G I Inc Act top ht (fun g hg => fixed g hg top ht) hSupp
  have pairEval (i : A) (y : A₀) :
      (classOf B₀ F hF) (mkPair (ck i) y)=pair (genericMem B₀ F hF) N ((classOf B₀ F hF) (ck i)) ((classOf B₀ F hF) y) :=
    pairHS_eval R M Q G I Inc Act top ht (fun g hg => fixed g hg top ht) hSupp
      htop F hF meet N (ck i) y
  constructor
  · rintro ⟨p,hp,b,he,hv⟩
    obtain ⟨a₁,i,c,ha,hi,hc,hb⟩ := (enumRoot_entry R M h p.val b.val).1 he
    let y : A₀ := ⟨a₁,native_HSCode_child R M Q G I Inc Act a a₁ ⟨p.val,p.property,ha⟩⟩
    have hck := literalCheck_exact R M Q G I Inc Act top ht j₀ hj₀
      (fun g hg => fixed g hg top ht) i
    have ec := check_unique R M hc hck
    have eb : b=mkPair (ck i) y := by
      apply Subtype.ext
      change b.val=pairName R M top (ck i).val y.val
      rw [← ec]
      exact hb
    exact ⟨p,hp,y,i,ha,hi,hv.trans ((congrArg (classOf B₀ F hF) eb).trans (pairEval i y))⟩
  · rintro ⟨p,hp,y,i,he,hi,hv⟩
    have hc := literalCheck_exact R M Q G I Inc Act top ht j₀ hj₀
      (fun g hg => fixed g hg top ht) i
    exact ⟨p,hp,mkPair (ck i) y,(enumRoot_entry R M h _ _).2 ⟨y.val,i,(ck i).val,he,hi,hc,rfl⟩,
      hv.trans (pairEval i y).symm⟩


include ht htop j₀ hj₀ fixed hSupp in
/-- Any set of the ordinary quotient has a surjection from a subset of
an old ordinal. Both the ordinal and actual partial function graph are
objects of this very quotient, not meta-level selectors. -/
theorem ordinary_ordinal_cover
    (F : Set P₀) (hF : GenericOver (obligations B₀) F)
    (meet : ∀ E : A, (∀ p : P₀, ∃ q≤p, R q.val E) → ∃ q∈F, R q.val E)
    (N : WModelOfZF (genericMem B₀ F hF))
    (AC : NamedChoice R M) (a : A₀) :
    ∃ β g : GenericModel B₀ F hF,
      (∀ i j, (genericMem B₀ F hF) i β → (genericMem B₀ F hF) j β → i=j ∨ (genericMem B₀ F hF) i j ∨ (genericMem B₀ F hF) j i) ∧
      (∀ i x y, ordEdge (genericMem B₀ F hF) N g i x → ordEdge (genericMem B₀ F hF) N g i y → x=y) ∧
      ∀ y, (genericMem B₀ F hF) y ((classOf B₀ F hF) a) → ∃ i, (genericMem B₀ F hF) i β ∧ ordEdge (genericMem B₀ F hF) N g i y := by
  obtain ⟨W,hW,hLin⟩ := coded_wellOrder_of_namedChoice R M AC a.val
  obtain ⟨b,L,hL⟩ := internal_orderType_exists R M hW hLin
  have labelInj {x y i : A} (hx : ordEdge R M L x i) (hy : ordEdge R M L y i) : x=y := by
    obtain ⟨hxD,hiB⟩ := hL.edge_read R M hx
    obtain ⟨hyD,_⟩ := hL.edge_read R M hy
    rcases hLin x y hxD hyD with e|e|e
    · exact e
    · exact (setWF_noSelf R M (membership_setWF R M b) hiB ((hL.order x y i i hx hy).2 e)).elim
    · exact (setWF_noSelf R M (membership_setWF R M b) hiB ((hL.order y x i i hy hx).2 e)).elim
  obtain ⟨t,ht'⟩ := exists_enumRoot R M hL (ordinary_name_labelled R M Q G I Inc Act a)
  let g : A₀ := ⟨t,(native_iff_closedHS R M Q G I Inc Act t).2
    (enumRoot_closedHS R M Q G I Inc Act top ht j₀ hj₀ fixed hSupp a ht')⟩
  have read (u : GenericModel B₀ F hF) := enumRoot_eval R M Q G I Inc Act top ht htop j₀ hj₀
    fixed hSupp F hF meet N a g L ht' u
  have lift (s : A) (u : GenericModel B₀ F hF) :
      (genericMem B₀ F hF) u ((classOf B₀ F hF) (ck s)) ↔ ∃ i, R i s ∧ u=(classOf B₀ F hF) (ck i) :=
    literalCheck_eval_members R M Q G I Inc Act top ht htop j₀ hj₀
      (fun g hg => fixed g hg top ht) F hF meet s u
  refine ⟨(classOf B₀ F hF) (ck b),(classOf B₀ F hF) g,?_,?_,?_⟩
  · intro i j hi hj
    obtain ⟨i₁,hi₁,rfl⟩ := (lift b i).1 hi
    obtain ⟨j₁,hj₁,rfl⟩ := (lift b j).1 hj
    rcases internal_orderType_target_linear R M hLin hL i₁ j₁ hi₁ hj₁ with e|e|e
    · exact .inl (congrArg (fun u => (classOf B₀ F hF) (ck u)) e)
    · exact .inr (.inl ((lift j₁ _).2 ⟨i₁,e,rfl⟩))
    · exact .inr (.inr ((lift i₁ _).2 ⟨j₁,e,rfl⟩))
  · intro i x y hx hy
    obtain ⟨p,_,u,i₁,_,hi₁,ep⟩ := (read _).1 hx
    obtain ⟨q,_,v,j₁,_,hj₁,eq⟩ := (read _).1 hy
    obtain ⟨hpi,hxu⟩ := pair_inj (genericMem B₀ F hF) N ep
    obtain ⟨hqi,hyv⟩ := pair_inj (genericMem B₀ F hF) N eq
    have ei := literalCheck_eval_injective R M Q G I Inc Act top ht htop j₀ hj₀
      (fun g hg => fixed g hg top ht) F hF (hpi.symm.trans hqi)
    subst j₁
    have eu := (pair_inj R M (labelInj hi₁ hj₁)).2
    exact hxu.trans ((congrArg (classOf B₀ F hF) (Subtype.ext eu)).trans hyv.symm)
  · intro y hy
    obtain ⟨p,hp,c,hc,rfl⟩ := (root_eval_atomic_ground R M nativeHSGuard Q (canonicalTags R M)
      ![G,I,Inc,Act,z₀] a
      (fun p x hx => native_HSCode_child R M Q G I Inc Act a x ⟨p.val,p.property,hx⟩)
      F hF meet y).1 hy
    obtain ⟨i,hi,he⟩ := hL.total _ hc
    exact ⟨(classOf B₀ F hF) (ck i),(lift b _).2 ⟨i,hi,rfl⟩,(read _).2 ⟨p,hp,c,i,hc,he,rfl⟩⟩

include ht htop j₀ hj₀ fixed hSupp in
/-- The exact ZFC Choice sentence in the ordinary generic model. The
source and quotient ZF axioms, actual trivial condition action, and
densely meeting generic are explicit, shared inputs. -/
theorem ordinary_quotient_realizes_choice
    (F : Set P₀) (hF : GenericOver (obligations B₀) F)
    (meet : ∀ E : A, (∀ p : P₀, ∃ q≤p, R q.val E) → ∃ q∈F, R q.val E)
    (N : WModelOfZF (genericMem B₀ F hF))
    (hAC : realize R groundWellOrderingSentence Axioms.emptyEnv) :
    realize (genericMem B₀ F hF) groundWellOrderingSentence Axioms.emptyEnv := by
  apply (realize_namedChoice (genericMem B₀ F hF) N).2
  intro x
  refine Quotient.inductionOn x (fun a => ?_)
  obtain ⟨β,g,hβ,hSingle,hOnto⟩ := ordinary_ordinal_cover R M Q G I Inc Act top ht htop j₀ hj₀
    fixed hSupp F hF meet N ((realize_namedChoice R M).1 hAC) a
  exact wellOrder_of_partial_ordinal_cover (genericMem B₀ F hF) N hβ hSingle hOnto

#print axioms exists_enumRoot
#print axioms ordinary_ordinal_cover
#print axioms ordinary_quotient_realizes_choice

end
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableCheck

