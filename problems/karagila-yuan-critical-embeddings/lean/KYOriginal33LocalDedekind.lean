import KYOriginal33OrdinalBucket
import KYOriginal33FiniteRowEval
import KYOriginal33LiteralFiniteSupport
import KYCodedInternalFinitePigeonhole

/-! A finite support's labels can be read by an actual hereditarily
symmetric partial graph, using any ground numbered injection on the
support. The numbering is already a set in the ground. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableEaston.Original
open InternalLos InternalZF InternalOmega InternalFoundation
open KYGroundModel ZFSyntax GroundHS GroundDischarge
open PortableCohen PortableCohen.Original31 PortableMove PortableCheck
open KYForcingNames.Atomic (GenericOver)
open scoped Classical
set_option Elab.async false
set_option quotPrecheck false
set_option maxHeartbeats 350000
universe u
noncomputable section
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)
local notation "z₀" => zero R M
local notation "z₁" => succ R M z₀
variable {D Cuts : A} (Y : ExactSystem R M D Cuts)
local notation "d" => nativeValues R M Y.action.Q Y.action.G Y.I Y.Inc Y.action.Act
local notation "L" => nativeLanguage
local notation "P" => Cond R L d
local notation "Af" => HSCode R L d
local notation "BP" => codeFrame R L d (native_code_laws R M Y.action.Q Y.action.G Y.I Y.Inc Y.action.Act)
local instance : Preorder P := codePreorder R L d (native_code_laws R M Y.action.Q Y.action.G Y.I Y.Inc Y.action.Act)
local instance : Fact (CodeLaws R (codeLanguage nativeHSGuard)
    (codeValues Y.action.Q (canonicalTags R M) ![Y.action.G,Y.I,Y.Inc,Y.action.Act,z₀])) :=
  ⟨native_code_laws R M Y.action.Q Y.action.G Y.I Y.Inc Y.action.Act⟩
local notation "orb" => Y.orbit R M
local notation "rs" => Y.emptySupport R M
local notation "S₀" => Y.action.stageActions R M Y.keyRead Y.supportRead Y.incidenceRead orb
local notation "ck" => literalCheck R M Y.action.Q Y.action.G Y.I Y.Inc Y.action.Act z₀
  (Y.orbit R M).topCondition z₀ rs (Y.orbit R M).topFixed
local notation "row" => singleRow R M Y.action.Q D Y.action.G Y.I Y.Inc Y.action.Act z₀ z₀ z₁ S₀
local notation "join" => PortableSlice.pairHS R M Y.action.Q Y.action.G Y.I Y.Inc Y.action.Act z₀
  (Y.orbit R M).topCondition (Y.orbit R M).topFixed Y.commonSupport

open InternalSeed in
theorem ExactSystem.original_row_no_omega {κ a : A}
    (hκ : CodedOrdinal R κ) (κne : ∃ w, R w κ) (below : sub R D κ)
    (ha : R a D)
    (F : Set P) (hF : GenericOver (obligations BP) F)
    (W : WModelOfZF (genericMem BP F hF))
    (meet : ∀ y : A, (∀ p : P, ∃ q≤p, R q.val y) → ∃ q∈F, R q.val y)
    (B : GenericModel BP F hF)
    (hB : ∀ x, genericMem BP F hF x B → ∃ ξ, x=classOf BP F hF (row a ha ξ)) :
    ¬ ∃ f, CodedInjection (genericMem BP F hF) W (omega (genericMem BP F hF) W) B f := by
  let V := genericMem BP F hF
  let val := classOf BP F hF
  let E := literalCheck_endExtension R M Y.action.Q Y.action.G Y.I Y.Inc Y.action.Act
    z₀ (Y.orbit R M).topCondition (Y.orbit R M).topLargest z₀ rs (Y.orbit R M).topFixed F hF meet
  have hω := E.omega_map R V M W
  rintro ⟨g,hg⟩
  obtain ⟨f,rfl⟩ := Quotient.exists_rep g
  have hfHS := (realize_admittedHSAt_any R M 0 1 5 6 7 8 9 (extend f.val d)).mp f.property
  have hLocal := (closedHS_iff_every_internal_descendant R M f.val Y.action.Q Y.action.G
    Y.I Y.Inc Y.action.Act z₀).mp hfHS f.val (fun _ h _ => h)
  obtain ⟨m,hm,hSupp⟩ := (uniformSym_exact R M f.val Y.action.Q Y.action.G Y.I
    Y.Inc Y.action.Act z₀).mp hLocal.2
  have hgFn : FiniteRowTransfer.Functional V (val f) := fun i x y e e' =>
    hg.single i x y ((rankGraph_edge_iff V W _ _ _).1 e)
      ((rankGraph_edge_iff V W _ _ _).1 e')
  obtain ⟨n,hn,G,hG⟩ := finite_support_numericallyFinite R M ((Y.supportRead m).1 hm)
  obtain ⟨readGraph,hL⟩ := Y.numbered_fixed_row_graph R M ha hm hG F hF W meet
  have single (i x y : GenericModel BP F hF) (ex : ordEdge V W readGraph i x)
      (ey : ordEdge V W readGraph i y) : x=y := by
    obtain ⟨ξ,l,_,hx,hix,hx'⟩ := (hL i x).1 ex
    obtain ⟨ζ,j,_,hy,hiy,hy'⟩ := (hL i y).1 ey
    have e : l=j := E.map.injective (hix.symm.trans hiy)
    subst j
    have ec : ξ.val=ζ.val := (pair_inj R M (hG.one _ _ l hx hy)).2
    exact hx'.trans ((congrArg (fun t => val (row a ha t)) (Subtype.ext ec)).trans hy'.symm)
  obtain ⟨C,hC,hgC⟩ := coded_image_bijection V W hg
  have onto (x : GenericModel BP F hF) (hx : V x C) :
      ∃ j, V j (val (ck n)) ∧ ordEdge V W readGraph j x := by
    obtain ⟨i,hi,hix⟩ := hgC.onto x hx
    have hi' : V i (E.map (omega R M)) := hω.symm ▸ hi
    obtain ⟨t,_,rfl⟩ := E.lift_member (omega R M) i hi'
    obtain ⟨ξ,rfl⟩ := hB x (hC x hx)
    have ht := Y.protected_native_values R M hκ κne below F hF a ha f hm hSupp hgFn t ξ
      ((rankGraph_edge_iff V W _ _ _).2 hix)
    obtain ⟨j,hj,he⟩ := hG.total _ ht
    exact ⟨val (ck j),(E.mem_iff _ _).2 hj,(hL _ _).2 ⟨ξ,j,ht,he,rfl,rfl⟩⟩
  have hn' : CodedOrdinal R n :=
    CodedOrdinal.member R M (NativeTarski.coded_omega R M) hn
  obtain ⟨J,hJ⟩ := injection_of_partial_ordinal_cover V W (E.codedOrdinal_map R V hn') single onto
  obtain ⟨T,hT⟩ := coded_compose V W hgC.toCodedInjection hJ
  have mn : V (E.map n) (omega V W) := hω ▸ (E.mem_iff _ _).2 hn
  exact no_owned_omega_into_internal_nat V W (E.map n) mn ⟨T,hT⟩

#print axioms ExactSystem.original_row_no_omega
end
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableEaston.Original
