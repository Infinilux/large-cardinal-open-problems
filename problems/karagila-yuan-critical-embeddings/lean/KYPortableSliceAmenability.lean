import KYPortableSliceGraph
import KYSyntacticSeedMeasure

/-! Evaluate the actual replacement-built, hereditarily symmetric image
graph in the source generic term model and restrict exactly to its own
power set of κ. The literal tail-slice table and its evaluation comparison
are kept explicit, rather than assumed as an internal lift graph. -/

set_option Elab.async false
set_option maxHeartbeats 2100000

namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableSlice

open InternalLos InternalZF InternalFoundation InternalSeed KYGroundModel ZFSyntax
open KYForcingNames.Atomic (GenericOver)

noncomputable section
universe u v
variable {A : Type u} {B : Type v} (R : A → A → Prop) (M : WModelOfZF R)
variable (Q G I C Act t : A)
local notation "z₀" => InternalOmega.zero R M
local notation "d" => nativeValues R M Q G I C Act
local notation "P₀" => Cond R nativeLanguage d
local notation "A₀" => HSCode R nativeLanguage d
local instance : Fact (CodeLaws R (codeLanguage nativeHSGuard)
    (codeValues Q (canonicalTags R M) ![G,I,C,Act,z₀])) := ⟨native_code_laws R M Q G I C Act⟩
local notation "B₀" => codeFrame R nativeLanguage d (native_code_laws R M Q G I C Act)
local instance : Preorder P₀ := codePreorder R nativeLanguage d (native_code_laws R M Q G I C Act)

theorem exists_owned_image_graph
    (ht : R t Q) (hTop : ∀ p, R p Q → le R p t)
    (hFix : ∀ g, R g G → PortableMove.CondMove R M Act g t t)
    (hSupport : MeetSupports R M G I C)
    (F : Set P₀) (hF : GenericOver (obligations B₀) F)
    (meet : ∀ y : A, (∀ p : P₀, ∃ q≤p, R q.val y) → ∃ q∈F, R q.val y)
    (ZFV : WModelOfZF (genericMem B₀ F hF))
    (root : A₀) (L : A)
    (tab : OwnedTable R M Q root.val L)
    (hSlice : ∀ p a b, R (pair R M p a) root.val → R (pair R M a b) L →
      ClosedHS R M b Q G I C Act z₀)
    (hEq : ∀ g, R g G → EquivariantRows R M Q Act z₀ root.val L g)
    (map : GenericModel B₀ F hF → GenericModel B₀ F hF)
    (hRead : ∀ (p : P₀), p∈F → ∀ a b : A₀, R (pair R M p.val a.val) root.val →
      R (pair R M a.val b.val) L → classOf B₀ F hF b=map (classOf B₀ F hF a)) :
    ∃ w : GenericModel B₀ F hF, ∀ a b,
      InternalSeed.Edge (genericMem B₀ F hF) ZFV w a b ↔
        genericMem B₀ F hF a (classOf B₀ F hF root) ∧ b=map a := by
  let val := classOf B₀ F hF
  let V := GenericModel B₀ F hF
  let S := genericMem B₀ F hF
  obtain ⟨x,hx⟩ := exists_slice_root R M Q t root.val L tab
  have hxHS := slice_root_closedHS R M ht hFix hSupport tab hx
    ((native_iff_closedHS R M Q G I C Act _).mp root.property) hSlice hEq
  let w : A₀ := ⟨x,(native_iff_closedHS R M Q G I C Act _).mpr hxHS⟩
  have eval (r : A₀) (y : V) : S y (val r) ↔
      ∃ p∈F, ∃ b : A₀, R (pair R M p.val b.val) r.val ∧ y=val b :=
    root_eval_atomic_ground R M nativeHSGuard Q (canonicalTags R M) ![G,I,C,Act,z₀] r
      (fun p a e => native_HSCode_child R M Q G I C Act r a ⟨p.val,p.property,e⟩) F hF meet y
  let pr := pairHS R M Q G I C Act t ht hFix hSupport
  have pairRead (a b : A₀) : val (pr a b)=pair S ZFV (val a) (val b) :=
    pairHS_eval R M Q G I C Act t ht hFix hSupport hTop F hF meet ZFV a b
  have nameA (p : P₀) (a : A) (ha : R (pair R M p.val a) root.val) :
      realize R nativeLanguage.hs (extend a d) :=
    native_HSCode_child R M Q G I C Act root a ⟨p.val,p.property,ha⟩
  have nameB (p : P₀) (a b : A) (ha : R (pair R M p.val a) root.val) (hb : R (pair R M a b) L) :
      realize R nativeLanguage.hs (extend b d) :=
    (native_iff_closedHS R M Q G I C Act b).mpr (hSlice p.val a b ha hb)
  refine ⟨val w,fun a b => ?_⟩
  change S (pair S ZFV a b) (val w) ↔ S a (val root) ∧ b=map a
  constructor
  · intro he
    obtain ⟨p,hp,c,hc,hVal⟩ := (eval w _).mp he
    obtain ⟨a',b',ha,hb,he⟩ := (edge_rows R M hx p.val c.val).mp hc
    let u : A₀ := ⟨a',nameA p a' ha⟩
    let v : A₀ := ⟨b',nameB p a' b' ha hb⟩
    have hc' : c=pr u v := Subtype.ext he
    have hp' := hVal.trans ((congrArg val hc').trans (pairRead u v))
    obtain ⟨ha',hb'⟩ := pair_inj S ZFV hp'
    exact ⟨(eval root a).mpr ⟨p,hp,u,ha,ha'⟩,(hb'.trans (hRead p hp u v ha hb)).trans (congrArg map ha'.symm)⟩
  · rintro ⟨ha,hb⟩
    obtain ⟨p,hp,u,hu,he⟩ := (eval root a).mp ha
    obtain ⟨b',hb',_⟩ := tab.total p.val u.val hu
    let v : A₀ := ⟨b',nameB p u.val b' hu hb'⟩
    have hEq' := hRead p hp u v hu hb'
    refine (eval w _).mpr ⟨p,hp,pr u v,(edge_rows R M hx _ _).mpr ⟨u.val,v.val,hu,hb',rfl⟩,?_⟩
    exact (congrArg₂ (pair S ZFV) he (hb.trans ((congrArg map he).trans hEq'.symm))).trans (pairRead u v).symm

theorem seed_cut_of_owned_image_rows
    (ht : R t Q) (hTop : ∀ p, R p Q → le R p t)
    (hFix : ∀ g, R g G → PortableMove.CondMove R M Act g t t)
    (hSupport : MeetSupports R M G I C)
    (F : Set P₀) (hF : GenericOver (obligations B₀) F)
    (meet : ∀ y : A, (∀ p : P₀, ∃ q≤p, R q.val y) → ∃ q∈F, R q.val y)
    (ZFV : WModelOfZF (genericMem B₀ F hF))
    (root : A₀) (L : A)
    (tab : OwnedTable R M Q root.val L)
    (hSlice : ∀ p a b, R (pair R M p a) root.val → R (pair R M a b) L →
      ClosedHS R M b Q G I C Act z₀)
    (hEq : ∀ g, R g G → EquivariantRows R M Q Act z₀ root.val L g)
    (S' : B → B → Prop) (K : GenericModel B₀ F hF) (σ : B)
    (j : GenericModel B₀ F hF → B) (code : B → GenericModel B₀ F hF)
    (domainExact : classOf B₀ F hF root=power (genericMem B₀ F hF) ZFV K)
    (hRead : ∀ (p : P₀), p∈F → ∀ a b : A₀, R (pair R M p.val a.val) root.val →
      R (pair R M a.val b.val) L → classOf B₀ F hF b=code (j (classOf B₀ F hF a)))
    (seedRead : ∀ y, S' σ (j y) ↔ genericMem B₀ F hF (code σ) (code (j y))) :
    ∃ U : GenericModel B₀ F hF, ∀ a,
      genericMem B₀ F hF a U ↔ sub (genericMem B₀ F hF) a K ∧ S' σ (j a) := by
  let S := genericMem B₀ F hF
  obtain ⟨g,hg⟩ := exists_owned_image_graph R M Q G I C Act t ht hTop hFix hSupport
    F hF meet ZFV root L tab hSlice hEq (code ∘ j) hRead
  have eq (a b : GenericModel B₀ F hF) : InternalSeed.Edge S ZFV g a b ↔
      sub S a K ∧ b=code (j a) :=
    (hg a b).trans ((domainExact ▸ mem_power S ZFV K a).and Iff.rfl)
  exact seed_cut S ZFV S' j K σ (ownedSeedTest_of_exact_graph S ZFV S' j K σ code seedRead g eq)

#print axioms exists_owned_image_graph
#print axioms seed_cut_of_owned_image_rows
end
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableSlice

