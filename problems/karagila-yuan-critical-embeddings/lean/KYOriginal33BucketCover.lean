import KYOriginal33BucketEval
import KYOriginal33BucketEnumTable
import KYPortableCollapsePrepared

namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableCheck
open InternalLos InternalZF InternalFoundation KYGroundModel ZFSyntax GroundDischarge GroundHS
open PortableSlice
open KYGroundModel.PortableMeasure (NamedChoice)
open KYForcingNames.Atomic (GenericOver)
open scoped Classical
set_option Elab.async false
set_option quotPrecheck false
set_option maxHeartbeats 1100000
set_option maxRecDepth 10000
universe u
noncomputable section
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)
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
variable (fixedTop : ∀ g, R g G → PortableMove.CondMove R M Act g top top)
variable (hSupp : MeetSupports R M G I Inc)
local notation "ck" => literalCheck R M Q G I Inc Act top ht j₀ hj₀ fixedTop
theorem any_root_member_has_supported_name
    (F : Set P₀) (hF : GenericOver (obligations B₀) F)
    (meet : ∀ E : A, (∀ p : P₀, ∃ q≤p, R q.val E) → ∃ q∈F, R q.val E)
    (a : A₀) (x : GenericModel B₀ F hF) (hx : genericMem B₀ F hF x (classOf B₀ F hF a)) :
    ∃ s, R s I ∧ ∃ y : A₀, ChildSupported R M Q G Inc Act z₀ a.val s y.val ∧ x=classOf B₀ F hF y := by
  obtain ⟨p,_,y,he,rfl⟩ := (root_eval_atomic_ground R M nativeHSGuard Q (canonicalTags R M)
    ![G,I,Inc,Act,z₀] a
    (fun p y hp => native_HSCode_child R M Q G I Inc Act a y ⟨p.val,p.property,hp⟩)
    F hF meet x).1 hx
  have hY := (native_iff_closedHS R M Q G I Inc Act y.val).1 y.property
  have sy := ((closedHS_iff_every_internal_descendant R M y.val Q G I Inc Act z₀).1 hY
    y.val (fun _ ha _ => ha)).2
  obtain ⟨s,hs,sym⟩ := (PortableMove.uniformSym_exact R M y.val Q G I Inc Act z₀).1 sy
  exact ⟨s,hs,y,⟨⟨p.val,p.property,he⟩,sym⟩,rfl⟩

include ht htop j₀ hj₀ fixedTop hSupp in
theorem actual_named_bucket
    (F : Set P₀) (hF : GenericOver (obligations B₀) F)
    (meet : ∀ E : A, (∀ p : P₀, ∃ q≤p, R q.val E) → ∃ q∈F, R q.val E)
    (MW : WModelOfZF (genericMem B₀ F hF))
    (a g : A₀) {s b L β : A} (hβ : CodedOrdinal R β)
    (hLone : ∀ e e' j, ordEdge R M L e j → ordEdge R M L e' j → e=e')
    (hTot : ∀ k : A₀, ChildSupported R M Q G Inc Act z₀ a.val s k.val →
      ∃ j, R j β ∧ ordEdge R M L (pair R M top k.val) j)
    (hb : TopBucket R M Q G Inc Act z₀ a.val s top b) (hg : EnumRoot R M top L b g.val) :
    let S := genericMem B₀ F hF
    let vm := classOf B₀ F hF
    ∃ C : GenericModel B₀ F hF,
      CodedOrdinal S (vm (ck β)) ∧
      (∀ i x y, ordEdge S MW (vm g) i x → ordEdge S MW (vm g) i y → x=y) ∧
      (∀ y, S y C ↔ S y (vm a) ∧ ∃ k : A₀, ChildSupported R M Q G Inc Act z₀ a.val s k.val ∧ y=vm k) ∧
      (∀ y, S y C → ∃ i, S i (vm (ck β)) ∧ ordEdge S MW (vm g) i y) := by
  dsimp only
  let S := genericMem B₀ F hF
  let vm := classOf B₀ F hF
  let W := GenericModel B₀ F hF
  let e := literalCheck_endExtension R M Q G I Inc Act top ht htop j₀ hj₀ fixedTop F hF meet
  have read := supported_enum_matches R M Q G I Inc Act top ht htop j₀ hj₀ fixedTop hSupp
    F hF meet MW a g hb hg
  have uniq (i x y : W) (h₁ : ordEdge S MW (vm g) i x) (h₂ : ordEdge S MW (vm g) i y) : x=y := by
    obtain ⟨k,j,_,hj,ei,ex⟩ := (read i x).1 h₁
    obtain ⟨k',j',_,hj',ei',ey⟩ := (read i y).1 h₂
    have ej := e.map.injective (ei.symm.trans ei')
    subst j'
    have he := hLone _ _ _ hj hj'
    have ek : k=k' := Subtype.ext (pair_inj R M he).2
    exact ex.trans ((congrArg vm ek).trans ey.symm)
  let φ : Def S (fun y => ∃ q, S q (vm (ck β)) ∧ ordEdge S MW (vm g) q y) :=
    ⟨2,.ex ((Formula.mem 0 2).and (pairMemAt 3 0 1)),![vm (ck β),vm g],fun y => by
      change (∃ x : W, S x (vm (ck β)) ∧ realize S (pairMemAt (3 : Fin 4) 0 1)
        (extend x (extend y (![vm (ck β),vm g] : Fin 2 → W)))) ↔ _
      exact exists_congr (fun x => Iff.rfl.and
        (realize_pairMemAt_any S MW 3 0 1 (extend x (extend y ![vm (ck β),vm g]))))⟩
  let C := sep S MW (vm a) φ
  have hC := mem_sep S MW (vm a) φ
  refine ⟨C,e.codedOrdinal_map R S hβ,uniq,fun y => (hC y).trans (Iff.rfl.and ?_),
    fun y hy => ((hC y).1 hy).2⟩
  constructor
  · rintro ⟨i,_,hi⟩
    obtain ⟨k,_,hk,_,_,ey⟩ := (read i y).1 hi
    exact ⟨k,hk,ey⟩
  · rintro ⟨k,hk,ey⟩
    obtain ⟨j,hj,he⟩ := hTot k hk
    exact ⟨vm (ck j),(e.mem_iff _ _).2 hj,(read _ y).2 ⟨k,j,hk,he,rfl,ey⟩⟩

#print axioms any_root_member_has_supported_name
#print axioms actual_named_bucket
end
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableCheck
