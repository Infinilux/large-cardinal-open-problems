import KYCor26LiteralBucketEval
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
open KYGroundModel.PortableMeasure (Graph)

include ht htop j₀ hj₀ fixedTop hSupp in
/-- The exact range of one support bucket admits an owned ordinal
surjection in W. The pool can contain non-HS objects: only the literal
HS names in D fixed by the given subgroup enter this bucket. No other
subgroup, ordinal enumeration, or action on buckets is assumed. -/
theorem actual_literal_bucket_enumeration
    (F : Set P₀) (hF : GenericOver (obligations B₀) F)
    (meet : ∀ E : A, (∀ p : P₀, ∃ q≤p, R q.val E) → ∃ q∈F, R q.val E)
    (MW : WModelOfZF (genericMem B₀ F hF))
    (AC : NamedChoice R M) (D m : A) (hm : R m I) :
    let V := genericMem B₀ F hF
    let vm := classOf B₀ F hF
    ∃ β g B : GenericModel B₀ F hF, CodedOrdinal V β ∧ Graph V MW g β B ∧
      (∀ y, V y B ↔ ∃ x : A₀, PoolSelected R M Q G I Inc Act D m x.val ∧ y=vm x) ∧
      ∀ y, V y B → ∃ i, V i β ∧ ordEdge V MW g i y := by
  dsimp only
  let V := genericMem B₀ F hF
  let vm := classOf B₀ F hF
  let W := GenericModel B₀ F hF
  let E := literalCheck_endExtension R M Q G I Inc Act top ht htop j₀ hj₀ fixedTop F hF meet
  obtain ⟨b,hb⟩ := exists_pool_bucket R M Q G I Inc Act D m top
  let bb : A₀ := ⟨b,(native_iff_closedHS R M Q G I Inc Act b).2
    (pool_bucket_closedHS R M Q G I Inc Act top ht fixedTop hm hb)⟩
  obtain ⟨O,hO,lin⟩ := coded_wellOrder_of_namedChoice R M AC b
  obtain ⟨β,L,hL⟩ := internal_orderType_exists R M hO lin
  obtain ⟨g,hg⟩ := exists_enumRoot R M hL (pool_bucket_labelled R M ht hb)
  let gg : A₀ := ⟨g,(native_iff_closedHS R M Q G I Inc Act g).2
    (pool_enumRoot_closedHS R M Q G I Inc Act top ht j₀ hj₀ fixedTop hSupp hm hb hg)⟩
  have hβ : CodedOrdinal R β := ⟨hL.target_transitive,internal_orderType_target_linear R M lin hL⟩
  have read := pool_enum_member_matches R M Q G I Inc Act top ht htop j₀ hj₀ fixedTop hSupp
    F hF meet MW gg hb hg
  have bRead := pool_bucket_member_matches R M Q G I Inc Act top ht htop F hF meet bb hb
  have hMem (i : A) (hi : R i β) : V (vm (ck i)) (vm (ck β)) :=
    (E.mem_iff i β).2 hi
  have label (k : A₀) (hk : PoolSelected R M Q G I Inc Act D m k.val) :
      R (pair R M top k.val) b :=
    (poolBucket_entry R M hb top k.val).2 ⟨rfl,hk⟩
  refine ⟨vm (ck β),vm gg,vm bb,E.codedOrdinal_map R V hβ,⟨?_,?_,?_⟩,bRead,?_⟩
  · intro i hi
    obtain ⟨j,hj,eq⟩ := E.lift_member β i hi
    change vm (ck j)=i at eq
    subst i
    obtain ⟨p,hp,edge⟩ := hL.onto j hj
    obtain ⟨y,hy,ep⟩ := (hb p).1 hp
    let yy : A₀ := ⟨y,(native_iff_closedHS R M Q G I Inc Act y).2 hy.2.1⟩
    exact ⟨vm yy,(bRead _).2 ⟨yy,hy,rfl⟩,(read _).2 ⟨yy,j,hy,ep ▸ edge,rfl⟩⟩
  · intro p hp
    obtain ⟨y,j,hy,edge,eq⟩ := (read p).1 hp
    exact ⟨vm (ck j),vm y,hMem j (hL.edge_read R M edge).2,(bRead _).2 ⟨y,hy,rfl⟩,eq⟩
  · intro i x y hx hy
    obtain ⟨k,j,hk,he,eq⟩ := (read (pair V MW i x)).1 hx
    obtain ⟨k',j',hk',he',eq'⟩ := (read (pair V MW i y)).1 hy
    obtain ⟨ei,ex⟩ := pair_inj V MW eq
    obtain ⟨ei',ey⟩ := pair_inj V MW eq'
    have ej : j=j' := E.map.injective (ei.symm.trans ei')
    subst j'
    have pk := label k hk
    have pk' := label k' hk'
    have same : pair R M top k.val=pair R M top k'.val := by
      rcases lin _ _ pk pk' with h|lt|gt
      · exact h
      · exact (InternalOmega.not_self R M j ((hL.order _ _ _ _ he he').2 lt)).elim
      · exact (InternalOmega.not_self R M j ((hL.order _ _ _ _ he' he).2 gt)).elim
    have ek : k=k' := Subtype.ext (pair_inj R M same).2
    exact ex.trans ((congrArg vm ek).trans ey.symm)
  · intro y hy
    obtain ⟨k,hk,eq⟩ := (bRead y).1 hy
    obtain ⟨j,hj,edge⟩ := hL.total _ (label k hk)
    exact ⟨vm (ck j),hMem j hj,(read _).2 ⟨k,j,hk,edge,congrArg (pair V MW _) eq⟩⟩

#print axioms actual_literal_bucket_enumeration
end
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableCheck
