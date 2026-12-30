import KYOriginal33TripleForceGraph
import KYOriginal33PreserveCard
import KYSyntacticPreparedEndpoint

/-! Exact pure forcing predicate for a graph edge whose two coordinates
are the check names of actual ground objects. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableCheck
open InternalLos InternalZF InternalFoundation KYGroundModel ZFSyntax GroundDischarge GroundHS
open KYForcingNames.Atomic (GenericOver)
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 780000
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
variable (ht : R top Q) (j₀ : A) (hj₀ : R j₀ I)
variable (fixedTop : ∀ g, R g G → PortableMove.CondMove R M Act g top top)
local notation "ck" => literalCheck R M Q G I Inc Act top ht j₀ hj₀ fixedTop
open CriticalSentenceParts (arrowAt)
open PortableSlice
open KYGroundModel.PortableMeasure (NamedChoice)

theorem no_large_surjection_from_dedekind_finite_row
    (htop : ∀ p, R p Q → le R p top) (hSupp : PortableSlice.MeetSupports R M G I Inc)
    (AC : NamedChoice R M)
    (through : ∀ q : P₀, ∃ F : Set P₀, q∈F ∧ ∃ f : GenericOver (obligations B₀) F,
      GroundDenseMeeting R M Q G I Inc Act F ∧ WModelOfZF (genericMem B₀ F f))
    (F : Set P₀) (hF : GenericOver (obligations B₀) F)
    (meet : GroundDenseMeeting R M Q G I Inc Act F)
    (N : WModelOfZF (genericMem B₀ F hF))
    {K B JI JQ JO Sq : A}
    (hK : CodedOrdinal R K) (hB : CodedInitial R M B) (hKB : R K B)
    (hI : CodedInjection R M I K JI) (hQ : CodedInjection R M Q K JQ)
    (hΩ : CodedInjection R M (InternalOmega.omega R M) K JO)
    (hSq : CodedInjection R M (product R M K K) K Sq)
    (a f c : A₀) :
    let S := genericMem B₀ F hF
    let vm := classOf B₀ F hF
    (¬ ∃ j, CodedInjection S N (InternalOmega.omega S N) (vm a) j) →
    InternalSeed.FunctionCode S N (vm f) (vm a) (vm c) →
    (∀ b, R b B → ∃ x, S x (vm a) ∧ InternalSeed.Edge S N (vm f) x (vm (ck b))) → False := by
  dsimp only
  intro noω hFn hOnto
  let S := genericMem B₀ F hF
  let vm := classOf B₀ F hF
  let Θ := arrowAt (0 : Fin 3) 1 2
  let γ : Fin 3 → A₀ := ![f,a,c]
  obtain ⟨p₀,hp₀,hp⟩ := (truth B₀ F hF Θ γ).2
    ((InternalSeed.realize_arrowAt_any S N 0 1 2 (vm ∘ γ)).2 hFn)
  obtain ⟨D,L,E,oD,etot,echar,lab,_,labelOne⟩ :=
    exists_owned_original_support_enumerations R M AC Q G Inc Act z₀ a.val top I ht
  have eHS (s g : A) (h : ordEdge R M E s g) : realize R nativeLanguage.hs (extend g d) := by
    obtain ⟨hs,b,hb,hg⟩ := (echar s g).1 h
    exact (native_iff_closedHS R M Q G I Inc Act g).2
      (supported_enumRoot_closedHS R M Q G I Inc Act top ht j₀ hj₀ fixedTop hSupp a hs hb hg)
  have eOne (s g g' : A) (h : ordEdge R M E s g) (h' : ordEdge R M E s g') : g=g' := by
    obtain ⟨_,b,hb,hg⟩ := (echar s g).1 h
    obtain ⟨_,b',hb',hg'⟩ := (echar s g').1 h'
    have eb := ext R M b' b (fun w => (hb' w).trans (hb w).symm)
    subst b'
    exact ext R M g g' (fun w => (hg w).trans (hg' w).symm)
  have buck (F' : Set P₀) (f' : GenericOver (obligations B₀) F')
      (meet' : GroundDenseMeeting R M Q G I Inc Act F')
      (N' : WModelOfZF (genericMem B₀ F' f')) (s : A) (g : A₀) (he : ordEdge R M E s g.val) :=
    (actual_named_bucket R M Q G I Inc Act top ht htop j₀ hj₀ fixedTop hSupp F' f' meet' N' a g
      oD labelOne (fun y hy => lab s y.val ((echar s g.val).1 he).1 hy)
      ((echar s g.val).1 he).2.choose_spec.1 ((echar s g.val).1 he).2.choose_spec.2)
  obtain ⟨H,hH⟩ := exists_ground_bucket_probe_graph R M Q G I Inc Act top ht j₀ hj₀ fixedTop
    E B p₀ a (ck D) f eHS
  refine no_deciding_triples_onto_successor R M hK hB hKB hI hQ hΩ hSq (H:=H) ?_ ?_
  · intro u b b' h h'
    obtain ⟨_,_,s,q,k,g,hu,hq,he,hForce⟩ := (hH u b).1 h
    obtain ⟨_,_,s',q',k',g',hu',_,he',hForce'⟩ := (hH u b').1 h'
    obtain ⟨es,e'⟩ := pair_inj R M (hu.symm.trans hu')
    obtain ⟨eq,ek⟩ := pair_inj R M e'
    have eq' : q=q' := Subtype.ext eq
    subst s' q' k'
    have eg : g=g' := Subtype.ext (eOne s g.val g'.val he he')
    subst g'
    obtain ⟨F',hq',f',meet',N'⟩ := through q
    let S' := genericMem B₀ F' f'
    let vm' := classOf B₀ F' f'
    obtain ⟨_,oD',single,_,_⟩ := buck F' f' meet' N' s g he
    have hf' : InternalSeed.FunctionCode S' N' (vm' f) (vm' a) (vm' c) :=
      (InternalSeed.realize_arrowAt_any S' N' 0 1 2 (vm' ∘ γ)).1
        ((truth B₀ F' f' Θ γ).1 ⟨q,hq',force_mono B₀ Θ γ hq hp⟩)
    have eval (β : A) (hh : Force B₀ bucketDecision q ![a,ck D,g,f,ck k,ck β]) :
        BucketValue S' N' (vm' a) (vm' (ck D)) (vm' g) (vm' f) (vm' (ck k)) (vm' (ck β)) :=
      (realize_bucketValueAt S' N' 0 1 2 3 4 5 (vm' ∘ ![a,ck D,g,f,ck k,ck β])).1
        ((truth B₀ F' f' bucketDecision ![a,ck D,g,f,ck k,ck β]).1 ⟨q,hq',hh⟩)
    exact literalCheck_eval_injective R M Q G I Inc Act top ht htop j₀ hj₀ fixedTop F' f'
      (BucketValue.unique S' N' oD' single hf'.single (eval b hForce) (eval b' hForce'))
  · intro b hb
    obtain ⟨x,hx,ed⟩ := hOnto b hb
    obtain ⟨s,hs,y,hy,ey⟩ := any_root_member_has_supported_name R M Q G I Inc Act F hF meet a x hx
    obtain ⟨g,hg⟩ := etot s hs
    let gg : A₀ := ⟨g,eHS s g hg⟩
    obtain ⟨C,oD',sG,char,cov⟩ := buck F hF meet N s gg hg
    have hC := (char x).2 ⟨hx,y,hy,ey⟩
    obtain ⟨k,hk,hVal⟩ := exists_bucketValue S N oD' sG noω hx (cov x hC) ed
    let e := literalCheck_endExtension R M Q G I Inc Act top ht htop j₀ hj₀ fixedTop F hF meet
    have eΩ := e.omega_map R S M N
    obtain ⟨n,hn,en⟩ := e.lift_member (InternalOmega.omega R M) k (eΩ.symm ▸ hk)
    change vm (ck n)=k at en
    subst k
    let ρ : Fin 6 → A₀ := ![a,ck D,gg,f,ck n,ck b]
    obtain ⟨p,hpF,hForce⟩ := (truth B₀ F hF bucketDecision ρ).2
      ((realize_bucketValueAt S N 0 1 2 3 4 5 (vm ∘ ρ)).2 hVal)
    obtain ⟨q,_,hq,hqp⟩ := hF.directed hp₀ hpF
    refine ⟨s,q.val,n,hs,q.property,hn,(hH _ _).2 ⟨?_,hb,?_⟩⟩
    · exact (pair_mem_product R M _ _ _ _).2 ⟨hs,(pair_mem_product R M _ _ _ _).2 ⟨q.property,hn⟩⟩
    · exact ⟨s,q,n,gg,rfl,hq,hg,force_mono B₀ bucketDecision ρ hqp hForce⟩

#print axioms no_large_surjection_from_dedekind_finite_row
end
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableCheck
