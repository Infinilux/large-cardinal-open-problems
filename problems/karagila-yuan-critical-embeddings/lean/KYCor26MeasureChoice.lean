import KYPortableCollapsePrepared
import KYCor26SupportedDecisions
import KYOriginal33PreserveCard
import KYOriginal31PureNegative

/-! An actual table of witnesses below a given condition, labelled by
the support of the witness. There is no need for a symmetric sequence
enumerating the supports themselves. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableCheck
open InternalLos InternalZF InternalFoundation KYGroundModel ZFSyntax GroundDischarge GroundHS
open KYForcingNames.Atomic (GenericOver)
open scoped Classical
set_option Elab.async false
set_option quotPrecheck false
set_option maxHeartbeats 1400000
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
local instance : Fact (CodeLaws R nativeLanguage d) := ⟨Laws⟩
variable (ht : R top Q) (j₀ : A) (hj₀ : R j₀ I)
variable (fixedTop : ∀ g, R g G → PortableMove.CondMove R M Act g top top)
local notation "ck" => literalCheck R M Q G I Inc Act top ht j₀ hj₀ fixedTop

open PortableMeasure
open UltrapowerChoiceSentence (relationTotalAt)

theorem realize_relationTotal_model {X : Type u} (S : X → X → Prop) (N : WModelOfZF S)
    (ρ : Fin 2 → X) :
    realize S (relationTotalAt 1 0) ρ ↔
      ∀ i, S i (ρ 1) → ∃ y, edge S N (ρ 0) i y := by
  simp only [relationTotalAt,realize_model_boundedAll,realize,realize_pairMemAt_any S N,edge]
  rfl

theorem small_native_supported_on_large {K U δ J : A}
    (hU : CompleteMeasure R M K U) (hδ : R δ K)
    (num : CodedInjection R M (product R M Q I) δ J)
    (htop : ∀ p, R p Q → le R p top)
    (through : ∀ p : P₀, ∃ F : Set P₀, p∈F ∧ ∃ f : GenericOver (obligations B₀) F,
      GroundDenseMeeting R M Q G I Inc Act F ∧ WModelOfZF (genericMem B₀ F f))
    (F : Set P₀) (f : GenericOver (obligations B₀) F)
    (meet : GroundDenseMeeting R M Q G I Inc Act F)
    (W : WModelOfZF (genericMem B₀ F f))
    (a : A₀) {D : A} (pool : PortableBucket.DescPool R M Q a.val D)
    (total : ∀ i, genericMem B₀ F f i (classOf B₀ F f (ck K)) →
      ∃ y, edge (genericMem B₀ F f) W (classOf B₀ F f a) i y) :
    let V := genericMem B₀ F f
    let val := classOf B₀ F f
    ∃ B m, R B U ∧ R m I ∧ ∀ i, V i (val (ck B)) →
      ∃ y : A₀, R y.val D ∧ PortableBucket.Fixed R M Q G Inc Act z₀ m y.val ∧
       edge V W (val a) i (val y) := by
  let Φ : Formula 2 := relationTotalAt 1 0
  let ψ : Formula 3 := pairMemAt 0 1 2
  let V := genericMem B₀ F f
  let val := classOf B₀ F f
  let e := literalCheck_endExtension R M Q G I Inc Act top ht htop j₀ hj₀ fixedTop F f meet
  have hΦ := (realize_relationTotal_model V W (val ∘ ![a,ck K])).2 total
  obtain ⟨p₀,hp₀,hp⟩ := (truth B₀ F f Φ ![a,ck K]).2 hΦ
  obtain ⟨T,hT⟩ := owned_supported_decisions R M Q G I Inc Act top ht j₀ hj₀ fixedTop K D p₀ a pool
  have dec (q : A) (hq : R q Q) (i : A) (hi : R i K) :
      ∃ p m, R p Q ∧ R m I ∧ sub R q p ∧ edge R M T (pair R M p m) i := by
    let p : P₀ := ⟨q,hq⟩
    by_cases comp : ∃ r : P₀, r≤p ∧ r≤p₀
    · obtain ⟨r,hr,hr₀⟩ := comp
      obtain ⟨F',hr',f',meet',W'⟩ := through r
      let V' := genericMem B₀ F' f'
      let val' := classOf B₀ F' f'
      let e' := literalCheck_endExtension R M Q G I Inc Act top ht htop j₀ hj₀ fixedTop F' f' meet'
      have h := (truth B₀ F' f' Φ ![a,ck K]).1
        ⟨r,hr',force_mono B₀ Φ ![a,ck K] hr₀ hp⟩
      obtain ⟨y,hy⟩ := (realize_relationTotal_model V' W' _).1 h (val' (ck i)) ((e'.mem_iff _ _).2 hi)
      obtain ⟨c,hc,eq⟩ := PortableBucket.output_has_descendant_name R M Q G I Inc Act F' f'
        meet' W' a (val' (ck i)) y hy
      have hcHS := (PortableSlice.native_iff_closedHS R M Q G I Inc Act c.val).1 c.property
      have loc := (closedHS_iff_every_internal_descendant R M c.val Q G I Inc Act z₀).1
        hcHS c.val (fun _ h _ => h)
      obtain ⟨m,hm,hfix⟩ := (PortableMove.uniformSym_exact R M c.val Q G I Inc Act z₀).1 loc.2
      change y=val' c at eq
      subst y
      have hy' : realize V' ψ (val' ∘ ![a,ck i,c]) :=
        (realize_pairMemAt_any V' W' 0 1 2 _).2 hy
      obtain ⟨t,ht',hT'⟩ := (truth B₀ F' f' ψ ![a,ck i,c]).2 hy'
      obtain ⟨s,_,hsr,hst⟩ := f'.directed hr' ht'
      exact ⟨s.val,m,s.property,hm,(realize_subAt R 1 0 _).1 (hsr.trans hr),
        (hT s m i).2 ⟨hm,hi,.inr ⟨c,(pool _).2 hc,hfix,force_mono B₀ ψ ![a,ck i,c] hst hT'⟩⟩⟩
    · exact ⟨q,j₀,hq,hj₀,fun _ h => h,(hT p j₀ i).2 ⟨hj₀,hi,.inl comp⟩⟩
  obtain ⟨X,hX,dense⟩ := small_ground_support_dense R M hU hδ num dec
  obtain ⟨p,hp',hpX⟩ := meet X (fun q => by
    obtain ⟨r,hr,hrq,h⟩ := dense q.val q.property
    exact ⟨⟨r,hr⟩,(realize_subAt R 1 0 _).2 hrq,h⟩)
  obtain ⟨m,hm,B,hB,all⟩ := ((hX _).1 hpX).2
  obtain ⟨s,_,hs,hsp⟩ := f.directed hp' hp₀
  refine ⟨B,m,hB,hm,?_⟩
  intro i hi
  obtain ⟨j,hj,rfl⟩ := e.lift_member B i hi
  rcases ((hT p m j).1 (all j hj)).2.2 with impossible|⟨y,hy,fix,h⟩
  · exact (impossible ⟨s,hs,hsp⟩).elim
  · exact ⟨y,hy,fix,(realize_pairMemAt_any V W 0 1 2 _).1
      ((truth B₀ F f ψ ![a,ck j,y]).1 ⟨p,hp',h⟩)⟩

#print axioms small_native_supported_on_large
end
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableCheck
