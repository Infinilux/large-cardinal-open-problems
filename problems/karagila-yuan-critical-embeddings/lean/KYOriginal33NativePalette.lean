import KYOriginal33OwnedPaletteDense
import KYOriginal33PreserveCard
import KYPortableNativeGeneric

/-! Apply a short palette to the literal forcing truth of a purported
surjection. The new generic is on the same native force/set of names;
no intermediate ordinary extension or transitive ground is supplied. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableCheck
open InternalLos InternalZF KYGroundModel ZFSyntax GroundDischarge GroundHS
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option quotPrecheck false
universe u v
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
variable (htop : ∀ p, R p Q → le R p top)
local notation "ck" => literalCheck R M Q G I Inc Act top ht j₀ hj₀ fixedTop
open KYForcingNames.Atomic (GenericOver)
open CriticalSentenceParts (arrowAt)
open UltrapowerSentence (ontoAt)

private theorem realize_onto_local {X : Type v} (S : X → X → Prop) (N : WModelOfZF S)
    {n} (f a b : Fin n) (ρ : Fin n → X) :
    realize S (ontoAt f a b) ρ ↔
      ∀ y, S y (ρ b) → ∃ x, S x (ρ a) ∧ InternalSeed.Edge S N (ρ f) x y := by
  simp only [ontoAt,realize_model_boundedAll S,realize_model_boundedEx S,
    realize_pairMemAt_any S N,InternalSeed.Edge]
  rfl

include htop in
theorem native_no_check_surjection_from_short_factor
    (AC : KYGroundModel.PortableMeasure.NamedChoice R M)
    (through : ∀ q : P₀, ∃ F : Set P₀, q∈F ∧ ∃ f : GenericOver (obligations B₀) F,
      WModelOfZF (genericMem B₀ F f) ∧ GroundDenseMeeting R M Q G I Inc Act F)
    {floor γ H T β α J : A}
    (ofloor : CodedOrdinal R floor) (hγ : R γ floor) (hφα : floor=α ∨ R floor α)
    (hα : CodedInitial R M α) (nonempty : ∃ y, R y α)
    (closed : CodedPrefixClosure R M floor T)
    (requests : CodedInjection R M (product R M H β) γ J)
    (fac : ({h : A // R h H} × {s : A // R s T}) ≃ {q : A // R q Q})
    (lit : ∀ h s, (fac (h,s)).val=union R M h.val s.val)
    (ord : ∀ p t p' t', sub R (fac (p,t)).val (fac (p',t')).val ↔
      sub R p.val p'.val ∧ sub R t.val t'.val)
    (F : Set P₀) (f : GenericOver (obligations B₀) F)
    (N : WModelOfZF (genericMem B₀ F f))
    (a : A₀)
    (hFn : InternalSeed.FunctionCode (genericMem B₀ F f) N
      (classOf B₀ F f a) (classOf B₀ F f (ck β)) (classOf B₀ F f (ck α)))
    (hOnto : ∀ y, genericMem B₀ F f y (classOf B₀ F f (ck α)) →
      ∃ x, genericMem B₀ F f x (classOf B₀ F f (ck β)) ∧
        InternalSeed.Edge (genericMem B₀ F f) N (classOf B₀ F f a) x y) : False := by
  let Φ := (arrowAt (0 : Fin 3) 1 2).and (ontoAt 0 1 2)
  let ψ := pairMemAt (0 : Fin 3) 1 2
  let ρ : Fin 3 → A₀ := ![a,ck β,ck α]
  let η (i y : A) : Fin 3 → A₀ := ![a,ck i,ck y]
  have rel (p q : P₀) : p≤q ↔ sub R q.val p.val := realize_subAt R 1 0 _
  let asRaw (p : P₀) : {q : A // R q Q} := ⟨p.val,p.property⟩
  let asCond (p : {q : A // R q Q}) : P₀ := ⟨p.val,p.property⟩
  let join (h : {x : A // R x H}) (s : {x : A // R x T}) : P₀ := asCond (fac (h,s))
  let head (p : P₀) := (fac.symm (asRaw p)).1
  let tail (p : P₀) := (fac.symm (asRaw p)).2
  have aln (p : P₀) : join (head p) (tail p)=p :=
    Subtype.ext (congrArg Subtype.val (fac.apply_symm_apply (asRaw p)))
  have jl (h : {x : A // R x H}) (s : {x : A // R x T}) : (join h s).val=union R M h.val s.val :=
    lit h s
  have jr (h h' : {x : A // R x H}) (s s' : {x : A // R x T}) :
      join h s ≤ join h' s' ↔ sub R h'.val h.val ∧ sub R s'.val s.val :=
    (rel _ _).trans (ord h' s' h s)
  obtain ⟨p₀,hp₀,hForce⟩ := (truth B₀ F f Φ ρ).2
    ⟨(InternalSeed.realize_arrowAt_any (genericMem B₀ F f) N 0 1 2 _).2 hFn,
      (realize_onto_local (genericMem B₀ F f) N 0 1 2 _).2 hOnto⟩
  let h₀ := head p₀
  let t₀ := tail p₀
  obtain ⟨D,hD,_⟩ :=
    exists_ground_decision_graph R M Q G I Inc Act top ht j₀ hj₀ fixedTop β α p₀ a
  have dec (h i t : A) (hh : R h H) (hi : R i β) (ht' : R t T)
      (hH : sub R h₀.val h) (hT : sub R t₀.val t) :
      ∃ r s y, R r H ∧ R s T ∧ R y α ∧ sub R h r ∧ sub R t s ∧
        InternalSeed.Edge R M D (pair R M (union R M r s) i) y := by
    let p := join ⟨h,hh⟩ ⟨t,ht'⟩
    have hLe : p≤p₀ := aln p₀ ▸ (jr ⟨h,hh⟩ h₀ ⟨t,ht'⟩ t₀).2 ⟨hH,hT⟩
    obtain ⟨F',hp',f',N',meet'⟩ := through p
    let W := genericMem B₀ F' f'
    let j := classOf B₀ F' f'
    have read := literalCheck_eval_members R M Q G I Inc Act top ht htop j₀ hj₀ fixedTop F' f' meet'
    have hPhi := (truth B₀ F' f' Φ ρ).1 ⟨p,hp',force_mono B₀ Φ ρ hLe hForce⟩
    have hFn' : InternalSeed.FunctionCode W N' (j a) (j (ck β)) (j (ck α)) :=
      (InternalSeed.realize_arrowAt_any W N' 0 1 2 (j ∘ ρ)).1 hPhi.1
    obtain ⟨y,hy,hEntry⟩ := hFn'.total (j (ck i)) ((read β _).2 ⟨i,hi,rfl⟩)
    obtain ⟨b,hb,ey⟩ := (read α _).1 hy
    subst y
    obtain ⟨q,hq,hForceQ⟩ := (truth B₀ F' f' ψ (η i b)).2
      ((realize_pairMemAt_any W N' 0 1 2 (j ∘ η i b)).2 hEntry)
    obtain ⟨u,_,huP,huQ⟩ := f'.directed hp' hq
    have subU : sub R h (head u).val ∧ sub R t (tail u).val :=
      (jr (head u) ⟨h,hh⟩ (tail u) ⟨t,ht'⟩).1 ((aln u).symm ▸ huP)
    have he := (hD u i b).2 ⟨hi,hb,huP.trans hLe,force_mono B₀ ψ (η i b) huQ hForceQ⟩
    have eq : u.val=union R M (head u).val (tail u).val :=
      (congrArg Subtype.val (aln u)).symm.trans (jl (head u) (tail u))
    exact ⟨(head u).val,(tail u).val,b,(head u).property,(tail u).property,hb,subU.1,subU.2,
      eq ▸ he⟩
  obtain ⟨_,P,t,missing,_,ht',hT,hm,hMiss,hResp⟩ :=
    Palette.exists_omitting_dense_palette R M AC ofloor hγ hφα hα nonempty
      h₀.property t₀.property closed requests dec
  let q₀ := join h₀ ⟨t,ht'⟩
  have hLe : q₀≤p₀ := aln p₀ ▸ (jr h₀ h₀ ⟨t,ht'⟩ t₀).2 ⟨fun _ h => h,hT⟩
  obtain ⟨F',hq₀,f',N',meet'⟩ := through q₀
  let W := genericMem B₀ F' f'
  let j := classOf B₀ F' f'
  have read := literalCheck_eval_members R M Q G I Inc Act top ht htop j₀ hj₀ fixedTop F' f' meet'
  have hPhi := (truth B₀ F' f' Φ ρ).1 ⟨q₀,hq₀,force_mono B₀ Φ ρ hLe hForce⟩
  have hFn' : InternalSeed.FunctionCode W N' (j a) (j (ck β)) (j (ck α)) :=
    (InternalSeed.realize_arrowAt_any W N' 0 1 2 (j ∘ ρ)).1 hPhi.1
  obtain ⟨x,hx,he⟩ := (realize_onto_local W N' 0 1 2 (j ∘ ρ)).1 hPhi.2
    (j (ck missing)) ((read α _).2 ⟨missing,hm,rfl⟩)
  obtain ⟨i,hi,eq⟩ := (read β _).1 hx
  subst x
  have mono (p q y : A) (hp : R p Q) (hq : R q Q) (hle : sub R p q)
      (he : InternalSeed.Edge R M D (pair R M p i) y) :
      InternalSeed.Edge R M D (pair R M q i) y := by
    let aP : P₀ := ⟨p,hp⟩
    let bP : P₀ := ⟨q,hq⟩
    have l := (rel bP aP).2 hle
    obtain ⟨hi,hy,ha,he'⟩ := (hD aP i y).1 he
    exact (hD bP i y).2 ⟨hi,hy,l.trans ha,force_mono B₀ ψ (η i y) l he'⟩
  obtain ⟨K,hDense,hK⟩ := Palette.exists_owned_palette_dense R M h₀.property ht' fac lit ord mono
    (fun h hh hs => by
      obtain ⟨r,s,y,k,hr,hs',_,_,hn,hm',hd,_,hp⟩ := hResp h i hh hi hs
      exact ⟨r,s,y,k,hr,hs',hn,hm',hd,hp⟩)
  obtain ⟨p,hp,hpK⟩ := meet' K (fun p => by
    obtain ⟨q,hq,hqK,hpq⟩ := hDense.2 p.val p.property
    let r : P₀ := ⟨q,hq⟩
    exact ⟨r,(rel r p).2 hpq,hqK⟩)
  obtain ⟨u,_,huP,huQ⟩ := f'.directed hp hq₀
  obtain ⟨k,y,hY,hPk⟩ := hK p.val hpK ⟨u.val,u.property,(rel _ _).1 huP,(rel _ _).1 huQ⟩
  have hEY : InternalSeed.Edge W N' (j a) (j (ck i)) (j (ck y)) :=
    (realize_pairMemAt_any W N' 0 1 2 (j ∘ η i y)).1
      ((truth B₀ F' f' ψ (η i y)).1 ⟨p,hp,((hD p i y).1 hY).2.2.2⟩)
  have ey := literalCheck_eval_injective R M Q G I Inc Act top ht htop j₀ hj₀ fixedTop F' f'
    (hFn'.single _ _ _ he hEY)
  exact hMiss k (ey.symm ▸ hPk)

#print axioms native_no_check_surjection_from_short_factor
end
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableCheck
