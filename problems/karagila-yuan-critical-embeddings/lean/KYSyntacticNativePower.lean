import KYPortableOrdinaryPower
import KYSyntacticNativeReplacement

/-! Native symmetric Power Set. A model-owned strengthened-entry name
is bounded and HS; its stabilizing support fixes the whole family of
guarded subcodes, not a family selected outside the model. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableMove
open InternalLos InternalZF InternalFoundation
open KYGroundModel ZFSyntax GroundDischarge GroundHS GroundNameAction
open KYForcingNames.Atomic (GenericOver)
open scoped Classical
open Set
set_option Elab.async false
set_option maxHeartbeats 900000
set_option linter.style.haveILetI false
noncomputable section

universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)

theorem moved_subcode_forward {Q Act g z a a' E E' : A}
    (uniq : CondUnique R M Q Act g) (ha' : Proper R M Q a') (hE' : Proper R M Q E')
    (ma : Moves R M Q Act g z a a') (mE : Moves R M Q Act g z E E') (hsub : sub R a E) :
    sub R a' E' := by
  intro v hv
  obtain ⟨p',y',hp',rfl⟩ := proper_label R M ha' v hv
  obtain ⟨p,y,hp,hy,hpp',hyy'⟩ := ((moves_iff_steps R M Q Act g z a a').1 ma).2 p' y' hp' hv
  obtain ⟨q,w,hq,hw,hpq,hyw⟩ :=
    ((moves_iff_steps R M Q Act g z E E').1 mE).1 p y hp (hsub _ hy)
  have eqP := uniq p p' q hp hp' hq hpp' hpq
  have eqY := moves_unique R M uniq
    (proper_child R M ha' ⟨p',hp',hv⟩) (proper_child R M hE' ⟨q,hq,hw⟩) hyy' hyw
  exact (congrArg₂ (pair R M) eqP eqY).symm ▸ hw

variable (Q G I C Act top : A)
local notation "zero" => (InternalOmega.zero R M)
local notation "cTags" => (canonicalTags R M)
local notation "η" => (![G,I,C,Act,zero])
local notation "cov" => (childCover_of_ZF R M Q)
local notation "V" => (nativeValues R M Q G I C Act)
local notation "Laws" => (native_code_laws R M Q G I C Act)
local notation "P" => (Cond R nativeLanguage V)
local notation "H" => (HSCode R nativeLanguage V)
local notation "B" => (codeFrame R nativeLanguage V Laws)
local instance : Preorder P := codePreorder R nativeLanguage V Laws

theorem native_power_name (actions : NativeConditionActions R M Q G I C Act)
    (hTop : R top Q) (hTopFixed : ∀ g, R g G → CondMove R M Act g top top) (E : H) :
    ∃ Pname : H, PowerRoot R M nativeHSGuard Q cTags η E.val top Pname.val := by
  have read (x : A) : realize R nativeLanguage.hs (extend x V) ↔ ClosedHS R M x Q G I C Act zero :=
    realize_admittedHSAt_any R M 0 1 5 6 7 8 9 (extend x V)
  have hE := (read E.val).1 E.property
  have eProper := proper_of_closedHS R M hE
  have eLocal := (closedHS_iff_every_internal_descendant R M E.val Q G I C Act zero).1
    hE E.val (fun _ h _ => h)
  obtain ⟨i,hi,hFix⟩ := (uniformSym_exact R M E.val Q G I C Act zero).1 eLocal.2
  obtain ⟨w,hw⟩ := exists_power_root R M nativeHSGuard Q cTags η E.val top
  have entry (p y : A) : R (pair R M p y) w ↔ p=top ∧ sub R y E.val ∧ ClosedHS R M y Q G I C Act zero := by
    constructor
    · intro hy
      obtain ⟨x,hx,hg,he⟩ := (hw _).1 hy
      obtain ⟨hp,hx'⟩ := pair_inj R M he
      exact ⟨hp,hx'.symm ▸ hx,hx'.symm ▸ (read x).1 hg⟩
    · rintro ⟨rfl,hs,hy⟩
      exact (hw _).2 ⟨y,hs,(read y).2 hy,rfl⟩
  have wFixed (g : A) (hg : R g G) (hig : R (pair R M i g) C) : Moves R M Q Act g zero w w := by
    obtain ⟨h,iso,inv,uG,uH,cG,cH⟩ := actions.groupMove g hg
    have eG := hFix g hg hig
    have eH := moves_inverse R M inv eG
    have totH : CondTotal R M Q Act h := by
      intro q hq
      obtain ⟨p,hp,hpq⟩ := iso.receive q hq
      exact ⟨p,hp,(inv p q hp hq).1 hpq⟩
    apply (moves_iff_steps R M Q Act g zero w w).2
    constructor
    · intro p y _ hy
      obtain ⟨hp,hySub,hyHS⟩ := (entry p y).1 hy
      subst p
      obtain ⟨y',hy'HS,hm⟩ := closedHS_moves_exists R M iso.send uG cG hyHS
      have hy'Sub := moved_subcode_forward R M uG (proper_of_closedHS R M hy'HS) eProper hm eG hySub
      exact ⟨top,y',hTop,(entry top y').2 ⟨rfl,hy'Sub,hy'HS⟩,hTopFixed g hg,hm⟩
    · intro p' y' _ hy'
      obtain ⟨hp,hy'Sub,hy'HS⟩ := (entry p' y').1 hy'
      subst p'
      obtain ⟨y,hyHS,hm⟩ := closedHS_moves_exists R M totH uH cH hy'HS
      have hySub := moved_subcode_forward R M uH (proper_of_closedHS R M hyHS) eProper hm eH hy'Sub
      exact ⟨top,y,hTop,(entry top y).2 ⟨rfl,hySub,hyHS⟩,hTopFixed g hg,
        moves_inverse R M (fun q p hq hp => (inv p q hp hq).symm) hm⟩
  have wLocal : LocalNameOK R w Q G I C Act zero := by
    refine ⟨(realize_labelled R M 0 1 (![w,Q,G,I,C,Act,zero] : Fin 7 → A)).2 ?_,
      (uniformSym_exact R M w Q G I C Act zero).2 ⟨i,hi,wFixed⟩⟩
    intro u hu
    obtain ⟨y,_,_,he⟩ := (hw u).1 hu
    exact ⟨top,y,hTop,he⟩
  have wHS := closedHS_of_children R M wLocal (fun y ⟨p,_,hpy⟩ => ((entry p y).1 hpy).2.2)
  exact ⟨⟨w,(read w).2 wHS⟩,hw⟩

theorem eval_native_intersection
    (F : Set P) (hF : GenericOver (obligations B) F)
    (a b t : H) (ht : ∀ u, R u t.val ↔ SeparationCell R M nativeHSGuard Q cTags η cov
      (.mem 0 1 : Formula 2) (fun _ => b) a u) (v : GenericModel B F hF) :
    genericMem B F hF v (classOf B F hF t) ↔
      genericMem B F hF v (classOf B F hF a) ∧ genericMem B F hF v (classOf B F hF b) := by
  refine Quotient.inductionOn v (fun y => ?_)
  change genericMem B F hF (classOf B F hF y) (classOf B F hF t) ↔
    genericMem B F hF (classOf B F hF y) (classOf B F hF a) ∧
    genericMem B F hF (classOf B F hF y) (classOf B F hF b)
  rw [class_mem,class_mem,class_mem]
  have memb (p : P) : MemAtom R nativeLanguage V p y t ↔
      MemAtom R nativeLanguage V p y a ∧ MemAtom R nativeLanguage V p y b :=
    force_separation_membership R M nativeHSGuard Q cTags η cov
      (native_HSCode_child R M Q G I C Act) (.mem 0 1 : Formula 2) (fun _ => b) a t ht p y
  constructor
  · rintro ⟨p,hp,hm⟩
    exact ⟨⟨p,hp,((memb p).1 hm).1⟩,⟨p,hp,((memb p).1 hm).2⟩⟩
  · rintro ⟨⟨p,hp,ha⟩,⟨q,hq,hb⟩⟩
    obtain ⟨s,hs,hsp,hsq⟩ := hF.directed hp hq
    exact ⟨s,hs,(memb s).2 ⟨(Laws).memMono s p y a hsp ha,(Laws).memMono s q y b hsq hb⟩⟩

theorem native_generic_power
    (actions : NativeConditionActions R M Q G I C Act) (OAct : OrbitAction R M Q G I C Act top)
    (F : Set P) (hF : GenericOver (obligations B) F)
    (meet : ∀ E : A, (∀ p : P, ∃ q≤p, R q.val E) → ∃ q∈F, R q.val E) :
    realize (genericMem B F hF) PowerNames.Pure.axPower Axioms.emptyEnv := by
  let S := genericMem B F hF
  let ev := classOf B F hF
  have e := actual_generic_extensionality R M nativeHSGuard Q cTags η cov
    (native_HSCode_child R M Q G I C Act) F hF
  have extensional := (Axioms.realize_axExtensionality S).1 e
  apply (PowerNames.Pure.realize_axPower S).2
  intro a'
  refine Quotient.inductionOn a' (fun a => ?_)
  obtain ⟨E,hE'⟩ := native_separation_name R M Q G I C Act actions allEdges Fin.elim0 a
  have hE := (strengthened_iff_sep R M nativeHSGuard Q cTags η cov a E.val).2 hE'
  obtain ⟨w,hw⟩ := native_power_name R M Q G I C Act top actions OAct.topCondition OAct.topFixed E
  have read (v : GenericModel B F hF) :
      S v (ev w) ↔ ∃ p∈F, ∃ b : H, R (pair R M p.val b.val) w.val ∧ v=ev b :=
    @root_eval_atomic_ground A R M 5 nativeHSGuard Q cTags η ⟨Laws⟩ w
      (fun p y hy => native_HSCode_child R M Q G I C Act w y ⟨p.val,p.property,hy⟩) F hF meet v
  refine ⟨ev w,fun b' => ?_⟩
  constructor
  · intro hb v hv
    obtain ⟨s,hs,b,hbRow,rfl⟩ := (read b').1 hb
    obtain ⟨y,hy,_,he⟩ := (hw _).1 hbRow
    have hsub : sub R b.val E.val := ((pair_inj R M he).2).symm ▸ hy
    refine Quotient.inductionOn v (fun x hx => ?_) hv
    obtain ⟨p,hp,h⟩ := (class_mem B F hF x b).1 hx
    exact (class_mem B F hF x a).2 ⟨p,hp,subcode_forces_subset R M nativeHSGuard Q cTags η cov a b hE hsub p x h⟩
  · refine Quotient.inductionOn b' (fun b hsub => ?_)
    obtain ⟨t,ht⟩ := native_separation_name R M Q G I C Act actions (.mem 0 1 : Formula 2)
      (fun _ : Fin 1 => b) a
    have hs := separation_root_subset_bound R M nativeHSGuard Q cTags η cov
      (.mem 0 1 : Formula 2) (fun _ : Fin 1 => b) a hE ht
    have he : ev b = ev t := extensional _ _ (fun v =>
      ⟨fun h => (eval_native_intersection R M Q G I C Act F hF a b t ht v).2 ⟨hsub _ h,h⟩,
        fun h => ((eval_native_intersection R M Q G I C Act F hF a b t ht v).1 h).2⟩)
    obtain ⟨p,hp⟩ := hF.nonempty
    let p₀ : P := ⟨top,OAct.topCondition⟩
    have hp₀ : p₀∈F := hF.up hp ((code_below R nativeHSGuard Q cTags η p p₀).2 (OAct.topLargest _ p.property))
    exact (read _).2 ⟨p₀,hp₀,t,(hw _).2 ⟨t.val,hs,t.property,rfl⟩,he⟩

theorem native_force_power [Countable A]
    (actions : NativeConditionActions R M Q G I C Act) (OAct : OrbitAction R M Q G I C Act top) (p : P) :
    Force B PowerNames.Pure.axPower p Axioms.emptyEnv := by
  apply PortableCheck.native_force_of_all_ground_meeting R M Q G I C Act PowerNames.Pure.axPower p _
  intro F hF _ meet
  have he : classOf B F hF ∘ (Axioms.emptyEnv : Fin 0 → H) = Axioms.emptyEnv := Subsingleton.elim _ _
  exact he ▸ native_generic_power R M Q G I C Act top actions OAct F hF meet

#print axioms native_force_power
end
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableMove
