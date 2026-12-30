import KYSyntacticSeparationValue
import KYSyntacticNativeHSAction

/-! Separation for the exact native symmetric name pool. Actual atomic
and formula equivariance give invariance of the literal new root under a
common support of its root parameter and its finite formula parameters. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableMove
open InternalLos InternalZF InternalFoundation
open KYGroundModel ZFSyntax GroundNameAction GroundHS GroundDischarge
open KYForcingNames.Atomic (GenericOver)
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 1400000
set_option linter.style.haveILetI false

universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)
variable {k : ℕ} (hs : Formula (k+5)) (Q : A) (Z : Tags (A:=A)) (η : Fin k → A)
variable (cov : ChildCover R M Q) (Act g z : A)
local notation "S" => (codeLanguage hs)
local notation "V" => (codeValues Q Z η)
local notation "Laws" => (code_laws R M hs Q Z η cov)
local notation "P" => (Cond R S V)
local notation "H" => (HSCode R S V)
local notation "B" => (codeFrame R S V Laws)

theorem separation_root_fixed (closed : DescClosed R M hs Q Z η)
    (I : ConditionIso R M Q Act g) (J : ActsOnCodes R M hs Q Z η Act g z)
    {n : ℕ} (φ : Formula (n+1)) (ρ : Fin n → H) (a : H) (t : A)
    (ht : ∀ u, R u t ↔ SeparationCell R M hs Q Z η cov φ ρ a u)
    (fixA : Moves R M Q Act g z a.val a.val)
    (fixEnv : ∀ i, Moves R M Q Act g z (ρ i).val (ρ i).val) :
    Moves R M Q Act g z t t := by
  letI := codePreorder R S V Laws
  let ll := code_below R hs Q Z η
  have old := (moves_iff_steps R M Q Act g z a.val a.val).1 fixA
  apply (moves_iff_steps R M Q Act g z t t).2
  constructor
  · intro p x _ hx
    obtain ⟨q,r,y,he,ha,hqr,hφ⟩ := (ht _).1 hx
    obtain ⟨r',y',hr',ha',hrr',hyy'⟩ := old.1 r.val y.val r.property ha
    obtain ⟨q',hq',hqq'⟩ := I.send q.val q.property
    let q'₁ : P := ⟨q',hq'⟩
    let r'₁ : P := ⟨r',hr'⟩
    let y'₁ : H := ⟨y',closed a y' ⟨r',hr',ha'⟩⟩
    have hle : q'₁ ≤ r'₁ := (ll q'₁ r'₁).2
      ((I.order q.val q' r.val r' q.property hq' r.property hr' hqq' hrr').1 ((ll q r).1 hqr))
    have hh := (actual_force_equivariant R M hs Q Z η cov Act g z I J φ q q'₁ hqq'
      (extend y ρ) (extend y'₁ ρ) (Fin.cases hyy' fixEnv)).1 hφ
    obtain ⟨hp,hx⟩ := pair_inj R M he
    exact ⟨q',y',hq',(ht _).2 ⟨q'₁,r'₁,y'₁,rfl,ha',hle,hh⟩,hp.symm ▸ hqq',hx.symm ▸ hyy'⟩
  · intro p' x' _ hx'
    obtain ⟨q',r',y',he,ha',hqr',hφ'⟩ := (ht _).1 hx'
    obtain ⟨r,y,hr,ha,hrr',hyy'⟩ := old.2 r'.val y'.val r'.property ha'
    obtain ⟨q,hq,hqq'⟩ := I.receive q'.val q'.property
    let q₁ : P := ⟨q,hq⟩
    let r₁ : P := ⟨r,hr⟩
    let y₁ : H := ⟨y,closed a y ⟨r,hr,ha⟩⟩
    have hle : q₁ ≤ r₁ := (ll q₁ r₁).2
      ((I.order q q'.val r r'.val hq q'.property hr r'.property hqq' hrr').2 ((ll q' r').1 hqr'))
    have hh := (actual_force_equivariant R M hs Q Z η cov Act g z I J φ q₁ q' hqq'
      (extend y₁ ρ) (extend y' ρ) (Fin.cases hyy' fixEnv)).2 hφ'
    obtain ⟨hp,hx⟩ := pair_inj R M he
    exact ⟨q,y,hq,(ht _).2 ⟨q₁,r₁,y₁,rfl,ha,hle,hh⟩,hp.symm ▸ hqq',hx.symm ▸ hyy'⟩

/-- The only filter property used by Separation is the ordinary
directedness of the support family under finite intersections. -/
structure DirectedSupports (G I C : A) : Prop where
  nonempty : ∃ i, R i I
  refineTwo : ∀ i j, R i I → R j I → ∃ l, R l I ∧
    ∀ g, R g G → R (pair R M l g) C → R (pair R M i g) C ∧ R (pair R M j g) C

theorem common_support {G I C : A} (D : DirectedSupports R M G I C)
    {n : ℕ} (pred : Fin n → A → Prop)
    (h : ∀ j, ∃ i, R i I ∧ ∀ g, R g G → R (pair R M i g) C → pred j g) :
    ∃ i, R i I ∧ ∀ g, R g G → R (pair R M i g) C → ∀ j, pred j g := by
  induction n with
  | zero =>
    obtain ⟨i,hi⟩ := D.nonempty
    exact ⟨i,hi,fun _ _ _ j => j.elim0⟩
  | succ n ih =>
    obtain ⟨i,hi,h0⟩ := h 0
    obtain ⟨j,hj,hrest⟩ := ih (fun v => pred v.succ) (fun v => h v.succ)
    obtain ⟨l,hl,below⟩ := D.refineTwo i j hi hj
    exact ⟨l,hl,fun g hg hlg => Fin.cases (h0 g hg (below g hg hlg).1)
      (hrest g hg (below g hg hlg).2)⟩

/-- Conditions-only action data. No atom, formula, name movement, or
support-combination assertions about arbitrary names occur in this input. -/
structure NativeConditionActions (Q G I C Act : A) : Prop where
  directed : DirectedSupports R M G I C
  groupMove : ∀ g, R g G → ∃ h,
    ConditionIso R M Q Act g ∧ ConditionInverse R M Q Act g h ∧
    CondUnique R M Q Act g ∧ CondUnique R M Q Act h ∧
    ConjugatesSupports R M Q G I C Act g ∧ ConjugatesSupports R M Q G I C Act h

section Native
variable (G I C Act : A)
local notation "nV" => (nativeValues R M Q G I C Act)
local notation "nLaws" => (native_code_laws R M Q G I C Act)
local notation "nP" => (Cond R nativeLanguage nV)
local notation "nH" => (HSCode R nativeLanguage nV)
local notation "nB" => (codeFrame R nativeLanguage nV nLaws)
local notation "zero" => (InternalOmega.zero R M)
local notation "cTags" => (canonicalTags R M)
local notation "nη" => (![G,I,C,Act,zero])
local notation "nCov" => (childCover_of_ZF R M Q)
local notation "nSep" => (SeparationCell R M nativeHSGuard Q cTags nη nCov)

theorem native_separation_name (actions : NativeConditionActions R M Q G I C Act)
    {n : ℕ} (φ : Formula (n+1)) (ρ : Fin n → nH) (a : nH) :
    ∃ t : nH, ∀ u, R u t.val ↔ nSep φ ρ a u := by
  obtain ⟨t,ht⟩ := exists_separation_root R M nativeHSGuard Q cTags nη nCov φ ρ a
  have hRead (x : A) : realize R nativeLanguage.hs (extend x nV) ↔ ClosedHS R M x Q G I C Act zero :=
    realize_admittedHSAt_any R M 0 1 5 6 7 8 9 (extend x nV)
  have localSupport (x : nH) :=
    (uniformSym_exact R M x.val Q G I C Act zero).1
      ((closedHS_iff_every_internal_descendant R M x.val Q G I C Act zero).1
        ((hRead x.val).1 x.property) x.val (fun _ hx _ => hx)).2
  let names := extend a ρ
  obtain ⟨i,hi,hfix⟩ := common_support R M actions.directed
    (fun j g => Moves R M Q Act g zero (names j).val (names j).val) (fun j => localSupport (names j))
  have hsym : realize R (uniformSymAt 0 1 2 3 4 5 6) (![t,Q,G,I,C,Act,zero] : Fin 7 → A) := by
    apply (uniformSym_exact R M t Q G I C Act zero).2
    refine ⟨i,hi,?_⟩
    intro g hg hgi
    obtain ⟨h,iso,inv,uG,uH,cG,cH⟩ := actions.groupMove g hg
    exact separation_root_fixed R M nativeHSGuard Q cTags nη nCov Act g zero
      (native_HSCode_child R M Q G I C Act) iso
      (native_acts_on_codes R M Q G I C Act g h iso inv uG uH cG cH)
      φ ρ a t ht (hfix g hg hgi 0) (fun j => hfix g hg hgi j.succ)
  have hroot : Labelled R M Q t := by
    intro u hu
    obtain ⟨q,_,y,he,_,_,_⟩ := (ht u).1 hu
    exact ⟨q.val,y.val,q.property,he⟩
  have hChild (y : A) (hy : child R M Q y t) : ClosedHS R M y Q G I C Act zero := by
    obtain ⟨q,_,hq⟩ := hy
    obtain ⟨s,_,x,he,_,_,_⟩ := (ht _).1 hq
    exact (pair_inj R M he).2.symm ▸ (hRead x.val).1 x.property
  have admitted : ClosedHS R M t Q G I C Act zero :=
    closedHS_of_children R M ⟨(realize_labelled R M 0 1
      (![t,Q,G,I,C,Act,zero] : Fin 7 → A)).2 hroot,hsym⟩ hChild
  exact ⟨⟨t,(hRead t).2 admitted⟩,ht⟩

theorem native_force_separation [Countable A] (actions : NativeConditionActions R M Q G I C Act)
    {n : ℕ} (φ : Formula (n+1)) (p : nP) (ρ : Fin n → nH) :
    letI := codePreorder R nativeLanguage nV nLaws
    Force nB (ZFSyntax.axSeparation φ) p ρ := by
  letI := codePreorder R nativeLanguage nV nLaws
  letI : Countable nP := Subtype.val_injective.countable
  letI : Countable nH := Subtype.val_injective.countable
  apply (force_iff_all_generic_realize nB
    (code_atomicRegular R M Q cTags nCov nativeHSGuard nη) (ZFSyntax.axSeparation φ) p ρ).2
  intro F hF _
  exact generic_separation_of_admitted_roots R M nativeHSGuard Q cTags nη nCov
    (native_HSCode_child R M Q G I C Act) F hF φ ρ
    (native_separation_name R M Q G I C Act actions φ ρ)

#print axioms native_force_separation
end Native
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableMove
