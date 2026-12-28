import KYSyntacticReplacementValue
import KYPortableSelectorOrbitModel

/-! Genuine native Replacement for every standard formula. The covering
name is the already implemented orbit root of the owned collected set.
It does not require the collected witnesses to have a common support. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableMove
open InternalLos InternalZF InternalFoundation
open KYGroundModel ZFSyntax GroundNameAction GroundDischarge GroundHS
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 900000
set_option linter.style.haveILetI false

universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)

theorem moves_identity {Q Act g z : A}
    (hId : ∀ p, R p Q → CondMove R M Act g p p) (a : A) :
    Moves R M Q Act g z a a := by
  obtain ⟨D,hD,ha,_⟩ := childCover_of_ZF R M Q a a
  have d : Def R (fun x => ¬ Moves R M Q Act g z x x) :=
    ⟨4,.not (moveQueryAt 0 0 1 2 3 4),![Q,Act,g,z],fun x =>
      not_congr (realize_moveQuery R M 0 0 1 2 3 4 (extend x ![Q,Act,g,z]))⟩
  have run : ∀ x, R x D → Moves R M Q Act g z x x := by
    apply inductionOn_def R M (child_setWF R M Q D) d
    intro x hx ih
    apply (moves_iff_steps R M Q Act g z x x).2
    constructor <;> intro p y hp hpy <;>
      exact ⟨p,y,hp,hpy,hId p hp,ih y (hD x hx y ⟨p,hp,hpy⟩) ⟨p,hp,hpy⟩⟩
  exact run a ha

variable (Q G I C Act top : A)
local notation "V" => (nativeValues R M Q G I C Act)
local notation "Laws" => (native_code_laws R M Q G I C Act)
local notation "P" => (Cond R nativeLanguage V)
local notation "H" => (HSCode R nativeLanguage V)
local notation "B" => (codeFrame R nativeLanguage V Laws)
local notation "zero" => (InternalOmega.zero R M)
local notation "cTags" => (canonicalTags R M)
local notation "η" => (![G,I,C,Act,zero])
local notation "cov" => (childCover_of_ZF R M Q)

def IdentityConditionAction : Prop :=
  ∃ g, R g G ∧ ∀ p, R p Q → CondMove R M Act g p p

theorem covering_orbit_root (OAct : OrbitAction R M Q G I C Act top)
    (Id : IdentityConditionAction R M Q G Act) (Y : A) :
    ∃ O : H, ∀ p : P, ∀ y : H, R y.val Y → MemAtom R nativeLanguage V p y O := by
  let guard : Def R (fun x => realize R nativeLanguage.hs (extend x V)) :=
    ⟨9,nativeLanguage.hs,V,fun _ => Iff.rfl⟩
  let D := InternalZF.sep R M Y guard
  have memD (x : A) : R x D ↔ R x Y ∧ realize R nativeLanguage.hs (extend x V) :=
    mem_sep R M Y guard x
  have read (x : A) : realize R nativeLanguage.hs (extend x V) ↔ ClosedHS R M x Q G I C Act zero :=
    realize_admittedHSAt_any R M 0 1 5 6 7 8 9 (extend x V)
  let sel : Formula 2 := .eq 0 1
  let base : {i : A // R i D} → A := Subtype.val
  have hbase (i : {i : A // R i D}) : ClosedHS R M (base i) Q G I C Act zero :=
    (read i.val).1 ((memD i.val).1 i.property).2
  obtain ⟨O,hO⟩ := exists_selector_orbit_root R M Q G I C Act D top sel Fin.elim0 OAct
    base hbase (fun _ _ _ => Iff.rfl)
  obtain ⟨g,hg,hId⟩ := Id
  refine ⟨O,fun p y hY => ?_⟩
  let i : {i : A // R i D} := ⟨y.val,(memD y.val).2 ⟨hY,y.property⟩⟩
  have he : R (pair R M top y.val) O.val :=
    (hO top y.val).2 ⟨rfl,i,g,hg,proper_of_closedHS R M (hbase i),
      moves_identity R M hId y.val⟩
  exact (code_mem R M nativeHSGuard Q cTags η p y O).2
    (edge_forces_mem R M Q cTags cov OAct.topCondition p.property (OAct.topLargest _ p.property) he)

theorem native_force_replacement [Countable A] {rank : Formula 2} (RB : RankBounds R rank)
    (actions : NativeConditionActions R M Q G I C Act)
    (OAct : OrbitAction R M Q G I C Act top) (Id : IdentityConditionAction R M Q G Act)
    {n : ℕ} (φ : Formula (n+2)) (p : P) (ρ : Fin n → H) :
    letI := codePreorder R nativeLanguage V Laws
    Force B (ZFSyntax.axReplacement φ) p ρ := by
  letI := codePreorder R nativeLanguage V Laws
  letI : Countable P := Subtype.val_injective.countable
  letI : Countable H := Subtype.val_injective.countable
  apply (force_iff_all_generic_realize B (code_atomicRegular R M Q cTags cov nativeHSGuard η)
    (ZFSyntax.axReplacement φ) p ρ).2
  intro F hF _
  apply generic_replacement_of_collected_covers R M nativeHSGuard Q cTags η cov
    (native_HSCode_child R M Q G I C Act) F hF φ ρ
  · intro a
    obtain ⟨Y,hY⟩ := exists_owned_replacement_pool R M nativeHSGuard Q cTags η cov RB φ ρ a
    obtain ⟨O,hO⟩ := covering_orbit_root R M Q G I C Act top OAct Id Y
    exact ⟨Y,O,hY,hO⟩
  · intro a
    exact generic_separation_of_admitted_roots R M nativeHSGuard Q cTags η cov
      (native_HSCode_child R M Q G I C Act) F hF (rangeFormula φ) (extend a ρ)
      (native_separation_name R M Q G I C Act actions (rangeFormula φ) (extend a ρ))

#print axioms moves_identity
#print axioms covering_orbit_root
#print axioms native_force_replacement
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableMove
