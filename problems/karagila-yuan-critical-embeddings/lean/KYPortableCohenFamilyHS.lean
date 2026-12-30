import KYPortableCohenFamily

set_option Elab.async false
set_option maxHeartbeats 2850000

/-! The two-indexed Cohen family is invariant under all source group
elements. Local block rows keep their individual particular supports;
these need not bound in the whole family. -/

namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableCohen

open InternalLos InternalZF InternalFoundation
open KYGroundModel ZFSyntax FiniteRowTransfer GroundHS
open PortableCheck PortableMove
open scoped Classical

noncomputable section
universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)

def InvariantHS (Q G I Inc Act z x : A) : Prop :=
  ClosedHS R M x Q G I Inc Act z ∧ ∀ g, R g G → Moves R M Q Act g z x x

theorem invariant_pair {Q G I Inc Act z top x y : A} (ht : R top Q)
    (hTop : ∀ g, R g G → CondMove R M Act g top top) (hS : PortableSlice.MeetSupports R M G I Inc)
    (hx : InvariantHS R M Q G I Inc Act z x) (hy : InvariantHS R M Q G I Inc Act z y) :
    InvariantHS R M Q G I Inc Act z (PortableSlice.pairName R M top x y) := by
  have op {u v : A} (hu : ClosedHS R M u Q G I Inc Act z)
      (hv : ClosedHS R M v Q G I Inc Act z) :
      ClosedHS R M (PortableSlice.doubleName R M top u v) Q G I Inc Act z :=
    PortableSlice.doubleName_closedHS R M ht hTop hS hu hv
  exact ⟨op (op hx.1 hx.1) (op hx.1 hy.1),
    fun g hg => PortableSlice.pairName_move R M ht (hTop g hg) (hx.2 g hg) (hy.2 g hg)⟩

theorem invariant_root {Q G I Inc Act z top t i : A} (ht : R top Q)
    (hi : R i I) (hTop : ∀ g, R g G → CondMove R M Act g top top)
    (hEntries : ∀ p, R p t → ∃ y, p=pair R M top y ∧ InvariantHS R M Q G I Inc Act z y) :
    InvariantHS R M Q G I Inc Act z t := by
  have hMove (g : A) (hg : R g G) : Moves R M Q Act g z t t := by
    apply (moves_iff_steps R M Q Act g z t t).mpr
    constructor <;> intro p y hp hpy <;>
      obtain ⟨v,e,hv⟩ := hEntries (pair R M p y) hpy <;>
      obtain ⟨ep,ey⟩ := pair_inj R M e <;>
      subst p <;> subst v <;> exact ⟨top,y,ht,hpy,hTop g hg,hv.2 g hg⟩
  refine ⟨closedHS_of_children R M ?_ ?_,hMove⟩
  · exact PortableSlice.localOK_of_rows R M (fun w hw => by
      obtain ⟨y,e,_⟩ := hEntries w hw
      exact ⟨top,ht,y,e⟩) ⟨i,hi,fun g hg _ => hMove g hg⟩
  · intro y hy
    obtain ⟨p,_,hpy⟩ := hy
    obtain ⟨v,e,hv⟩ := hEntries (pair R M p y) hpy
    exact (pair_inj R M e).2.symm ▸ hv.1

variable (Q C D top G I Inc Act one Ω i₀ : A)
local notation "z₀" => InternalOmega.zero R M
local notation "d" => nativeValues R M Q G I Inc Act
local notation "A₀" => HSCode R nativeLanguage d

structure FamilyActions : Type u where
  cutoff : GraphOn R D C
  topCondition : R top Q
  topLargest : ∀ p, R p Q → le R p top
  topFixed : ∀ g, R g G → CondMove R M Act g top top
  seedIn : R i₀ I
  combine : PortableSlice.MeetSupports R M G I Inc
  rows : ∀ a L, Edge R C a L → ∀ n, R n Ω → Σ i : A, Actions R M Q L top G I Inc Act a n one i

variable (S : FamilyActions R M Q C D top G I Inc Act one Ω i₀)

include S in
theorem localFamily_invariant {a L t : A} (hL : Edge R C a L)
    (hT : LocalFamilyName R M Q L top a one Ω t) :
    InvariantHS R M Q G I Inc Act z₀ t := by
  apply invariant_root R M S.topCondition S.seedIn S.topFixed
  intro p hp
  obtain ⟨n,hn,b,c,hB,hC,e⟩ := (hT p).mp hp
  have hNumeral : InvariantHS R M Q G I Inc Act z₀ b :=
    ⟨check_closedHS R M hB S.topCondition S.seedIn S.topFixed,
      fun g hg => check_moves R M hB S.topCondition (S.topFixed g hg)⟩
  let sr := S.rows a L hL n hn
  have hBlock : InvariantHS R M Q G I Inc Act z₀ c :=
    ⟨block_closedHS_of_actions R M sr.2 hC,fun g hg => blockName_moves_self R M sr.2 hC hg⟩
  exact ⟨_,e,invariant_pair R M S.topCondition S.topFixed S.combine hNumeral hBlock⟩

include S in
theorem globalFamily_invariant {t : A} (hT : GlobalFamilyName R M Q C D top one Ω t) :
    InvariantHS R M Q G I Inc Act z₀ t := by
  apply invariant_root R M S.topCondition S.seedIn S.topFixed
  intro p hp
  obtain ⟨a,ha,L,b,c,hL,hB,hC,e⟩ := (hT p).mp hp
  have hStage : InvariantHS R M Q G I Inc Act z₀ b :=
    ⟨check_closedHS R M hB S.topCondition S.seedIn S.topFixed,
      fun g hg => check_moves R M hB S.topCondition (S.topFixed g hg)⟩
  exact ⟨_,e,invariant_pair R M S.topCondition S.topFixed S.combine hStage
    (localFamily_invariant R M Q C D top G I Inc Act one Ω i₀ S hL hC)⟩

def literalLocalFamily (a L : A) (hL : Edge R C a L) : A₀ := by
  let t := Classical.choose (existsUnique_localFamilyName R M Q L top a one Ω).exists
  have ht : LocalFamilyName R M Q L top a one Ω t :=
    Classical.choose_spec (existsUnique_localFamilyName R M Q L top a one Ω).exists
  exact ⟨t,(realize_admittedHSAt_any R M 0 1 5 6 7 8 9 (extend t d)).mpr
    (localFamily_invariant R M Q C D top G I Inc Act one Ω i₀ S hL ht).1⟩

theorem literalLocalFamily_exact (a L : A) (hL : Edge R C a L) :
    LocalFamilyName R M Q L top a one Ω (literalLocalFamily R M Q C D top G I Inc Act one Ω i₀ S a L hL).val :=
  Classical.choose_spec (existsUnique_localFamilyName R M Q L top a one Ω).exists

def literalGlobalFamily : A₀ := by
  let t := Classical.choose (existsUnique_globalFamilyName R M Q C D top one Ω S.cutoff).exists
  have ht : GlobalFamilyName R M Q C D top one Ω t :=
    Classical.choose_spec (existsUnique_globalFamilyName R M Q C D top one Ω S.cutoff).exists
  exact ⟨t,(realize_admittedHSAt_any R M 0 1 5 6 7 8 9 (extend t d)).mpr
    (globalFamily_invariant R M Q C D top G I Inc Act one Ω i₀ S ht).1⟩

theorem literalGlobalFamily_exact :
    GlobalFamilyName R M Q C D top one Ω (literalGlobalFamily R M Q C D top G I Inc Act one Ω i₀ S).val :=
  Classical.choose_spec (existsUnique_globalFamilyName R M Q C D top one Ω S.cutoff).exists

#print axioms globalFamily_invariant
end
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableCohen
