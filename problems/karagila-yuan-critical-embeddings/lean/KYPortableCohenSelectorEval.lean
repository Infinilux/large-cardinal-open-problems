import KYPortableCohenSelector

set_option Elab.async false
set_option maxHeartbeats 2950000

/-! Every translated selector is an actual graph of the translated
literal row choices. Its coordinate argument is the unchanged check
name. This is a statement about the same W used by the other §5 lemmas. -/

namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableCohen

open InternalLos InternalZF InternalFoundation
open KYGroundModel ZFSyntax FiniteRowTransfer GroundHS GroundDischarge
open PortableCheck PortableMove
open KYForcingNames.Atomic (GenericOver)
open scoped Classical

noncomputable section
universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)
variable (Q C D top G I Inc Act n zero one i : A)
local notation "z₀" => InternalOmega.zero R M
local notation "d" => nativeValues R M Q G I Inc Act
local notation "P₀" => Cond R nativeLanguage d
local notation "A₀" => HSCode R nativeLanguage d
local notation "B₀" => codeFrame R nativeLanguage d (native_code_laws R M Q G I Inc Act)
local instance : Preorder P₀ := codePreorder R nativeLanguage d (native_code_laws R M Q G I Inc Act)
local instance : Fact (CodeLaws R (codeLanguage nativeHSGuard)
    (codeValues Q (canonicalTags R M) ![G,I,Inc,Act,z₀])) :=
  ⟨native_code_laws R M Q G I Inc Act⟩

variable (S : SelectorActions R M Q C D top G I Inc Act n zero one i)
local notation "sel" => literalSelector R M Q C D top G I Inc Act n zero one i S
local notation "ck" => literalCheck R M Q G I Inc Act top S.topCondition i S.supportIn S.topFixed
local notation "makePair" => PortableSlice.pairHS R M Q G I Inc Act top S.topCondition S.topFixed S.combine

def rowAt (a L : A) (hL : Edge R C a L) (ξ : {x : A // R x L}) : A₀ :=
  literalRow R M Q L top G I Inc Act a n one i (S.rows a L hL) ξ

def basePair (a L : A) (hL : Edge R C a L) : A₀ :=
  makePair (ck a) (rowAt R M Q C D top G I Inc Act n zero one i S a L hL ⟨zero,S.zeroIn a L hL⟩)

def movedRow (g : A) (hg : R g G) (a L : A) (hL : Edge R C a L) : A₀ :=
  rowAt R M Q C D top G I Inc Act n zero one i S a L hL
    ((S.rows a L hL).column g hg ⟨zero,S.zeroIn a L hL⟩)

def movedPair (g : A) (hg : R g G) (a L : A) (hL : Edge R C a L) : A₀ :=
  makePair (ck a) (movedRow R M Q C D top G I Inc Act n zero one i S g hg a L hL)

local notation "base" => basePair R M Q C D top G I Inc Act n zero one i S
local notation "shift" => movedPair R M Q C D top G I Inc Act n zero one i S
local notation "rowShift" => movedRow R M Q C D top G I Inc Act n zero one i S

theorem literalSelector_entry_exact (p y : A) :
    R (pair R M p y) (sel).val ↔ p=top ∧ ∃ a L, ∃ hL : Edge R C a L, y=(base a L hL).val := by
  rw [selectorName_pair R M (literalSelector_exact R M Q C D top G I Inc Act n zero one i S)]
  apply Iff.and Iff.rfl
  constructor
  · rintro ⟨a,_,L,b,r,hL,hb,hr,e⟩
    have hC := literalCheck_exact R M Q G I Inc Act top S.topCondition i S.supportIn S.topFixed a
    have hR := literalRow_exact R M Q L top G I Inc Act a n one i (S.rows a L hL) ⟨zero,S.zeroIn a L hL⟩
    have he := check_unique R M hb hC
    have hr' := ext R M _ _ (fun y => (hr y).trans (hR y).symm)
    exact ⟨a,L,hL,e.trans (congrArg₂ (PortableSlice.pairName R M top) he hr')⟩
  · rintro ⟨a,L,hL,e⟩
    have hC := literalCheck_exact R M Q G I Inc Act top S.topCondition i S.supportIn S.topFixed a
    have hR := literalRow_exact R M Q L top G I Inc Act a n one i (S.rows a L hL) ⟨zero,S.zeroIn a L hL⟩
    exact ⟨a,S.cutoff.edge_index hL,L,_,_,hL,hC,hR,e⟩

theorem selectorPair_moves (g : A) (hg : R g G) (a L : A) (hL : Edge R C a L) :
    Moves R M Q Act g z₀ (base a L hL).val (shift g hg a L hL).val := by
  let Sr := S.rows a L hL
  let ξ := (⟨zero,S.zeroIn a L hL⟩ : {x : A // R x L})
  have hCheck := literalCheck_exact R M Q G I Inc Act top S.topCondition i S.supportIn S.topFixed a
  have moveA := check_moves R M hCheck S.topCondition (S.topFixed g hg) (z:=z₀)
  have hR := literalRow_exact R M Q L top G I Inc Act a n one i Sr ξ
  have hR' := literalRow_exact R M Q L top G I Inc Act a n one i Sr (Sr.column g hg ξ)
  have moveR := rowName_move R M hR hR' (Sr.moves g hg ξ) S.topCondition (S.topFixed g hg) (z:=z₀)
  exact PortableSlice.pairName_move R M S.topCondition (S.topFixed g hg) moveA moveR

theorem movedSelector_entry_exact (g : A) (hg : R g G) (singleAction : CondUnique R M Q Act g)
    (y : A₀) (hm : Moves R M Q Act g z₀ (sel).val y.val) (p z : A) (hp : R p Q) :
    R (pair R M p z) y.val ↔
      p=top ∧ ∃ a L, ∃ hL : Edge R C a L, z=(shift g hg a L hL).val := by
  have steps := (moves_iff_steps R M Q Act g z₀ (sel).val y.val).mp hm
  have hRead := literalSelector_entry_exact R M Q C D top G I Inc Act n zero one i S
  have properRoot (x : A₀) : Proper R M Q x.val :=
    proper_of_closedHS R M
      ((realize_admittedHSAt_any R M 0 1 5 6 7 8 9 (extend x.val d)).mp x.property)
  have compare (a L : A) (hL : Edge R C a L) (p z : A) (hp : R p Q)
      (hZ : R (pair R M p z) y.val) (hMove : Moves R M Q Act g z₀ (base a L hL).val z) :
      z=(shift g hg a L hL).val :=
    moves_unique R M singleAction (proper_child R M (properRoot y) ⟨p,hp,hZ⟩)
      (properRoot (shift g hg a L hL)) hMove
      (selectorPair_moves R M Q C D top G I Inc Act n zero one i S g hg a L hL)
  constructor
  · intro hr
    obtain ⟨q,v,hq,hqv,hmq,hmv⟩ := steps.2 p z hp hr
    obtain ⟨eq,a,L,hL,ev⟩ := (hRead q v).mp hqv
    subst q
    subst v
    exact ⟨singleAction top p top S.topCondition hp S.topCondition hmq (S.topFixed g hg),
      a,L,hL,compare a L hL p z hp hr hmv⟩
  · rintro ⟨ep,a,L,hL,ez⟩
    subst p
    subst z
    have hBase := (hRead top (base a L hL).val).mpr ⟨rfl,a,L,hL,rfl⟩
    obtain ⟨q,v,hq,hqv,hmq,hmv⟩ := steps.1 top (base a L hL).val S.topCondition hBase
    have eq := singleAction top q top S.topCondition hq S.topCondition hmq (S.topFixed g hg)
    have ev := compare a L hL q v hq hqv hmv
    exact ev ▸ (eq ▸ hqv)

theorem movedSelector_eval_entries (g : A) (hg : R g G) (singleAction : CondUnique R M Q Act g)
    (y : A₀) (hm : Moves R M Q Act g z₀ (sel).val y.val)
    (F : Set P₀) (hF : GenericOver (obligations B₀) F)
    (meet : ∀ z : A, (∀ p : P₀, ∃ q≤p, R q.val z) → ∃ q∈F, R q.val z)
    (W : WModelOfZF (genericMem B₀ F hF)) (v : GenericModel B₀ F hF) :
    genericMem B₀ F hF v (classOf B₀ F hF y) ↔
      ∃ a L, ∃ hL : Edge R C a L, v=pair (genericMem B₀ F hF) W
        (classOf B₀ F hF (ck a)) (classOf B₀ F hF (rowShift g hg a L hL)) := by
  have hRead := movedSelector_entry_exact R M Q C D top G I Inc Act n zero one i S g hg singleAction y hm
  have childHS (z : A) (hz : R (pair R M top z) y.val) : realize R nativeLanguage.hs (extend z d) :=
    native_HSCode_child R M Q G I Inc Act y z ⟨top,S.topCondition,hz⟩
  have label (p z : A) (hz : R (pair R M p z) y.val) : p=top := by
    have hRoot := proper_of_closedHS R M
      ((realize_admittedHSAt_any R M 0 1 5 6 7 8 9 (extend y.val d)).mp y.property)
    have eq := hRoot y.val (rankedReach_self R M Q y.val)
    obtain ⟨q,u,hq,he⟩ := eq _ hz
    have e := (pair_inj R M he).1
    exact ((hRead p z (e.symm ▸ hq)).mp hz).1
  have pairRead (a L : A) (hL : Edge R C a L) : classOf B₀ F hF (shift g hg a L hL)=
      pair (genericMem B₀ F hF) W (classOf B₀ F hF (ck a))
        (classOf B₀ F hF (rowShift g hg a L hL)) :=
    PortableSlice.pairHS_eval R M Q G I Inc Act top S.topCondition S.topFixed S.combine
      S.topLargest F hF meet W (ck a) (rowShift g hg a L hL)
  refine (top_root_eval_atomic_ground R M nativeHSGuard Q (canonicalTags R M)
    ![G,I,Inc,Act,z₀] y top S.topCondition S.topLargest label childHS F hF meet v).trans ?_
  constructor
  · rintro ⟨b,hb,hv⟩
    obtain ⟨_,a,L,hL,he⟩ := (hRead top b.val S.topCondition).mp hb
    exact ⟨a,L,hL,hv.trans ((congrArg (classOf B₀ F hF) (Subtype.ext he)).trans (pairRead a L hL))⟩
  · rintro ⟨a,L,hL,hv⟩
    exact ⟨shift g hg a L hL, (hRead top _ S.topCondition).mpr ⟨rfl,a,L,hL,rfl⟩,
      hv.trans (pairRead a L hL).symm⟩

#print axioms movedSelector_entry_exact
#print axioms movedSelector_eval_entries
end
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableCohen
