import KYPortableCohenSelectorEval

set_option Elab.async false
set_option maxHeartbeats 2900000

/-! Original §5: the translated selectors are functional, still pick
from the proper literal block, and share a tail whenever the actual
columns agree above an internal source bound. -/

namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableCohen

open InternalLos InternalZF
open KYGroundModel ZFSyntax FiniteRowTransfer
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
variable (S : SelectorActions R M Q C D top G I Inc Act n zero one i)
local notation "sel" => literalSelector R M Q C D top G I Inc Act n zero one i S
local notation "ck" => literalCheck R M Q G I Inc Act top S.topCondition i S.supportIn S.topFixed
local notation "rowShift" => movedRow R M Q C D top G I Inc Act n zero one i S

private theorem edgePair {X : Type u} (V : X → X → Prop) (W : WModelOfZF V) (f a b : X) :
    Edge V f a b ↔ V (pair V W a b) f := by
  exact ⟨fun ⟨z,hz,e⟩ => (nativePair_iff_pair V W z a b).mp e ▸ hz,
    fun h => ⟨_,h,(nativePair_iff_pair V W _ a b).mpr rfl⟩⟩

theorem movedSelector_eval_edge (g : A) (hg : R g G) (u : CondUnique R M Q Act g)
    (y : A₀) (hm : Moves R M Q Act g z₀ (sel).val y.val)
    (F : Set P₀) (hF : GenericOver (obligations B₀) F)
    (meet : ∀ z : A, (∀ p : P₀, ∃ q≤p, R q.val z) → ∃ q∈F, R q.val z)
    (W : WModelOfZF (genericMem B₀ F hF)) (a b : GenericModel B₀ F hF) :
    Edge (genericMem B₀ F hF) (classOf B₀ F hF y) a b ↔
      ∃ α L, ∃ hL : Edge R C α L, a=classOf B₀ F hF (ck α) ∧
        b=classOf B₀ F hF (rowShift g hg α L hL) := by
  rw [edgePair (genericMem B₀ F hF) W]
  refine (movedSelector_eval_entries R M Q C D top G I Inc Act n zero one i S g hg u y hm
    F hF meet W _).trans ?_
  apply exists_congr; intro α
  apply exists_congr; intro L
  apply exists_congr; intro hL
  exact ⟨pair_inj (genericMem B₀ F hF) W,fun h => congrArg₂ (pair (genericMem B₀ F hF) W) h.1 h.2⟩

theorem movedSelector_functional (g : A) (hg : R g G) (u : CondUnique R M Q Act g)
    (y : A₀) (hm : Moves R M Q Act g z₀ (sel).val y.val)
    (F : Set P₀) (hF : GenericOver (obligations B₀) F)
    (meet : ∀ z : A, (∀ p : P₀, ∃ q≤p, R q.val z) → ∃ q∈F, R q.val z)
    (W : WModelOfZF (genericMem B₀ F hF)) :
    Functional (genericMem B₀ F hF) (classOf B₀ F hF y) := by
  have read := movedSelector_eval_edge R M Q C D top G I Inc Act n zero one i S g hg u y hm F hF meet W
  intro a b c hb hc
  obtain ⟨α,L,hL,ea,eb⟩ := (read a b).mp hb
  obtain ⟨α',L',hL',ea',ec⟩ := (read a c).mp hc
  have eq := literalCheck_eval_injective R M Q G I Inc Act top S.topCondition S.topLargest
    i S.supportIn S.topFixed F hF (ea.symm.trans ea')
  subst α'
  have eqL := S.cutoff.functional α L' L hL' hL
  subst L'
  exact eb.trans ec.symm

theorem movedSelector_block_member (g : A) (hg : R g G) (u : CondUnique R M Q Act g)
    (y : A₀) (hm : Moves R M Q Act g z₀ (sel).val y.val)
    (F : Set P₀) (hF : GenericOver (obligations B₀) F)
    (meet : ∀ z : A, (∀ p : P₀, ∃ q≤p, R q.val z) → ∃ q∈F, R q.val z)
    (W : WModelOfZF (genericMem B₀ F hF))
    (α L : A) (hL : Edge R C α L) :
    ∃ v, Edge (genericMem B₀ F hF) (classOf B₀ F hF y) (classOf B₀ F hF (ck α)) v ∧
      genericMem B₀ F hF v (classOf B₀ F hF
        (literalBlock R M Q L top G I Inc Act α n one i (S.rows α L hL))) := by
  refine ⟨classOf B₀ F hF (rowShift g hg α L hL),?_,?_⟩
  · exact (movedSelector_eval_edge R M Q C D top G I Inc Act n zero one i S g hg u y hm
      F hF meet W _ _).mpr ⟨α,L,hL,rfl,rfl⟩
  · exact (literalBlock_eval_members R M Q L top G I Inc Act α n one i (S.rows α L hL)
      F hF meet _).mpr ⟨(S.rows α L hL).column g hg ⟨zero,S.zeroIn α L hL⟩,rfl⟩

theorem movedSelector_tail (g h : A) (hg : R g G) (hh : R h G)
    (ug : CondUnique R M Q Act g) (uh : CondUnique R M Q Act h)
    (y z : A₀) (hY : Moves R M Q Act g z₀ (sel).val y.val) (hZ : Moves R M Q Act h z₀ (sel).val z.val)
    (F : Set P₀) (hF : GenericOver (obligations B₀) F)
    (meet : ∀ b : A, (∀ p : P₀, ∃ q≤p, R q.val b) → ∃ q∈F, R q.val b)
    (W : WModelOfZF (genericMem B₀ F hF)) (γ : A)
    (common : ∀ α L (hL : Edge R C α L), R γ α ∨ γ=α →
      (S.rows α L hL).column g hg ⟨zero,S.zeroIn α L hL⟩ =
        (S.rows α L hL).column h hh ⟨zero,S.zeroIn α L hL⟩) :
    Tail (genericMem B₀ F hF) (classOf B₀ F hF y) (classOf B₀ F hF z)
      (classOf B₀ F hF (ck D)) (classOf B₀ F hF (ck γ)) := by
  let val := classOf B₀ F hF
  have cover := literalCheck_eval_members R M Q G I Inc Act top S.topCondition S.topLargest
    i S.supportIn S.topFixed F hF meet
  have inj := literalCheck_eval_injective R M Q G I Inc Act top S.topCondition S.topLargest
    i S.supportIn S.topFixed F hF
  intro x hx hxγ
  obtain ⟨α,hα,eα⟩ := (cover D x).mp hx
  have eq : R γ α ∨ γ=α := by
    rcases hxγ with hm|he
    · obtain ⟨β,hβα,he⟩ := (cover α (val (ck γ))).mp (eα ▸ hm)
      exact .inl (inj he ▸ hβα)
    · exact .inr (inj (he.trans eα))
  obtain ⟨L,hL⟩ := S.cutoff.total α hα
  have hSame : rowShift g hg α L hL = rowShift h hh α L hL :=
    congrArg (rowAt R M Q C D top G I Inc Act n zero one i S α L hL) (common α L hL eq)
  refine ⟨val (rowShift g hg α L hL),?_,?_⟩
  · exact (movedSelector_eval_edge R M Q C D top G I Inc Act n zero one i S g hg ug y hY
      F hF meet W _ _).mpr ⟨α,L,hL,eα,rfl⟩
  · exact (movedSelector_eval_edge R M Q C D top G I Inc Act n zero one i S h hh uh z hZ
      F hF meet W _ _).mpr ⟨α,L,hL,eα,congrArg val hSame⟩

#print axioms movedSelector_functional
#print axioms movedSelector_tail
end
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableCohen
