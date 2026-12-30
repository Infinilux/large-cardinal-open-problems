import KYPortableCohenDisjoint

set_option Elab.async false
set_option maxHeartbeats 3300000

/-! The actual f_n translations choose from the literal global C,
not merely from isomorphic or separately interpreted blocks. -/

namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableCohen

open InternalLos InternalZF
open KYGroundModel ZFSyntax FiniteRowTransfer
open PortableCheck PortableMove
open KYForcingNames.Atomic (GenericOver)
open scoped Classical

noncomputable section
universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)
variable (Q C D top G I Inc Act one zero Ω i₀ : A)
local notation "z₀" => InternalOmega.zero R M
local notation "d" => nativeValues R M Q G I Inc Act
local notation "P₀" => Cond R nativeLanguage d
local notation "A₀" => HSCode R nativeLanguage d
local notation "B₀" => codeFrame R nativeLanguage d (native_code_laws R M Q G I Inc Act)
local instance : Preorder P₀ := codePreorder R nativeLanguage d (native_code_laws R M Q G I Inc Act)
variable (Csys : FamilyActions R M Q C D top G I Inc Act one Ω i₀)
local notation "ckC" => literalCheck R M Q G I Inc Act top Csys.topCondition i₀ Csys.seedIn Csys.topFixed
local notation "fam" => literalGlobalFamily R M Q C D top G I Inc Act one Ω i₀ Csys
local notation "localFam" => literalLocalFamily R M Q C D top G I Inc Act one Ω i₀ Csys
local notation "block" => blockAt R M Q C D top G I Inc Act one Ω i₀ Csys

variable (n i : A) (S : SelectorActions R M Q C D top G I Inc Act n zero one i)
local notation "ckS" => literalCheck R M Q G I Inc Act top S.topCondition i S.supportIn S.topFixed
local notation "sel" => literalSelector R M Q C D top G I Inc Act n zero one i S

theorem literalCheck_agrees (a : A) : ckS a=ckC a :=
  Subtype.ext (check_unique R M
    (literalCheck_exact R M Q G I Inc Act top S.topCondition i S.supportIn S.topFixed a)
    (literalCheck_exact R M Q G I Inc Act top Csys.topCondition i₀ Csys.seedIn Csys.topFixed a))

theorem literalStageBlock_agrees (a L : A) (hL : Edge R C a L) (hn : R n Ω) :
    literalBlock R M Q L top G I Inc Act a n one i (S.rows a L hL)=block a L hL ⟨n,hn⟩ := by
  let sr := Csys.rows a L hL n hn
  have hx := literalBlock_exact R M Q L top G I Inc Act a n one i (S.rows a L hL)
  have hy := literalBlock_exact R M Q L top G I Inc Act a n one sr.1 sr.2
  exact Subtype.ext (ext R M _ _ fun w => (hx w).trans (hy w).symm)

theorem movedSelector_selects_global (g : A) (hg : R g G) (hgSingle : CondUnique R M Q Act g)
    (hn : R n Ω) (y : A₀) (hy : Moves R M Q Act g z₀ (sel).val y.val)
    (F : Set P₀) (hF : GenericOver (obligations B₀) F)
    (meet : ∀ y : A, (∀ p : P₀, ∃ q≤p, R q.val y) → ∃ q∈F, R q.val y)
    (W : WModelOfZF (genericMem B₀ F hF)) :
    Selector (genericMem B₀ F hF) (classOf B₀ F hF (ckC D)) (classOf B₀ F hF (fam))
      (classOf B₀ F hF y) (classOf B₀ F hF (ckC n)) := by
  let V := genericMem B₀ F hF
  let val := classOf B₀ F hF
  have cover := literalCheck_eval_members R M Q G I Inc Act top Csys.topCondition Csys.topLargest
    i₀ Csys.seedIn Csys.topFixed F hF meet
  intro x hx
  obtain ⟨a,ha,hx⟩ := (cover D x).mp hx
  obtain ⟨L,hL⟩ := Csys.cutoff.total a ha
  have hGlobal : Edge V (val (fam)) x (val (localFam a L hL)) :=
    (literalGlobalFamily_eval_edge R M Q C D top G I Inc Act one Ω i₀ Csys F hF meet W x _).mpr
      ⟨a,L,hL,hx,rfl⟩
  have hLocal : Edge V (val (localFam a L hL)) (val (ckC n)) (val (block a L hL ⟨n,hn⟩)) :=
    (literalLocalFamily_eval_edge R M Q C D top G I Inc Act one Ω i₀ Csys a L hL F hF meet W _ _).mpr
      ⟨⟨n,hn⟩,rfl,rfl⟩
  obtain ⟨v,hEdge,hMem⟩ := movedSelector_block_member R M Q C D top G I Inc Act n zero one i S
    g hg hgSingle y hy F hF meet W a L hL
  have hIndex := literalCheck_agrees R M Q C D top G I Inc Act one zero Ω i₀ Csys n i S a
  have hBlock := literalStageBlock_agrees R M Q C D top G I Inc Act one zero Ω i₀ Csys n i S a L hL hn
  refine ⟨val (localFam a L hL), val (block a L hL ⟨n,hn⟩),v,hGlobal,hLocal,?_,?_⟩
  · rw [hx,←hIndex]
    exact hEdge
  · rw [←hBlock]
    exact hMem

#print axioms movedSelector_selects_global
end
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableCohen
