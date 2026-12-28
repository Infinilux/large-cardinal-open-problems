import KYRemark32SequenceName

/-! Evaluation of a supported table, as a graph in the same native
symmetric quotient. The table and its domain are actual ground codes. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.Remark32
open InternalLos InternalZF InternalFoundation
open KYGroundModel ZFSyntax GroundDischarge GroundHS
open PortableMove PortableCheck PortableSlice
open KYForcingNames.Atomic (GenericOver)
set_option Elab.async false
set_option maxHeartbeats 1600000
noncomputable section
universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)
variable (Q G I Inc Act top : A)
local notation "z" => InternalOmega.zero R M
local notation "d" => nativeValues R M Q G I Inc Act
local notation "P₀" => Cond R nativeLanguage d
local notation "A₀" => HSCode R nativeLanguage d
local notation "B₀" => codeFrame R nativeLanguage d (native_code_laws R M Q G I Inc Act)
local instance : Preorder P₀ := codePreorder R nativeLanguage d (native_code_laws R M Q G I Inc Act)
local instance : Fact (CodeLaws R (codeLanguage nativeHSGuard)
    (codeValues Q (canonicalTags R M) ![G,I,Inc,Act,z])) :=
  ⟨native_code_laws R M Q G I Inc Act⟩

theorem exists_evaluated_sequence {L μ i : A}
    (ht : R top Q) (htop : ∀ p, R p Q → le R p top)
    (hf : ∀ g, R g G → CondMove R M Act g top top)
    (hm : MeetSupports R M G I Inc) (hi : R i I)
    (hL : ∀ n, R n μ → ∃! b, R (pair R M n b) L)
    (hHS : ∀ n b, R n μ → R (pair R M n b) L → ClosedHS R M b Q G I Inc Act z)
    (hFix : ∀ g, R g G → R (pair R M i g) Inc →
      ∀ n b, R n μ → R (pair R M n b) L → Moves R M Q Act g z b b)
    (F : Set P₀) (hF : GenericOver (obligations B₀) F)
    (W : WModelOfZF (genericMem B₀ F hF))
    (meet : ∀ y : A, (∀ p : P₀, ∃ q≤p, R q.val y) → ∃ q∈F, R q.val y) :
    ∃ B : GenericModel B₀ F hF, ∀ w,
      genericMem B₀ F hF w B ↔
        ∃ n, R n μ ∧ ∃ c b : A₀, Check R top n c.val ∧ R (pair R M n b.val) L ∧
          w=pair (genericMem B₀ F hF) W (classOf B₀ F hF c) (classOf B₀ F hF b) := by
  let V := genericMem B₀ F hF
  let val := classOf B₀ F hF
  obtain ⟨s,hs,_⟩ := exists_sequenceRoot R M (top:=top) hL
  let name : A₀ := ⟨s,(native_iff_closedHS R M Q G I Inc Act _).2
    (sequenceRoot_closedHS R M ht hf hm hi hs hHS hFix)⟩
  let mk := pairHS R M Q G I Inc Act top ht hf hm
  have eval (c b : A₀) : val (mk c b) = pair V W (val c) (val b) :=
    pairHS_eval R M Q G I Inc Act top ht hf hm htop F hF meet W c b
  refine ⟨val name,fun w => (top_root_eval_atomic_ground R M nativeHSGuard Q
    (canonicalTags R M) ![G,I,Inc,Act,z] name top ht htop
      (fun p y h => ((sequenceRoot_entry R M hs p y).1 h).1)
      (fun y h => native_HSCode_child R M Q G I Inc Act name y ⟨top,ht,h⟩)
      F hF meet w).trans ⟨?_,?_⟩⟩
  · rintro ⟨a,ha,e⟩
    obtain ⟨_,n,c,b,hn,hc,hb,he⟩ := (sequenceRoot_entry R M hs top a.val).1 ha
    let c' : A₀ := ⟨c,(native_iff_closedHS R M Q G I Inc Act _).2 (check_closedHS R M hc ht hi hf)⟩
    let b' : A₀ := ⟨b,(native_iff_closedHS R M Q G I Inc Act _).2 (hHS n b hn hb)⟩
    have eqn : a = mk c' b' := Subtype.ext he
    exact ⟨n,hn,c',b',hc,hb,e.trans ((congrArg val eqn).trans (eval c' b'))⟩
  · rintro ⟨n,hn,c,b,hc,hb,e⟩
    exact ⟨mk c b,(sequenceRoot_entry R M hs top _).2 ⟨rfl,n,c.val,b.val,hn,hc,hb,rfl⟩,
      e.trans (eval c b).symm⟩

#print axioms exists_evaluated_sequence
end
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.Remark32
