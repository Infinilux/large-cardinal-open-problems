import KYRemark32SequenceEval
import KYRemark32SupportTable
import KYRemark32DCTransfer

/-! Once a selector's graph has been recovered in the ground, the
symmetric quotient owns the original ordinary function, not just its
evaluated coordinates. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.Remark32
open InternalLos InternalZF InternalSeed InternalFoundation
open KYGroundModel ZFSyntax GroundDischarge GroundHS PortableMove PortableCheck PortableSlice
open KYGroundModel.PortableMeasure (NamedChoice)
open KYForcingNames.Atomic (GenericOver)
set_option Elab.async false
set_option maxHeartbeats 1450000
noncomputable section
universe u v
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)
variable (Q G I Inc Act top : A)
local notation "z" => InternalOmega.zero R M
local notation "d" => nativeValues R M Q G I Inc Act
local notation "P₀" => Cond R nativeLanguage d
local notation "A₀" => HSCode R nativeLanguage d
local notation "B₀" => codeFrame R nativeLanguage d (native_code_laws R M Q G I Inc Act)
local instance : Preorder P₀ := codePreorder R nativeLanguage d (native_code_laws R M Q G I Inc Act)

theorem owns_ordinary_graph_of_ground_selector
    (F : Set P₀) (hF : GenericOver (obligations B₀) F)
    {O : Type v} (S : O → O → Prop)
    (W : WModelOfZF (genericMem B₀ F hF)) (N : WModelOfZF S) (e : EndExtension (genericMem B₀ F hF) S)
    (ht : R top Q) (htop : ∀ p, R p Q → le R p top)
    (hAct : ∀ g, R g G → CondMove R M Act g top top)
    (hm : MeetSupports R M G I Inc) (i₀ : A) (hi₀ : R i₀ I)
    (meet : ∀ y : A, (∀ p : P₀, ∃ q≤p, R q.val y) → ∃ q∈F, R q.val y)
    (AC : NamedChoice R M) {μ L D : A}
    (short : CommonSupportOfLength R M μ G I Inc)
    (fn : FunctionCode R M L μ D)
    (hHS : ∀ i b, Edge R M L i b → ClosedHS R M b Q G I Inc Act z)
    {X f : O} (hf : FunctionCode S N f
      (e.map (classOf B₀ F hF (literalCheck R M Q G I Inc Act top ht i₀ hi₀ hAct μ))) X)
    (hMatch : ∀ i (b : A₀), Edge R M L i b.val →
      Edge S N f (e.map (classOf B₀ F hF (literalCheck R M Q G I Inc Act top ht i₀ hi₀ hAct i))) (e.map (classOf B₀ F hF b))) :
    ∃ B : GenericModel B₀ F hF, e.map B=f := by
  let ck := literalCheck R M Q G I Inc Act top ht i₀ hi₀ hAct
  have exactC (n : A) : Check R top n (ck n).val :=
    literalCheck_exact R M Q G I Inc Act top ht i₀ hi₀ hAct n
  obtain ⟨j,hj,hfix⟩ := common_support_of_owned_table R M AC fn short hHS
  have fn' (i : A) (hi : R i μ) : ∃! b, R (pair R M i b) L := by
    obtain ⟨b,_,hb⟩ := fn.total i hi
    exact ⟨b,hb,fun b' hb' => fn.single i b' b hb' hb⟩
  obtain ⟨B,hB⟩ := exists_evaluated_sequence R M Q G I Inc Act top ht htop hAct hm hj fn'
    (fun i b _ hb => hHS i b hb) (fun g hg hj' i b _ hb => hfix g hg hj' i b hb) F hF W meet
  have cover := literalCheck_eval_members R M Q G I Inc Act top ht htop i₀ hi₀ hAct F hF meet
  refine ⟨B,ext S N _ _ (fun p => ⟨?_,?_⟩)⟩
  · intro hp
    obtain ⟨p',hp',rfl⟩ := e.lift_member B p hp
    obtain ⟨i,_,c,b,hc,hb,rfl⟩ := (hB p').1 hp'
    have ec : c = ck i := Subtype.ext (check_unique R M hc (exactC i))
    subst c
    rw [e.pair_map (genericMem B₀ F hF) S W N]
    exact hMatch i b hb
  · intro hp
    obtain ⟨i,y,hi,_,rfl⟩ := hf.entries p hp
    obtain ⟨iw,hiw,eiw⟩ := e.lift_member (classOf B₀ F hF (ck μ)) i hi
    obtain ⟨j,hj,ej⟩ := (cover μ iw).1 hiw
    have ei : i = e.map (classOf B₀ F hF (ck j)) := eiw.symm.trans (congrArg e.map ej)
    simp only [ei] at hp ⊢
    obtain ⟨b,_,hb⟩ := fn.total j hj
    let bn : A₀ := ⟨b,(native_iff_closedHS R M Q G I Inc Act b).2 (hHS j b hb)⟩
    have ey : y = e.map (classOf B₀ F hF bn) := hf.single _ _ _ hp (hMatch j bn hb)
    rw [ey,← e.pair_map (genericMem B₀ F hF) S W N]
    exact (e.mem_iff _ _).2 ((hB _).2 ⟨j,hj,ck j,bn,exactC j,hb,rfl⟩)

#print axioms owns_ordinary_graph_of_ground_selector
end
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.Remark32
