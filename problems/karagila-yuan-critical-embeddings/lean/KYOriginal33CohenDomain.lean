import KYPortableCohenFamilyEval
import KYOriginal33HierarchyBounds

/-! Literal Cohen family rank bounds in the native symmetric model.
The local rows use one cutoff below κ; the global family can have
unbounded ranks for its values, but each of its entries lies in Vκ. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableCohen

open InternalLos InternalZF KYGroundModel ZFSyntax FiniteRowTransfer GroundHS GroundDischarge
open PortableCheck PortableMove
open KYForcingNames.Atomic (GenericOver)
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 1700000

noncomputable section
universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)
variable (Q C D top G I Inc Act one Ω i₀ : A)
local notation "z₀" => InternalOmega.zero R M
local notation "d" => nativeValues R M Q G I Inc Act
local notation "P₀" => Cond R nativeLanguage d
local notation "A₀" => HSCode R nativeLanguage d
local notation "B₀" => codeFrame R nativeLanguage d (native_code_laws R M Q G I Inc Act)
local instance : Preorder P₀ := codePreorder R nativeLanguage d (native_code_laws R M Q G I Inc Act)
local instance : Fact (CodeLaws R (codeLanguage nativeHSGuard)
    (codeValues Q (canonicalTags R M) ![G,I,Inc,Act,z₀])) :=
  ⟨native_code_laws R M Q G I Inc Act⟩
variable (S : FamilyActions R M Q C D top G I Inc Act one Ω i₀)
local notation "ck" => literalCheck R M Q G I Inc Act top S.topCondition i₀ S.seedIn S.topFixed
local notation "pairHS" => PortableSlice.pairHS R M Q G I Inc Act top S.topCondition S.topFixed S.combine
local notation "family" => literalGlobalFamily R M Q C D top G I Inc Act one Ω i₀ S
local notation "localFamily" => literalLocalFamily R M Q C D top G I Inc Act one Ω i₀ S
local notation "block" => blockAt R M Q C D top G I Inc Act one Ω i₀ S
variable (F : Set (Cond R nativeLanguage (nativeValues R M Q G I Inc Act)))
variable (hF : GenericOver
  (obligations (codeFrame R nativeLanguage (nativeValues R M Q G I Inc Act)
    (native_code_laws R M Q G I Inc Act))) F)
variable (meet : ∀ y : A, (∀ p : Cond R nativeLanguage (nativeValues R M Q G I Inc Act),
  ∃ q≤p, R q.val y) → ∃ q∈F, R q.val y)
local notation "V" => genericMem B₀ F hF
local notation "val" => classOf B₀ F hF
variable (W : WModelOfZF
  (genericMem (codeFrame R nativeLanguage (nativeValues R M Q G I Inc Act)
    (native_code_laws R M Q G I Inc Act)) F hF))

include meet in
theorem rooted_pair_entries {K : Type u} (x y : K → A₀) (t : A₀)
    (hT : ∀ p v, R (pair R M p v) t.val ↔ p=top ∧ ∃ k, v=(pairHS (x k) (y k)).val)
    (u : GenericModel B₀ F hF) (hu : V u (val t)) :
    ∃ k, u=pair V W (val (x k)) (val (y k)) := by
  have eval := top_root_eval_atomic_ground R M nativeHSGuard Q (canonicalTags R M)
    ![G,I,Inc,Act,z₀] t top S.topCondition S.topLargest
    (fun p z h => ((hT p z).mp h).1)
    (fun z h => native_HSCode_child R M Q G I Inc Act t z ⟨top,S.topCondition,h⟩) F hF meet u
  obtain ⟨w,hw,he⟩ := eval.1 hu
  obtain ⟨_,k,eq⟩ := (hT top w.val).1 hw
  have e : w=pairHS (x k) (y k) := Subtype.ext eq
  have read := PortableSlice.pairHS_eval R M Q G I Inc Act top S.topCondition
    S.topFixed S.combine S.topLargest F hF meet W (x k) (y k)
  exact ⟨k,he.trans ((congrArg val e).trans read)⟩

include meet in
theorem literalLocalFamily_entries (a L : A) (hL : Edge R C a L)
    (q : GenericModel B₀ F hF) (hq : V q (val (localFamily a L hL))) :
    ∃ n : {i : A // R i Ω}, q=pair V W (val (ck n.val)) (val (block a L hL n)) :=
  rooted_pair_entries R M Q C D top G I Inc Act one Ω i₀ S F hF meet W
    (fun n : {i : A // R i Ω} => ck n.val) (block a L hL) (localFamily a L hL)
    (literalLocalFamily_entry_exact R M Q C D top G I Inc Act one Ω i₀ S a L hL) q hq

include meet in
theorem literalGlobalFamily_entries (q : GenericModel B₀ F hF) (hq : V q (val family)) :
    ∃ a L, ∃ hL : Edge R C a L, q=pair V W (val (ck a)) (val (localFamily a L hL)) := by
  let K := {k : A × A // Edge R C k.1 k.2}
  let x (k : K) := ck k.val.1
  let y (k : K) := localFamily k.val.1 k.val.2 k.property
  have read (p u : A) : R (pair R M p u) (family).val ↔ p=top ∧
      ∃ k : K, u=(pairHS (x k) (y k)).val := by
    rw [literalGlobalFamily_entry_exact R M Q C D top G I Inc Act one Ω i₀ S]
    apply Iff.and Iff.rfl
    exact ⟨fun ⟨a,L,hL,e⟩ => ⟨⟨(a,L),hL⟩,e⟩,fun ⟨k,e⟩ => ⟨k.val.1,k.val.2,k.property,e⟩⟩
  obtain ⟨k,he⟩ := rooted_pair_entries R M Q C D top G I Inc Act one Ω i₀ S F hF meet W
    x y family read q hq
  exact ⟨k.val.1,k.val.2,k.property,he⟩

include meet in
theorem block_values_subset_cutoff (a L : A) (hL : Edge R C a L)
    (n : {i : A // R i Ω}) (r : GenericModel B₀ F hF)
    (hr : V r (val (block a L hL n))) : sub V r (val (ck L)) := by
  let t := S.rows a L hL n.val n.property
  have hm := literalBlock_eval_members R M Q L top G I Inc Act a n.val one t.1 t.2 F hF meet
  obtain ⟨ξ,he⟩ := (hm r).1 hr
  intro x hx
  obtain ⟨δ,hδ,_,eδ⟩ := (literalRow_eval_members R M Q L top G I Inc Act a n.val one t.1 t.2
    F hF meet ξ x).1 (he ▸ hx)
  let localCheck := literalCheck R M Q G I Inc Act top t.2.topCondition t.1 t.2.supportIn t.2.topFixed
  have same (b : A) : localCheck b=ck b := by
    apply Subtype.ext
    exact check_unique R M
      (literalCheck_exact R M Q G I Inc Act top t.2.topCondition t.1 t.2.supportIn t.2.topFixed b)
      (literalCheck_exact R M Q G I Inc Act top S.topCondition i₀ S.seedIn S.topFixed b)
  have eδ' : x=val (ck δ) := eδ.trans (congrArg val (same δ))
  exact (literalCheck_eval_members R M Q G I Inc Act top S.topCondition S.topLargest
    i₀ S.seedIn S.topFixed F hF meet L x).2 ⟨δ,hδ,eδ'⟩

include meet in
theorem literalGlobalFamily_in_succ_rank {κ X Y : GenericModel B₀ F hF}
    (hκ : CodedOrdinal V κ) (hNext : ∀ i, V i κ → V (InternalOmega.succ V W i) κ)
    (hX : HierarchyStage V W κ X)
    (hY : HierarchyStage V W (InternalOmega.succ V W κ) Y)
    (hStage : ∀ a L, Edge R C a L → R a L ∧ R Ω L ∧ V (val (ck L)) κ) :
    V (val family) Y := by
  have cover := literalCheck_eval_members R M Q G I Inc Act top S.topCondition
    S.topLargest i₀ S.seedIn S.topFixed F hF meet
  apply hierarchy_stage_succ_contains_subset V W hκ hX hY
  intro q hq
  obtain ⟨a,L,hL,rfl⟩ := literalGlobalFamily_entries R M Q C D top G I Inc Act one Ω i₀ S F hF meet W q hq
  obtain ⟨ha,hΩ,hLt⟩ := hStage a L hL
  have haL := (cover L _).2 ⟨a,ha,rfl⟩
  have haκ := hκ.1 _ _ haL hLt
  have haX := ordinal_sub_hierarchy_stage V W hκ hX _ haκ
  have localMem : V (val (localFamily a L hL)) X := by
    apply hierarchy_local_family_mem V W hκ hNext hX hLt
    intro p hp
    obtain ⟨n,hn⟩ := literalLocalFamily_entries R M Q C D top G I Inc Act one Ω i₀ S F hF meet W a L hL p hp
    have hLong : V (val (ck n.val)) (val (ck L)) := by
      have hnL : R n.val L := by
        -- This follows from transitivity of the cutoff ordinal.
        -- Only the checked cutoff is needed, not the ground ordinal proof.
        have hLO := CodedOrdinal.member V W hκ hLt
        have hnΩ := (cover Ω _).2 ⟨n.val,n.property,rfl⟩
        have hΩL := (cover L _).2 ⟨Ω,hΩ,rfl⟩
        obtain ⟨b,hb,he⟩ := (cover L (val (ck n.val))).1 (hLO.1 _ _ hnΩ hΩL)
        have inj := literalCheck_eval_injective R M Q G I Inc Act top S.topCondition
          S.topLargest i₀ S.seedIn S.topFixed F hF
        exact (inj he).symm ▸ hb
      exact (cover L _).2 ⟨n.val,hnL,rfl⟩
    exact ⟨_,_,hn,hLong,block_values_subset_cutoff R M Q C D top G I Inc Act one Ω i₀ S F hF meet a L hL n⟩
  exact hierarchy_stage_limit_pair_closed V W hκ hNext hX haX localMem

include meet in
theorem movedSelector_in_succ_rank {κ X Y : GenericModel B₀ F hF}
    (hκ : CodedOrdinal V κ) (hNext : ∀ i, V i κ → V (InternalOmega.succ V W i) κ)
    (hX : HierarchyStage V W κ X)
    (hY : HierarchyStage V W (InternalOmega.succ V W κ) Y)
    (n zero j : A) (T : SelectorActions R M Q C D top G I Inc Act n zero one j)
    (g : A) (hg : R g G) (hgUnique : CondUnique R M Q Act g)
    (y : A₀) (hy : Moves R M Q Act g z₀
      (literalSelector R M Q C D top G I Inc Act n zero one j T).val y.val)
    (hStage : ∀ a L, Edge R C a L → R a L ∧ V (val (ck L)) κ) :
    V (val y) Y := by
  let ckT := literalCheck R M Q G I Inc Act top T.topCondition j T.supportIn T.topFixed
  have same (a : A) : ckT a=ck a := by
    apply Subtype.ext
    exact check_unique R M
      (literalCheck_exact R M Q G I Inc Act top T.topCondition j T.supportIn T.topFixed a)
      (literalCheck_exact R M Q G I Inc Act top S.topCondition i₀ S.seedIn S.topFixed a)
  have cover := literalCheck_eval_members R M Q G I Inc Act top S.topCondition
    S.topLargest i₀ S.seedIn S.topFixed F hF meet
  apply hierarchy_stage_succ_contains_subset V W hκ hX hY
  intro q hq
  obtain ⟨a,L,hL,rfl⟩ := (movedSelector_eval_entries R M Q C D top G I Inc Act n zero one j T
    g hg hgUnique y hy F hF meet W q).1 hq
  obtain ⟨ha,hLt⟩ := hStage a L hL
  have haκ : V (val (ck a)) κ :=
    hκ.1 _ _ ((cover L _).2 ⟨a,ha,rfl⟩) hLt
  have haX : V (val (ckT a)) X := (same a).symm ▸ ordinal_sub_hierarchy_stage V W hκ hX _ haκ
  let t := T.rows a L hL
  let ξ := t.column g hg ⟨zero,T.zeroIn a L hL⟩
  let moved := movedRow R M Q C D top G I Inc Act n zero one j T g hg a L hL
  have valueSub : sub V (val moved) (val (ck L)) := by
    intro v hv
    have hv' : V v (val (literalRow R M Q L top G I Inc Act a n one j t ξ)) := hv
    obtain ⟨δ,hδ,_,e⟩ := (literalRow_eval_members R M Q L top G I Inc Act a n one j t F hF meet ξ v).1 hv'
    let ckRow := literalCheck R M Q G I Inc Act top t.topCondition j t.supportIn t.topFixed
    have he : ckRow δ=ck δ := by
      apply Subtype.ext
      exact check_unique R M
        (literalCheck_exact R M Q G I Inc Act top t.topCondition j t.supportIn t.topFixed δ)
        (literalCheck_exact R M Q G I Inc Act top S.topCondition i₀ S.seedIn S.topFixed δ)
    exact (cover L v).2 ⟨δ,hδ,e.trans (congrArg val he)⟩
  have hLO := CodedOrdinal.member V W hκ hLt
  obtain ⟨Z,hZ⟩ := hierarchy_stage_exists V W hLO
  have hr : V (val moved) X :=
    (hierarchy_stage_equation V W hκ hX _).2 ⟨_,Z,hLt,hZ,fun v hv =>
      ordinal_sub_hierarchy_stage V W hLO hZ v (valueSub v hv)⟩
  exact hierarchy_stage_limit_pair_closed V W hκ hNext hX haX hr

#print axioms movedSelector_in_succ_rank

#print axioms literalGlobalFamily_in_succ_rank

end
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableCohen
