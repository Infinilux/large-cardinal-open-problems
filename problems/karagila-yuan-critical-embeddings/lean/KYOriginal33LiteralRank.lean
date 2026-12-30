import KYPortableCohenOrbitNegative
import KYOriginal33RankOrbit
import KYOriginal33CohenDomain

/-! Rank-domain negative for the native uniform-support source.
Unlike the Q4.2 splice, this rules out all rank-critical graph witnesses,
not just ultrapower-derived graphs. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableCohen

open InternalLos InternalZF
open KYGroundModel ZFSyntax FiniteRowTransfer
open PortableCheck PortableMove
open KYForcingNames.Atomic (GenericOver)
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 2800000
noncomputable section
universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)
variable (Q C D top G I Inc Act one zero Ω i₀ κ : A)
local notation "z₀" => InternalOmega.zero R M
local notation "d" => nativeValues R M Q G I Inc Act
local notation "P₀" => Cond R nativeLanguage d
local notation "A₀" => HSCode R nativeLanguage d
local notation "B₀" => codeFrame R nativeLanguage d (native_code_laws R M Q G I Inc Act)
local instance : Preorder P₀ := codePreorder R nativeLanguage d (native_code_laws R M Q G I Inc Act)
variable (Csys : FamilyActions R M Q C D top G I Inc Act one Ω i₀)
local notation "ck" => literalCheck R M Q G I Inc Act top Csys.topCondition i₀ Csys.seedIn Csys.topFixed
local notation "fam" => literalGlobalFamily R M Q C D top G I Inc Act one Ω i₀ Csys

theorem native_no_countableClosure_literalRank
    (hΩ : Ω=InternalOmega.omega R M) (Ssys : ∀ n : {n : A // R n Ω}, SData R M Q C D top G I Inc Act one zero n.val)
    (system : OrbitAction R M Q G I Inc Act top)
    (H : LiteralGroupLaws R M Q G I Inc Act)
    (pool : ∀ a L (hL : Edge R C a L), SwapPool R M Q C D top G I Inc Act one zero Ω i₀ Csys a L hL)
    (dPool : ∀ a L, Edge R C a L → DifferentBlockPool R M Q one zero Ω a L)
    (id : A) (hid : R id G) (fixId : ∀ p, R p Q → CondMove R M Act id p p)
    (bounded : ∀ (n : {n : A // R n Ω}) g (hg : R g G), ∃ γ, R γ κ ∧
      ∀ a L (hL : Edge R C a L), R γ a ∨ γ=a →
        ((Ssys n).2.rows a L hL).column id hid ⟨zero,(Ssys n).2.zeroIn a L hL⟩ =
        ((Ssys n).2.rows a L hL).column g hg ⟨zero,(Ssys n).2.zeroIn a L hL⟩)
    (F : Set P₀) (hF : GenericOver (obligations B₀) F)
    (meet : ∀ y : A, (∀ p : P₀, ∃ q≤p, R q.val y) → ∃ q∈F, R q.val y)
    (W : WModelOfZF (genericMem B₀ F hF))
    (hωκ : R Ω κ)
    (hSub : FiniteRowTransfer.Subset R D κ) (hCo : Cofinal R D κ)

    (hκg : CodedOrdinal R κ)
    (hStage : ∀ a L, Edge R C a L → R a L ∧ R Ω L ∧ R L κ)
    {Y N g : GenericModel B₀ F hF}
    (hY : HierarchyStage (genericMem B₀ F hF) W
      (InternalOmega.succ (genericMem B₀ F hF) W (classOf B₀ F hF (ck κ))) Y)
    (tN : Transitive (genericMem B₀ F hF) (fun x => genericMem B₀ F hF x N))
    (e : {x : GenericModel B₀ F hF // genericMem B₀ F hF x Y} →
      {x : GenericModel B₀ F hF // genericMem B₀ F hF x N})
    (hE : Preserves (On (genericMem B₀ F hF)) (On (genericMem B₀ F hF)) e)
    (hGraph : ∀ x y, Edge (genericMem B₀ F hF) g x.val y ↔ y=(e x).val)
    (hfix : ∀ x : {x : GenericModel B₀ F hF // genericMem B₀ F hF x Y},
      genericMem B₀ F hF x.val (classOf B₀ F hF (ck κ)) → (e x).val=x.val)
    (hmove : ∃ hk : genericMem B₀ F hF (classOf B₀ F hF (ck κ)) Y,
      genericMem B₀ F hF (classOf B₀ F hF (ck κ)) (e ⟨_,hk⟩).val ∧
        NativeOrdinal (genericMem B₀ F hF) (e ⟨_,hk⟩).val) :
    ¬ ClosedAt (genericMem B₀ F hF) (fun x => genericMem B₀ F hF x N)
      (InternalOmega.omega (genericMem B₀ F hF) W) := by
  let V := genericMem B₀ F hF
  let val := classOf B₀ F hF
  let ω := InternalOmega.omega V W
  let base (n : {n : A // R n Ω}) : A₀ :=
    literalSelector R M Q C D top G I Inc Act n.val zero one (Ssys n).1 (Ssys n).2
  let asIndex : {n : A // R n Ω} ≃ {n : A // R n (InternalOmega.omega R M)} :=
    Equiv.subtypeEquiv (Equiv.refl A) (fun n => Iff.of_eq (congrArg (R n) hΩ))
  obtain ⟨indices',readIndex⟩ := literalCheck_omega_index R M Q G I Inc Act top
    Csys.topCondition Csys.topLargest i₀ Csys.seedIn Csys.topFixed F hF meet W
  let indices := asIndex.trans indices'
  have hIndex (n : {n : A // R n Ω}) : (indices n).val=val (ck n.val) :=
    readIndex (asIndex n)
  have cover := literalCheck_eval_members R M Q G I Inc Act top Csys.topCondition Csys.topLargest
    i₀ Csys.seedIn Csys.topFixed F hF meet
  have omegaEq : val (ck Ω)=ω :=
    (congrArg (fun a => val (ck a)) hΩ).trans (omega_agrees_of_exact_members R M V W (fun a => val (ck a)) cover)
  have hSub' : FiniteRowTransfer.Subset V (val (ck D)) (val (ck κ)) := by
    intro a ha
    obtain ⟨b,hb,e⟩ := (cover D a).mp ha
    exact (cover κ a).mpr ⟨b,hSub b hb,e⟩
  have hCo' : Cofinal V (val (ck D)) (val (ck κ)) := by
    intro a ha
    obtain ⟨b,hb,e⟩ := (cover κ a).mp ha
    obtain ⟨x,hx,hLe⟩ := hCo b hb
    refine ⟨val (ck x),(cover D _).mpr ⟨x,hx,rfl⟩,?_⟩
    exact hLe.elim (fun h => .inl ((cover x a).mpr ⟨b,h,e⟩)) (fun h => .inr (e.trans (congrArg (fun y => val (ck y)) h)))
  have hωκ' : V ω (val (ck κ)) := omegaEq ▸ (cover κ _).mpr ⟨Ω,hωκ,rfl⟩
  have rows := literalGlobalFamily_allRows R M Q C D top G I Inc Act one zero Ω i₀ Csys
    hΩ H pool F hF meet W
  have disjoint := literalGlobalFamily_disjointBlocks R M Q C D top G I Inc Act one zero Ω i₀ Csys
    dPool F hF meet W

  have branches (n : {n : A // R n Ω}) g (y : A₀) (hg : R g G)
      (hMove : Moves R M Q Act g z₀ (base n).val y.val) :
      Functional V (val y) ∧ Selector V (val (ck D)) (val fam) (val y) (indices n).val ∧
        ∃ b, V b (val (ck κ)) ∧ Tail V (val (base n)) (val y) (val (ck D)) b := by
    let i := (Ssys n).1
    let S := (Ssys n).2
    change Moves R M Q Act g z₀ (literalSelector R M Q C D top G I Inc Act n.val zero one i S).val y.val at hMove
    refine ⟨movedSelector_functional R M Q C D top G I Inc Act n.val zero one i S g hg (H.unique g hg)
        y hMove F hF meet W,?_,?_⟩
    · rw [hIndex n]
      exact movedSelector_selects_global R M Q C D top G I Inc Act one zero Ω i₀ Csys n.val i S
        g hg (H.unique g hg) n.property y hMove F hF meet W
    · obtain ⟨γ,hγκ,hBound⟩ := bounded n g hg
      let baseName := literalSelector R M Q C D top G I Inc Act n.val zero one i S
      have hBase := identity_moves R M Q Act id z₀ baseName.val fixId
      have hTail := movedSelector_tail R M Q C D top G I Inc Act n.val zero one i S id g hid hg
        (H.unique id hid) (H.unique g hg) baseName y hBase hMove F hF meet W γ hBound
      have eD := literalCheck_agrees R M Q C D top G I Inc Act one zero Ω i₀ Csys n.val i S D
      have eγ := literalCheck_agrees R M Q C D top G I Inc Act one zero Ω i₀ Csys n.val i S γ
      refine ⟨val (ck γ),(cover κ _).mpr ⟨γ,hγκ,rfl⟩,?_⟩
      simpa only [eD,eγ] using hTail
  let NameQuery : Formula 8 := selectorNameAt 2 3 4 5 1 6 7 0
  let params : Fin 6 → A := ![Q,C,D,top,zero,one]
  have hs (n : A) (hn : R n Ω) (u : A) :
      realize R NameQuery (extend u (extend n params)) ↔ u=(base ⟨n,hn⟩).val :=
    exact_selector_formula R M Q C D top G I Inc Act one zero n (Ssys ⟨n,hn⟩).1 u (Ssys ⟨n,hn⟩).2
  have proper (n : {n : A // R n Ω}) :
      ClosedHS R M (base n).val Q G I Inc Act z₀ :=
    (realize_admittedHSAt_any R M 0 1 5 6 7 8 9 (extend (base n).val d)).mp (base n).property
  obtain ⟨𝒮,h𝒮⟩ := exists_selector_orbit_value R M Q G I Inc Act Ω top NameQuery params system
    (fun n => (base n).val) proper hs F hF meet
  have hκ : CodedOrdinal V (val (ck κ)) := by
    constructor
    · intro x y hxy hy
      obtain ⟨b,hb,rfl⟩ := (cover κ y).1 hy
      obtain ⟨a,ha,rfl⟩ := (cover b x).1 hxy
      exact (cover κ _).2 ⟨a,hκg.1 a b ha hb,rfl⟩
    · intro x y hx hy
      obtain ⟨a,ha,rfl⟩ := (cover κ x).1 hx
      obtain ⟨b,hb,rfl⟩ := (cover κ y).1 hy
      rcases hκg.2 a b ha hb with eq | ha' | hb'
      · exact .inl (congrArg (fun z => val (ck z)) eq)
      · exact .inr (.inl ((cover b _).2 ⟨a,ha',rfl⟩))
      · exact .inr (.inr ((cover a _).2 ⟨b,hb',rfl⟩))
  have hGroundNext (b : A) (hb : R b κ) : R (InternalOmega.succ R M b) κ := by
    obtain ⟨a,ha,hba⟩ := hCo b hb
    obtain ⟨L,hL⟩ := Csys.cutoff.total a ha
    obtain ⟨haL,_,hLκ⟩ := hStage a L hL
    have hLO := CodedOrdinal.member R M hκg hLκ
    have hbL : R b L := hba.elim (fun h => hLO.1 b a h haL) (fun eq => eq.symm ▸ haL)
    have hbO := CodedOrdinal.member R M hκg hb
    rcases CodedOrdinal.eq_or_mem_of_sub R M (CodedOrdinal.succ R M hbO) hLO
      (CodedOrdinal.succ_sub R M hLO hbL) with e | h
    · exact e.symm ▸ hLκ
    · exact hκg.1 _ _ h hLκ
  have checkSucc (b : A) :
      val (ck (InternalOmega.succ R M b))=InternalOmega.succ V W (val (ck b)) := by
    apply ext V W
    intro x
    constructor
    · intro h
      obtain ⟨a,ha,rfl⟩ := (cover (InternalOmega.succ R M b) x).1 h
      rcases (InternalOmega.mem_succ R M b a).1 ha with eq | ha
      · exact (InternalOmega.mem_succ V W _ _).2 (.inl (congrArg (fun z => val (ck z)) eq))
      · exact (InternalOmega.mem_succ V W _ _).2 (.inr ((cover b _).2 ⟨a,ha,rfl⟩))
    · intro h
      rcases (InternalOmega.mem_succ V W (val (ck b)) x).1 h with eq | hx
      · exact (cover (InternalOmega.succ R M b) x).2
          ⟨b,(InternalOmega.mem_succ R M b b).2 (.inl rfl),eq⟩
      · obtain ⟨a,ha,eq⟩ := (cover b x).1 hx
        exact (cover (InternalOmega.succ R M b) x).2
          ⟨a,(InternalOmega.mem_succ R M b a).2 (.inr ha),eq⟩
  have hSucc (b : GenericModel B₀ F hF) (hb : V b (val (ck κ))) :
      V (InternalOmega.succ V W b) (val (ck κ)) := by
    obtain ⟨a,ha,rfl⟩ := (cover κ b).1 hb
    exact (cover κ _).2 ⟨InternalOmega.succ R M a,hGroundNext a ha,(checkSucc a).symm⟩
  obtain ⟨X,hX⟩ := hierarchy_stage_exists V W hκ
  have ty := hierarchy_stage_transitive V W (CodedOrdinal.succ V W hκ) hY
  have hStageW (a L : A) (he : Edge R C a L) :
      R a L ∧ R Ω L ∧ V (val (ck L)) (val (ck κ)) := by
    obtain ⟨ha,hΩ,hL⟩ := hStage a L he
    exact ⟨ha,hΩ,(cover κ _).2 ⟨L,hL,rfl⟩⟩
  have hDY : V (val (ck D)) Y :=
    hierarchy_stage_succ_contains_subset V W hκ hX hY
      (fun x hx => ordinal_sub_hierarchy_stage V W hκ hX x (hSub' x hx))
  have hCY : V (val fam) Y :=
    literalGlobalFamily_in_succ_rank R M Q C D top G I Inc Act one Ω i₀ Csys F hF meet W
      hκ hSucc hX hY hStageW
  have h𝒮Y (v : GenericModel B₀ F hF) (hv : V v 𝒮) : V v Y := by
    obtain ⟨n,g,y,hg,hM,rfl⟩ := (h𝒮 v).1 hv
    exact movedSelector_in_succ_rank R M Q C D top G I Inc Act one Ω i₀ Csys F hF meet W
      hκ hSucc hX hY n.val zero (Ssys n).1 (Ssys n).2 g hg (H.unique g hg) y hM
      (fun a L he => ⟨(hStageW a L he).1,(hStageW a L he).2.2⟩)
  let f (i : Index V ω) := val (base (indices.symm i))
  have baseMem (i : Index V ω) : V (f i) 𝒮 := by
    let n := indices.symm i
    exact (h𝒮 (f i)).2 ⟨n,id,base n,hid,identity_moves R M Q Act id z₀ (base n).val fixId,rfl⟩
  have baseFacts (i : Index V ω) : Functional V (f i) ∧ Selector V (val (ck D)) (val fam) (f i) i.val := by
    let n := indices.symm i
    have h := branches n id (base n) hid (identity_moves R M Q Act id z₀ (base n).val fixId)
    refine ⟨h.1,?_⟩
    simpa only [n,Equiv.apply_symm_apply] using h.2.1
  have orbit : OrbitFamily V (val (ck D)) (val fam) (val (ck κ)) ω 𝒮 f := by
    refine ⟨baseMem,?_⟩
    intro x hx
    obtain ⟨n,g,y,hg,hM,rfl⟩ := (h𝒮 x).1 hx
    have h := branches n g y hg hM
    exact ⟨indices n,by simpa only [f,Equiv.symm_apply_apply] using h⟩
  have hOrd : NativeOrdinal V (val (ck κ)) := by
    refine ⟨fun a b ha hb => hκ.1 b a hb ha,?_⟩
    intro a ha b c hb hc
    exact (CodedOrdinal.member V W hκ ha).1 c b hc hb
  obtain ⟨hk,hM,hI⟩ := hmove
  exact not_closed_of_owned_rank_orbits W ty tN e hE hk hDY hCY h𝒮Y hGraph
    (fun b hb => hfix _ hb) hM hI hOrd hωκ' hSub' hCo' rows.1
    (fun i => (baseFacts i).1) (fun i => (baseFacts i).2) rows.2 disjoint orbit

#print axioms native_no_countableClosure_literalRank
end
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableCohen
