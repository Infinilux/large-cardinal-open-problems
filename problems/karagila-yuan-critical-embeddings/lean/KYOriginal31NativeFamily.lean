import KYOriginal31NativeSwap
import KYOriginalSupportIncidence

/-! The actual (stage, Cohen row) incidence set in the single-cell §3.1
symmetric model. The whole name is invariant under each group element;
its children are the individually hereditarily symmetric rows. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableCohen.Original31

open InternalLos InternalZF InternalFoundation
open KYGroundModel ZFSyntax FiniteRowTransfer GroundHS GroundDischarge
open PortableCheck PortableMove PortableGroundUltrapower
open KYForcingNames.Atomic (GenericOver)
open scoped Classical

set_option Elab.async false
set_option maxHeartbeats 320000
noncomputable section
universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)
variable (Q D G I Inc Act top i₀ one : A)
local notation "zero" => InternalOmega.zero R M
local notation "d" => nativeValues R M Q G I Inc Act
local notation "P₀" => Cond R nativeLanguage d
local notation "A₀" => HSCode R nativeLanguage d
local notation "B₀" => codeFrame R nativeLanguage d (native_code_laws R M Q G I Inc Act)
local instance : Preorder P₀ := codePreorder R nativeLanguage d (native_code_laws R M Q G I Inc Act)
local instance : Fact (CodeLaws R (codeLanguage nativeHSGuard)
    (codeValues Q (canonicalTags R M) ![G,I,Inc,Act,zero])) :=
  ⟨native_code_laws R M Q G I Inc Act⟩

def FlatItem (a ξ w : A) : Prop :=
  ∃ b y, Check R top a b ∧ RowName R M Q a top a zero ξ one y ∧
    w=pair R M top (PortableSlice.pairName R M top b y)

def flatItemAt {k} (Q top n₀ one a ξ w : Fin k) : Formula k :=
  let up (i : Fin k) := i.succ.succ.succ
  let body : Formula (k+3) := (checkAt (up top) (up a) 2).and
    ((rowNameAt (up Q) (up a) (up top) (up a) (up n₀) (up ξ) (up one) 1).and
      ((PortableSlice.pairNameAt (up top) 2 1 0).and (pairAt (up w) (up top) 0)))
  .ex (.ex (.ex body))

theorem realize_flatItemAt {k} (q t z o a ξ w : Fin k) (ρ : Fin k → A) :
    realize R (flatItemAt q t z o a ξ w) ρ ↔
    ∃ b y, Check R (ρ t) (ρ a) b ∧ RowName R M (ρ q) (ρ a) (ρ t) (ρ a) (ρ z) (ρ ξ) (ρ o) y ∧
      ρ w=pair R M (ρ t) (PortableSlice.pairName R M (ρ t) b y) := by
  simp only [flatItemAt,realize,realize_checkAt R,realize_rowNameAt R M,
    PortableSlice.realize_pairNameAt R M,realize_pairAt_any R M]
  constructor
  · rintro ⟨b,y,x,hb,hy,ex,ew⟩
    exact ⟨b,y,hb,hy,ew.trans (congrArg (pair R M (ρ t)) ex)⟩
  · rintro ⟨b,y,hb,hy,e⟩
    exact ⟨b,y,_,hb,hy,rfl,e⟩

def FlatRoot (T : A) : Prop :=
  ∀ w, R w T ↔ ∃ a ξ, R a D ∧ R ξ a ∧ FlatItem R M Q top one a ξ w

theorem exists_flatRoot : ∃ T, FlatRoot R M Q D top one T := by
  obtain ⟨P,hP⟩ := PortableEaston.Original.exists_rowKeyPool R M D
  let ρ : Fin 4 → A := ![Q,top,zero,one]
  let φ : Formula 6 := .ex (.ex
    ((pairAt 3 1 0).and (flatItemAt 4 5 6 7 1 0 2)))
  have read (p w : A) : realize R φ (extend w (extend p ρ)) ↔
      ∃ a ξ, p=pair R M a ξ ∧ FlatItem R M Q top one a ξ w := by
    simp only [φ,realize,realize_pairAt_any R M,realize_flatItemAt R M]
    rfl
  obtain ⟨T,hT,_⟩ := existsUnique_graph_root R M φ ρ P (by
    intro p hp
    obtain ⟨a,ξ,_,_,rfl⟩ := (hP p).1 hp
    obtain ⟨b,hb,hbu⟩ := existsUnique_check R M top a
    obtain ⟨v,hv,hvu⟩ := existsUnique_rowName R M Q a top a zero ξ one
    refine ⟨_,(read _ _).2 ⟨a,ξ,rfl,b,v,hb,hv,rfl⟩,?_⟩
    intro w hw
    obtain ⟨a',ξ',e,b',v',hb',hv',rfl⟩ := (read _ _).1 hw
    obtain ⟨rfl,rfl⟩ := pair_inj R M e
    exact congrArg (pair R M top)
      (congrArg₂ (PortableSlice.pairName R M top) (hbu _ hb') (hvu _ hv')))
  refine ⟨T,fun w => (hT w).trans ⟨?_,?_⟩⟩
  · rintro ⟨p,hp,hw⟩
    obtain ⟨a,ξ,ha,hξ,e⟩ := (hP p).1 hp
    obtain ⟨a',ξ',e',hw'⟩ := (read p w).1 hw
    obtain ⟨rfl,rfl⟩ := pair_inj R M (e.symm.trans e')
    exact ⟨a,ξ,ha,hξ,hw'⟩
  · rintro ⟨a,ξ,ha,hξ,hw⟩
    exact ⟨_,(hP _).2 ⟨a,ξ,ha,hξ,rfl⟩,(read _ _).2 ⟨a,ξ,rfl,hw⟩⟩

variable (S : StageActions R M Q D G I Inc Act top i₀ one)
variable (hCombine : PortableSlice.MeetSupports R M G I Inc)
local notation "ck" => literalCheck R M Q G I Inc Act top S.topCondition i₀ S.seedIn S.topFixed
local notation "row" => singleRow R M Q D G I Inc Act top i₀ one S
local notation "mk" => PortableSlice.pairHS R M Q G I Inc Act top S.topCondition S.topFixed hCombine

include S hCombine in
theorem flatRoot_entries {T : A} (hT : FlatRoot R M Q D top one T) (p v : A) :
    R (pair R M p v) T ↔ p=top ∧
      ∃ a, ∃ ha : R a D, ∃ ξ : {x : A // R x a}, v=(mk (ck a) (row a ha ξ)).val := by
  refine (hT (pair R M p v)).trans ⟨?_,?_⟩
  · rintro ⟨a,ξ,ha,hξ,b,y,hb,hy,he⟩
    let j : {x : A // R x a} := ⟨ξ,hξ⟩
    have eb := check_unique R M hb
      (literalCheck_exact R M Q G I Inc Act top S.topCondition i₀ S.seedIn S.topFixed a)
    obtain ⟨_,_,hu⟩ := existsUnique_rowName R M Q a top a zero ξ one
    have ey := (hu _ hy).trans
      (hu _ (singleRow_exact R M Q D G I Inc Act top i₀ one S a ha j)).symm
    obtain ⟨hp,ev⟩ := pair_inj R M he
    exact ⟨hp,a,ha,j,by simpa only [eb,ey,PortableSlice.pairHS,PortableSlice.pairHS2,PortableSlice.pairName] using ev⟩
  · rintro ⟨ht,a,ha,ξ,rfl⟩
    subst p
    exact ⟨a,ξ.val,ha,ξ.property,_,_,
      literalCheck_exact R M Q G I Inc Act top S.topCondition i₀ S.seedIn S.topFixed a,
      singleRow_exact R M Q D G I Inc Act top i₀ one S a ha ξ,rfl⟩

include S hCombine in
theorem flatRoot_HS {T : A} (hT : FlatRoot R M Q D top one T) :
    ClosedHS R M T Q G I Inc Act zero := by
  have entries (w : A) (hw : R w T) :
      ∃ a, ∃ ha : R a D, ∃ ξ : {x : A // R x a}, w = pair R M top (mk (ck a) (row a ha ξ)).val := by
    obtain ⟨a,ξ,ha,hξ,b,y,hb,hy,rfl⟩ := (hT w).1 hw
    obtain ⟨_,a',ha',ξ',e⟩ := (flatRoot_entries R M Q D G I Inc Act top i₀ one S hCombine hT top
      (PortableSlice.pairName R M top b y)).1
        ((hT _).2 ⟨a,ξ,ha,hξ,b,y,hb,hy,rfl⟩)
    exact ⟨a',ha',ξ',congrArg (pair R M top) e⟩
  have read := flatRoot_entries R M Q D G I Inc Act top i₀ one S hCombine hT
  have hmove (g : A) (hg : R g G) :
      Moves R M Q Act g zero T T := by
    apply (moves_iff_steps R M Q Act g zero T T).2
    let act (a : A) (ha : R a D) := (S.rows a ha).column g hg
    have pairMoves (a : A) (ha : R a D) (ξ : {x : A // R x a}) :
        Moves R M Q Act g zero (mk (ck a) (row a ha ξ)).val
          (mk (ck a) (row a ha (act a ha ξ))).val := by
      have hck := literalCheck_exact R M Q G I Inc Act top S.topCondition i₀ S.seedIn S.topFixed a
      have hR := singleRow_exact R M Q D G I Inc Act top i₀ one S a ha
      exact PortableSlice.pairName_move R M S.topCondition (S.topFixed g hg)
        (check_moves R M hck S.topCondition (S.topFixed g hg))
        (rowName_move R M (hR ξ) (hR (act a ha ξ)) ((S.rows a ha).moves g hg ξ)
          S.topCondition (S.topFixed g hg))
    constructor
    · intro p v _ hp
      obtain ⟨ep,a,ha,ξ,rfl⟩ := (read p v).1 hp
      subst p
      exact ⟨top,_,S.topCondition,(read top _).2 ⟨rfl,a,ha,act a ha ξ,rfl⟩,
        S.topFixed g hg,pairMoves a ha ξ⟩
    · intro p v _ hp
      obtain ⟨ep,a,ha,ξ,rfl⟩ := (read p v).1 hp
      subst p
      let η := (act a ha).symm ξ
      have he : act a ha η = ξ := (act a ha).apply_symm_apply ξ
      exact ⟨top,_,S.topCondition,(read top _).2 ⟨rfl,a,ha,η,rfl⟩,
        S.topFixed g hg,he ▸ pairMoves a ha η⟩
  refine closedHS_of_children R M
      (PortableSlice.localOK_of_rows R M (fun w hw => ?_) ⟨i₀,S.seedIn,fun g hg _ => hmove g hg⟩) ?_
  · obtain ⟨a,ha,ξ,e⟩ := entries w hw
    exact ⟨top,S.topCondition,(mk (ck a) (row a ha ξ)).val,e⟩
  · rintro v ⟨p,_,hp⟩
    obtain ⟨_,a,ha,ξ,e⟩ := (read p v).1 hp
    exact e.symm ▸ (PortableSlice.native_iff_closedHS R M Q G I Inc Act _).1
      (mk (ck a) (row a ha ξ)).property

include S hCombine in
theorem exists_native_flatFamily
    (F : Set P₀) (hF : GenericOver (obligations B₀) F)
    (W : WModelOfZF (genericMem B₀ F hF))
    (meet : ∀ y : A, (∀ p : P₀, ∃ q≤p, R q.val y) → ∃ q∈F, R q.val y) :
    ∃ B : GenericModel B₀ F hF, ∀ a v,
      genericMem B₀ F hF (pair (genericMem B₀ F hF) W a v) B ↔
        ∃ s, ∃ hs : R s D, ∃ ξ : {x : A // R x s},
          a=classOf B₀ F hF (ck s) ∧ v=classOf B₀ F hF (row s hs ξ) := by
  let V := genericMem B₀ F hF
  let val := classOf B₀ F hF
  obtain ⟨T,hT⟩ := exists_flatRoot R M Q D top one
  let name : A₀ := ⟨T,(PortableSlice.native_iff_closedHS R M Q G I Inc Act _).2
    (flatRoot_HS R M Q D G I Inc Act top i₀ one S hCombine hT)⟩
  have read := flatRoot_entries R M Q D G I Inc Act top i₀ one S hCombine hT
  have eval (a : A) (ha : R a D) (ξ : {x : A // R x a}) :
      val (mk (ck a) (row a ha ξ)) = pair V W (val (ck a)) (val (row a ha ξ)) :=
    PortableSlice.pairHS_eval R M Q G I Inc Act top S.topCondition S.topFixed hCombine
      S.topLargest F hF meet W (ck a) (row a ha ξ)
  refine ⟨val name,fun a v => (top_root_eval_atomic_ground R M nativeHSGuard Q
    (canonicalTags R M) ![G,I,Inc,Act,zero] name top S.topCondition S.topLargest
      (fun p y h => ((read p y).1 h).1)
      (fun y h => native_HSCode_child R M Q G I Inc Act name y ⟨top,S.topCondition,h⟩)
      F hF meet (pair V W a v)).trans ⟨?_,?_⟩⟩
  · rintro ⟨b,hb,e⟩
    obtain ⟨_,s,hs,ξ,he⟩ := (read top b.val).1 hb
    exact ⟨s,hs,ξ,pair_inj V W (e.trans ((congrArg val (Subtype.ext he)).trans (eval s hs ξ)))⟩
  · rintro ⟨s,hs,ξ,rfl,rfl⟩
    exact ⟨mk (ck s) (row s hs ξ),(read top _).2 ⟨rfl,s,hs,ξ,rfl⟩,(eval s hs ξ).symm⟩

#print axioms exists_flatRoot
#print axioms exists_native_flatFamily
end
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableCohen.Original31


