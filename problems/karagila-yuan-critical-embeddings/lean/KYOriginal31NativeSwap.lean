import KYOriginal31PaddedChoice
import KYPortableCohenNoChoiceNative

/-! The high-stage transposition from §3.1. A single padded block z₀ is
only the existing tuple codec's tag and does not add any countable blocks. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableCohen.Original31

open InternalLos InternalZF
open KYGroundModel ZFSyntax FiniteRowTransfer GroundHS
open PortableCheck PortableMove PortableGroundUltrapower
open KYForcingNames.Atomic (GenericOver)
open scoped Classical

set_option Elab.async false
set_option maxHeartbeats 1400000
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

structure StageRows (a : A) : Type u where
  column : ∀ g, R g G → {ξ : A // R ξ a} ≃ {ξ : A // R ξ a}
  moves : ∀ g (hg : R g G) ξ,
    RowMove R M Q a Act a zero one g ξ.val (column g hg ξ).val
  support : ∀ ξ, ∃ i, R i I ∧ ∀ g (hg : R g G),
    R (pair R M i g) Inc → column g hg ξ=ξ

structure StageActions : Type u where
  topCondition : R top Q
  topLargest : ∀ p, R p Q → le R p top
  topFixed : ∀ g, R g G → CondMove R M Act g top top
  seedIn : R i₀ I
  rows : ∀ a, R a D → StageRows R M Q G I Inc Act one a

variable (S : StageActions R M Q D G I Inc Act top i₀ one)
local notation "ck" => literalCheck R M Q G I Inc Act top S.topCondition i₀ S.seedIn S.topFixed

def singleRow (a : A) (ha : R a D) (ξ : {x : A // R x a}) : A₀ := by
  let t := Classical.choose (existsUnique_rowName R M Q a top a zero ξ.val one).exists
  have ht : RowName R M Q a top a zero ξ.val one t :=
    Classical.choose_spec (existsUnique_rowName R M Q a top a zero ξ.val one).exists
  refine ⟨t,(realize_admittedHSAt_any R M 0 1 5 6 7 8 9 (extend t d)).2 ?_⟩
  obtain ⟨i,hi,hFix⟩ := (S.rows a ha).support ξ
  exact rowName_closedHS R M ht S.topCondition hi S.topFixed (fun g hg hInc => by
    have hm := (S.rows a ha).moves g hg ξ
    rwa [hFix g hg hInc] at hm)

theorem singleRow_exact (a : A) (ha : R a D) (ξ : {x : A // R x a}) :
    RowName R M Q a top a zero ξ.val one (singleRow R M Q D G I Inc Act top i₀ one S a ha ξ).val :=
  Classical.choose_spec (existsUnique_rowName R M Q a top a zero ξ.val one).exists

structure SwapLaws (K : A) : Prop where
  fn : ConditionsFunctional R M Q
  merge : CompatibleMerge R M Q
  bitDiff : one ≠ zero
  stageTrans : ∀ a, R a D → TransSet R a
  rowFresh : ∀ a, R a D → ∀ p, R p Q → ∀ ξ, R ξ a →
    ∃ ζ, R ζ a ∧ ξ ≠ ζ ∧ FreshRow R M p a zero ζ
  columnFresh : ∀ a, R a D → ∀ p, R p Q → ∃ δ, R δ a ∧ FreshColumn R M p a δ
  writes : ∀ a ξ ζ δ, R a D → R ξ a → R ζ a → R δ a → ξ ≠ ζ →
    R (writeOpposite R M a zero ξ ζ δ one zero) Q
  supportBound : ∀ m, R m I → ∃ b, R b K ∧
    ∀ a (ha : R a D), R b a → ∀ ξ ζ (hξ : R ξ a) (hζ : R ζ a), ξ ≠ ζ →
      ∃ hg : R (literalSwap R M a zero ξ ζ zero) G,
        R (pair R M m (literalSwap R M a zero ξ ζ zero)) Inc ∧
        (S.rows a ha).column (literalSwap R M a zero ξ ζ zero) hg ⟨ξ,hξ⟩ = ⟨ζ,hζ⟩
  conditionImage : ∀ a p ξ ζ, R a D → R p Q → R ξ a → R ζ a → ξ ≠ ζ →
    ∃ q, R q Q ∧ CondMove R M Act (literalSwap R M a zero ξ ζ zero) p q ∧
      BitImage R M a zero ξ ζ p q

local notation "row" => singleRow R M Q D G I Inc Act top i₀ one S

def FamilyRead (F : Set P₀) (hF : GenericOver (obligations B₀) F)
    (W : WModelOfZF (genericMem B₀ F hF)) (B : GenericModel B₀ F hF) : Prop :=
  ∀ a v, genericMem B₀ F hF (pair (genericMem B₀ F hF) W a v) B →
    ∃ s, ∃ hs : R s D, ∃ ξ : {x : A // R x s}, a=classOf B₀ F hF (ck s) ∧ v=classOf B₀ F hF (row s hs ξ)

/-- The domain d and graph f are both objects in the same source W.
The proof uses no new generic through a common extension. -/
theorem no_unbounded_padded_choice {K : A}
    (F : Set P₀) (hF : GenericOver (obligations B₀) F)
    (W : WModelOfZF (genericMem B₀ F hF))
    (swap : SwapLaws R M Q D G I Inc Act top i₀ one S K)
    (cov : ClaimCovariance R M Q G I Inc Act)
    (meet : ∀ y : A, (∀ p : P₀, ∃ q≤p, R q.val y) → ∃ q∈F, R q.val y)
    (B : GenericModel B₀ F hF)
    (read : FamilyRead R M Q D G I Inc Act top i₀ one S F hF W B)
    (D₀ f : GenericModel B₀ F hF)
    (hsub : sub (genericMem B₀ F hF) D₀ (classOf B₀ F hF (ck K)))
    (hco : ∀ b, genericMem B₀ F hF b (classOf B₀ F hF (ck K)) → ∃ i, genericMem B₀ F hF i D₀ ∧ genericMem B₀ F hF b i)
    (htotal : ∀ i, genericMem B₀ F hF i D₀ → ∃! v, ordEdge (genericMem B₀ F hF) W f i v)
    (hdom : ∀ i v, ordEdge (genericMem B₀ F hF) W f i v → genericMem B₀ F hF i D₀)
    (hpad : ∀ i v, genericMem B₀ F hF i D₀ → ordEdge (genericMem B₀ F hF) W f i v → PaddedRow (genericMem B₀ F hF) W B i v) : False := by
  let V := genericMem B₀ F hF
  let val := classOf B₀ F hF
  revert htotal hdom hpad
  refine Quotient.inductionOn f (fun f htotal hdom hpad => ?_)
  have hfHS := (realize_admittedHSAt_any R M 0 1 5 6 7 8 9 (extend f.val d)).mp f.property
  have hLocal := (closedHS_iff_every_internal_descendant R M f.val Q G I Inc Act zero).mp hfHS
    f.val (fun _ h _ => h)
  obtain ⟨m,hm,hSupp⟩ := (uniformSym_exact R M f.val Q G I Inc Act zero).mp hLocal.2
  obtain ⟨b,hb,hBound⟩ := swap.supportBound m hm
  have cover := literalCheck_eval_members R M Q G I Inc Act top S.topCondition S.topLargest
    i₀ S.seedIn S.topFixed F hF meet
  have inj := literalCheck_eval_injective R M Q G I Inc Act top S.topCondition S.topLargest
    i₀ S.seedIn S.topFixed F hF
  have reflects {x y : A} (h : V (val (ck x)) (val (ck y))) : R x y := by
    obtain ⟨x',hx',e⟩ := (cover y _).1 h
    exact (inj e).symm ▸ hx'
  obtain ⟨i,hi,hbi⟩ := hco _ ((cover K _).2 ⟨b,hb,rfl⟩)
  obtain ⟨j,_,ej⟩ := (cover K i).1 (hsub i hi)
  obtain ⟨v,hv,_⟩ := htotal i hi
  obtain ⟨a,hav,hia⟩ := hpad i v hi hv
  obtain ⟨s,hs,ξ,es,ev⟩ := read a v hav
  change i=val (ck j) at ej
  change a=val (ck s) at es
  change v=val (row s hs ξ) at ev
  have hbJ : R b j := reflects ((congrArg (fun x => V (val (ck b)) x) ej).mp hbi)
  have hjS : R j s := reflects ((congrArg (V (val (ck j))) es).mp
    ((congrArg (fun x => V x a) ej).mp hia))
  have hbS : R b s := swap.stageTrans s hs j b hjS hbJ
  have cvt (x y : GenericModel B₀ F hF) :
      Edge V (val f) x y ↔ ordEdge V W (val f) x y := by
    constructor
    · rintro ⟨p,hp,he⟩
      exact (congrArg (fun z => V z (val f)) ((nativePair_iff_pair V W p x y).1 he)).mp hp
    · intro h
      exact ⟨pair V W x y,h,(nativePair_iff_pair V W _ x y).2 rfl⟩
  have hfFun : Functional V (val f) := by
    intro x y z hy hz
    have hy' := (cvt x y).1 hy
    have hz' := (cvt x z).1 hz
    obtain ⟨u,hu,hsingle⟩ := htotal x (hdom x y hy')
    exact (hsingle y hy').trans (hsingle z hz').symm
  have edge : Edge V (val f) (val (ck j)) (val (row s hs ξ)) :=
    (cvt _ _).2 ((congrArg (ordEdge V W (val f) (val (ck j))) ev).mp
      ((congrArg (fun x => ordEdge V W (val f) x v) ej).mp hv))
  have claim : realize V valueClaimAt (val ∘ ![f,ck j,row s hs ξ]) := by
    simp only [valueClaimAt,realize,realize_functional V,realize_edge V]
    exact ⟨hfFun,edge⟩
  obtain ⟨p,_,hp⟩ := (truth B₀ F hF valueClaimAt ![f,ck j,row s hs ξ]).2 claim
  obtain ⟨ζ,hζ,hNe,fresh⟩ := swap.rowFresh s hs p.val p.property ξ.val ξ.property
  let η : {x : A // R x s} := ⟨ζ,hζ⟩
  let g := literalSwap R M s zero ξ.val ζ zero
  obtain ⟨hg,hInc,hCol⟩ := hBound s hs hbS ξ.val ζ ξ.property hζ hNe
  obtain ⟨q,hq,hmPQ,img⟩ := swap.conditionImage s p.val ξ.val ζ hs p.property ξ.property hζ hNe
  let qq : P₀ := ⟨q,hq⟩
  obtain ⟨δ,hδ,fδ⟩ := swap.columnFresh s hs p.val p.property
  obtain ⟨r,hr,hrp,hrq,positive,negative⟩ := common_opposing_extension R M swap.fn swap.merge
    p.property hq img fresh fδ (swap.writes s ξ.val ζ δ hs ξ.property hζ hδ hNe)
  let rr : P₀ := ⟨r,hr⟩
  have hmF : Moves R M Q Act g zero f.val f.val := hSupp g hg hInc
  have hj := literalCheck_exact R M Q G I Inc Act top S.topCondition i₀ S.seedIn S.topFixed j
  have hmJ := check_moves R M hj S.topCondition (S.topFixed g hg) (z:=zero)
  have hmR := (S.rows s hs).moves g hg ξ
  change (S.rows s hs).column g hg ξ=η at hCol
  rw [hCol] at hmR
  have hR (u : {x : A // R x s}) :
      RowName R M Q s top s zero u.val one (row s hs u).val :=
    singleRow_exact R M Q D G I Inc Act top i₀ one S s hs u
  have hmX := rowName_move R M (hR ξ) (hR η) hmR S.topCondition (S.topFixed g hg) (z:=zero)
  have hQ := cov g hg p qq hmPQ f (ck j) (row s hs ξ) (row s hs η) hmF hmJ hmX hp
  have hPr : rr≤p := (code_below R nativeHSGuard Q (canonicalTags R M) ![G,I,Inc,Act,zero] rr p).2 hrp
  have hQr : rr≤qq := (code_below R nativeHSGuard Q (canonicalTags R M) ![G,I,Inc,Act,zero] rr qq).2 hrq
  apply force_valueClaim_conflict B₀ rr f (ck j) (row s hs ξ) (row s hs η)
    (force_mono B₀ valueClaimAt ![f,ck j,row s hs ξ] hPr hp)
    (force_mono B₀ valueClaimAt ![f,ck j,row s hs η] hQr hQ)
  intro q hq he
  exact opposing_bits_all_extensions R M (canonicalTags R M) S.topCondition S.topLargest swap.fn
    swap.bitDiff (hR ξ) (hR η) hδ positive negative q.val q.property
    ((code_below R nativeHSGuard Q (canonicalTags R M) ![G,I,Inc,Act,zero] q rr).1 hq)
    ((code_eq R M nativeHSGuard Q (canonicalTags R M) ![G,I,Inc,Act,zero] q (row s hs ξ) (row s hs η)).1 he)

#print axioms no_unbounded_padded_choice
end
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableCohen.Original31


