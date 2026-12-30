import KYPortableCohenSwap

set_option Elab.async false
set_option maxHeartbeats 3400000

/-! Exact local no-choice in the actual arbitrary-model W. The final
contradiction uses only a fixed formula, literal sparse transposition,
real common extension, and forced equality of genuine check names.
The bridge records the precise forcing-pool laws still needed. -/

namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableCohen

open InternalLos InternalZF
open KYGroundModel ZFSyntax FiniteRowTransfer GroundHS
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

variable (S : FamilyActions R M Q C D top G I Inc Act one Ω i₀)
local notation "ck" => literalCheck R M Q G I Inc Act top S.topCondition i₀ S.seedIn S.topFixed
local notation "localFamily" => literalLocalFamily R M Q C D top G I Inc Act one Ω i₀ S
local notation "block" => blockAt R M Q C D top G I Inc Act one Ω i₀ S

/-- Literal support, condition growth and row-action witnesses; the
intersection/common-extension assertion is proved, not a field. -/
structure SwapPool (a L : A) (hL : Edge R C a L) where
  fn : ConditionsFunctional R M Q
  merge : CompatibleMerge R M Q
  bitDiff : one≠zero
  rowFresh : ∀ p, R p Q → ∀ n ξ, R n Ω → R ξ L →
    ∃ ζ, R ζ L ∧ ξ≠ζ ∧ FreshRow R M p a n ζ
  columnFresh : ∀ p, R p Q → ∃ δ, R δ L ∧ FreshColumn R M p a δ
  writes : ∀ n ξ ζ δ, R n Ω → R ξ L → R ζ L → R δ L → ξ≠ζ →
    R (writeOpposite R M a n ξ ζ δ one zero) Q
  supportStage : ∀ m, R m I → ∃ n, ∃ hn : R n Ω,
    ∀ ξ ζ (hξ : R ξ L) (hζ : R ζ L), ξ≠ζ →
      ∃ hg : R (literalSwap R M a n ξ ζ zero) G,
        R (pair R M m (literalSwap R M a n ξ ζ zero)) Inc ∧
        (S.rows a L hL n hn).2.column (literalSwap R M a n ξ ζ zero) hg ⟨ξ,hξ⟩=⟨ζ,hζ⟩
  conditionImage : ∀ p n ξ ζ, R p Q → R n Ω → R ξ L → R ζ L → ξ≠ζ →
    ∃ q, R q Q ∧ CondMove R M Act (literalSwap R M a n ξ ζ zero) p q ∧
      BitImage R M a n ξ ζ p q

/-- Finite claim transport, discharged by the actual syntax symmetry
theorem; no extension/model equivalence or new generic is required. -/
def ClaimCovariance : Prop :=
  ∀ g, R g G → ∀ p q : P₀, CondMove R M Act g p.val q.val →
    ∀ (f n x y : A₀), Moves R M Q Act g z₀ f.val f.val →
      Moves R M Q Act g z₀ n.val n.val → Moves R M Q Act g z₀ x.val y.val →
      Force B₀ valueClaimAt p ![f,n,x] → Force B₀ valueClaimAt q ![f,n,y]

theorem literalLocalFamily_noChoice_from_covariance (a L : A) (hL : Edge R C a L)
    (pool : SwapPool R M Q C D top G I Inc Act one zero Ω i₀ S a L hL)
    (cov : ClaimCovariance R M Q G I Inc Act)
    (F : Set P₀) (hF : GenericOver (obligations B₀) F)
    (meet : ∀ y : A, (∀ p : P₀, ∃ q≤p, R q.val y) → ∃ q∈F, R q.val y)
    (W : WModelOfZF (genericMem B₀ F hF)) :
    ¬ ∃ f, Choice (genericMem B₀ F hF) (classOf B₀ F hF (localFamily a L hL)) f := by
  let V := genericMem B₀ F hF
  let val := classOf B₀ F hF
  rintro ⟨f,hf⟩
  revert hf
  refine Quotient.inductionOn f (fun f hf => ?_)
  change Choice V (val (localFamily a L hL)) (val f) at hf
  have hfHS := (realize_admittedHSAt_any R M 0 1 5 6 7 8 9 (extend f.val d)).mp f.property
  have hLocal := (closedHS_iff_every_internal_descendant R M f.val Q G I Inc Act z₀).mp hfHS
    f.val (fun _ h _ => h)
  obtain ⟨m,hm,hSupp⟩ := (uniformSym_exact R M f.val Q G I Inc Act z₀).mp hLocal.2
  obtain ⟨n,hn,hN⟩ := pool.supportStage m hm
  let st := S.rows a L hL n hn
  let row := literalRow R M Q L top G I Inc Act a n one st.1 st.2
  have e := (literalLocalFamily_eval_edge R M Q C D top G I Inc Act one Ω i₀ S a L hL
    F hF meet W (val (ck n)) (val (block a L hL ⟨n,hn⟩))).mpr ⟨⟨n,hn⟩,rfl,rfl⟩
  obtain ⟨u,hU,eU⟩ := hf.2.1 (val (ck n)) (val (block a L hL ⟨n,hn⟩)) e
  obtain ⟨ξ,eu⟩ := (literalBlock_eval_members R M Q L top G I Inc Act a n one st.1 st.2
    F hF meet u).mp hU
  have eRow : Edge V (val f) (val (ck n)) (val (row ξ)) := by
    change u=val (row ξ) at eu
    rw [←eu]
    exact eU
  have hClaim : realize V valueClaimAt (val ∘ ![f,ck n,row ξ]) := by
    simp only [valueClaimAt,realize,realize_functional V,realize_edge V]
    exact ⟨hf.2.2,eRow⟩
  obtain ⟨p,_,hp⟩ := (truth B₀ F hF valueClaimAt ![f,ck n,row ξ]).mpr hClaim
  obtain ⟨ζ,hζ,hNe,fresh⟩ := pool.rowFresh p.val p.property n ξ.val hn ξ.property
  let η : {x : A // R x L} := ⟨ζ,hζ⟩
  let g := literalSwap R M a n ξ.val ζ zero
  obtain ⟨hg,hInc,hCol⟩ := hN ξ.val ζ ξ.property hζ hNe
  obtain ⟨q,hq,hmPQ,img⟩ := pool.conditionImage p.val n ξ.val ζ p.property hn ξ.property hζ hNe
  let qq : P₀ := ⟨q,hq⟩
  obtain ⟨δ,hδ,fδ⟩ := pool.columnFresh p.val p.property
  obtain ⟨r,hr,hrp,hrq,positive,negative⟩ := common_opposing_extension R M pool.fn pool.merge
    p.property hq img fresh fδ (pool.writes n ξ.val ζ δ hn ξ.property hζ hδ hNe)
  let rr : P₀ := ⟨r,hr⟩
  have hmF : Moves R M Q Act g z₀ f.val f.val := hSupp g hg hInc
  have hc := literalCheck_exact R M Q G I Inc Act top S.topCondition i₀ S.seedIn S.topFixed n
  have hmN := check_moves R M hc S.topCondition (S.topFixed g hg) (z:=z₀)
  have hmR := st.2.moves g hg ξ
  change st.2.column g hg ξ=η at hCol
  rw [hCol] at hmR
  have hR (j : {x : A // R x L}) : RowName R M Q L top a n j.val one (row j).val :=
    literalRow_exact R M Q L top G I Inc Act a n one st.1 st.2 j
  have hmX := rowName_move R M (hR ξ) (hR η) hmR S.topCondition (S.topFixed g hg) (z:=z₀)
  have hQ := cov g hg p qq hmPQ f (ck n) (row ξ) (row η) hmF hmN hmX hp
  have hPr : rr≤p := (code_below R nativeHSGuard Q (canonicalTags R M) ![G,I,Inc,Act,z₀] rr p).mpr hrp
  have hQr : rr≤qq := (code_below R nativeHSGuard Q (canonicalTags R M) ![G,I,Inc,Act,z₀] rr qq).mpr hrq
  apply force_valueClaim_conflict B₀ rr f (ck n) (row ξ) (row η)
    (force_mono B₀ valueClaimAt ![f,ck n,row ξ] hPr hp)
    (force_mono B₀ valueClaimAt ![f,ck n,row η] hQr hQ)
  intro s hs he
  exact opposing_bits_all_extensions R M (canonicalTags R M) S.topCondition S.topLargest pool.fn
    pool.bitDiff (hR ξ) (hR η) hδ positive negative s.val s.property
    ((code_below R nativeHSGuard Q (canonicalTags R M) ![G,I,Inc,Act,z₀] s rr).mp hs)
    ((code_eq R M nativeHSGuard Q (canonicalTags R M) ![G,I,Inc,Act,z₀] s (row ξ) (row η)).mp he)

#print axioms literalLocalFamily_noChoice_from_covariance
end
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableCohen
