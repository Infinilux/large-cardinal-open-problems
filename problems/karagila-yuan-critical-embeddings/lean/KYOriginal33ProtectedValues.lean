import KYOriginal33ProtectSupport
import KYOriginal33MinimumGenericRead
import KYOriginal31Negative

/-! In the original finite-support model a function on checked indices
cannot select an unprotected row at a fixed active stage. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableEaston.Original
open InternalLos InternalZF InternalOmega InternalFoundation
open KYGroundModel ZFSyntax FiniteRowTransfer
open PortableCohen PortableCohen.Original31 PortableMove PortableCheck
open KYForcingNames.Atomic (GenericOver)
open scoped Classical
set_option Elab.async false
set_option quotPrecheck false
set_option maxHeartbeats 1600000
universe u
noncomputable section
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)
variable {D Cuts : A} (Y : ExactSystem R M D Cuts)
local notation "z₀" => zero R M
local notation "z₁" => succ R M z₀
local notation "z₂" => succ R M z₁
local notation "X" => Y.action
local notation "d" => nativeValues R M Y.action.Q Y.action.G Y.I Y.Inc Y.action.Act
local notation "L" => nativeLanguage
local notation "P" => Cond R L d
local notation "Af" => HSCode R L d
local notation "BP" => codeFrame R L d (native_code_laws R M Y.action.Q Y.action.G Y.I Y.Inc Y.action.Act)
local instance : Preorder P := codePreorder R L d (native_code_laws R M Y.action.Q Y.action.G Y.I Y.Inc Y.action.Act)
local instance : Fact (CodeLaws R (codeLanguage nativeHSGuard)
    (codeValues Y.action.Q (canonicalTags R M) ![Y.action.G,Y.I,Y.Inc,Y.action.Act,z₀])) :=
  ⟨native_code_laws R M Y.action.Q Y.action.G Y.I Y.Inc Y.action.Act⟩
local notation "orb" => Y.orbit R M
local notation "rs" => Y.emptySupport R M
local notation "S₀" => Y.action.stageActions R M Y.keyRead Y.supportRead Y.incidenceRead orb
local notation "ck" => literalCheck R M Y.action.Q Y.action.G Y.I Y.Inc Y.action.Act z₀
  (Y.orbit R M).topCondition z₀ rs (Y.orbit R M).topFixed
local notation "row" => singleRow R M Y.action.Q D Y.action.G Y.I Y.Inc Y.action.Act z₀ z₀ z₁ S₀

theorem ExactSystem.protected_native_values {κ : A}
    (hκ : CodedOrdinal R κ) (κne : ∃ w, R w κ) (below : sub R D κ)
    (F : Set P) (hF : GenericOver (obligations BP) F)
    (a : A) (ha : R a D) (f : Af) {m : A} (hm : R m Y.I)
    (hSupp : ∀ g, R g Y.action.G → R (pair R M m g) Y.Inc →
      Moves R M Y.action.Q Y.action.Act g z₀ f.val f.val)
    (hFn : Functional (genericMem BP F hF) (classOf BP F hF f))
    (n : A) (ξ : {i : A // R i a})
    (hV : Edge (genericMem BP F hF) (classOf BP F hF f)
      (classOf BP F hF (ck n)) (classOf BP F hF (row a ha ξ))) :
    R (pair R M a ξ.val) m := by
  classical
  by_contra none
  let Ss := S₀
  let SS := Y.action.canonical_swap_laws R M Y.keyRead Y.supportRead Y.incidenceRead orb
    Y.active Y.cut Y.cutPos hκ κne below
  let Γ := Y.action.literalLaws R M Y.I Y.Inc (Y.orbit R M).conjugate
  have cov := native_claim_covariance R M Y.action.Q Y.action.G Y.I Y.Inc Y.action.Act Γ
  have φ : realize (genericMem BP F hF) valueClaimAt
      (classOf BP F hF ∘ ![f,ck n,row a ha ξ]) := by
    simp only [valueClaimAt,realize,realize_functional,realize_edge]
    exact ⟨hFn,hV⟩
  obtain ⟨p,_,hp⟩ := (truth BP F hF valueClaimAt ![f,ck n,row a ha ξ]).2 φ
  obtain ⟨ζ,hζ,hne,fr,notζ⟩ :=
    Y.action.fresh_row_outside_support R M Y.keyRead ((Y.supportRead m).1 hm)
      p.property ha Y.active Y.cut Y.cutPos ξ.val
  let ζ' : {i : A // R i a} := ⟨ζ,hζ⟩
  let g := literalSwap R M a z₀ ξ.val ζ z₀
  have hTwo (s : A) (hs : R s D) : ∃ b, Edge R Y.action.L s b ∧ R z₂ b := by
    have h := Y.active s hs
    have nat := omega_inductive R M
    exact ⟨s,(Y.action.width s s).2 ⟨hs,rfl⟩,
      h.2.1.1.1 z₂ _ (nat.2 z₁ (nat.2 z₀ nat.1)) h.1⟩
  have hg : R g Y.action.G :=
    literalSwap_in_pool R M (Y.action.pool R M) Y.action.groups Y.cutPos hTwo Y.action.widths
      ((Y.action.width a a).2 ⟨ha,rfl⟩) ξ.property hζ
      ((mem_single R M _ _).2 rfl) ((mem_upair R M _ _ _).2 (.inl rfl)) hne
  have hInc : R (pair R M m g) Y.Inc := by
    apply (Y.incidenceRead m g).2
    refine ⟨hm,hg,?_⟩
    intro s i j hs hGr
    obtain ⟨e,_,_,⟨h,_⟩|⟨h,_⟩⟩ := (literalSwap_iff R M a z₀ ξ.val ζ z₀ s z₀ i j z₀).1 hGr
    · exact none (h ▸ e ▸ hs)
    · exact notζ (h ▸ e ▸ hs)
  have hCol : (Ss.rows a ha).column g hg ξ=ζ' := by
    apply (decodeColumn_spec R M (Y.action.rowPerm R M ha hg) ξ ζ').2
    exact (rowValue_literalSwap R M hne a z₀ ξ.val ζ).2 (by simp [swappedRow])
  obtain ⟨q,hq,hAct,img⟩ :=
    SS.conditionImage a p.val ξ.val ζ ha p.property ξ.property hζ hne
  let qq : P := ⟨q,hq⟩
  obtain ⟨δ,hδ,fδ⟩ := SS.columnFresh a ha p.val p.property
  obtain ⟨r,hr,hrp,hrq,pos,neg⟩ := common_opposing_extension R M SS.fn SS.merge
    p.property hq img fr fδ (SS.writes a ξ.val ζ δ ha ξ.property hζ hδ hne)
  let rr : P := ⟨r,hr⟩
  have hR (u : {x : A // R x a}) : RowName R M Y.action.Q a z₀ a z₀ u.val z₁ (row a ha u).val :=
    singleRow_exact R M Y.action.Q D Y.action.G Y.I Y.Inc Y.action.Act z₀ z₀ z₁ S₀ a ha u
  have hCK := literalCheck_exact R M Y.action.Q Y.action.G Y.I Y.Inc Y.action.Act z₀
    (Y.orbit R M).topCondition z₀ rs (Y.orbit R M).topFixed n
  have hmN := check_moves R M hCK (Y.orbit R M).topCondition ((Y.orbit R M).topFixed g hg) (z:=z₀)
  have hmR := (Ss.rows a ha).moves g hg ξ
  rw [hCol] at hmR
  have move := rowName_move R M (hR ξ) (hR ζ') hmR
    (Y.orbit R M).topCondition ((Y.orbit R M).topFixed g hg) (z:=z₀)
  have hQ := cov g hg p qq hAct f (ck n) (row a ha ξ) (row a ha ζ')
    (hSupp g hg hInc) hmN move hp
  have hPr : rr≤p := (code_below R nativeHSGuard Y.action.Q (canonicalTags R M)
    ![Y.action.G,Y.I,Y.Inc,Y.action.Act,z₀] rr p).2 hrp
  have hQr : rr≤qq := (code_below R nativeHSGuard Y.action.Q (canonicalTags R M)
    ![Y.action.G,Y.I,Y.Inc,Y.action.Act,z₀] rr qq).2 hrq
  apply force_valueClaim_conflict BP rr f (ck n) (row a ha ξ) (row a ha ζ')
    (force_mono BP valueClaimAt ![f,ck n,row a ha ξ] hPr hp)
    (force_mono BP valueClaimAt ![f,ck n,row a ha ζ'] hQr hQ)
  intro u hu eq
  exact opposing_bits_all_extensions R M (canonicalTags R M) (Y.orbit R M).topCondition
    (Y.orbit R M).topLargest SS.fn SS.bitDiff (hR ξ) (hR ζ') hδ pos neg u.val u.property
    ((code_below R nativeHSGuard Y.action.Q (canonicalTags R M) ![Y.action.G,Y.I,Y.Inc,Y.action.Act,z₀] u rr).1 hu)
    ((code_eq R M nativeHSGuard Y.action.Q (canonicalTags R M) ![Y.action.G,Y.I,Y.Inc,Y.action.Act,z₀] u
      (row a ha ξ) (row a ha ζ')).1 eq)

#print axioms ExactSystem.protected_native_values
end
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableEaston.Original
