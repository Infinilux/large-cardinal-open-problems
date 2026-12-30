import IndependentNaturalFamily
import Mathlib.Topology.Compactification.StoneCech

/-!
# Chiozini--Csernák--Soukup Problem 7.2 (arXiv:2510.05754v3, PDF)
The point separation and set membership numbers of the actual
Stone--Čech remainder of the discrete natural numbers both equal the
initial ordinal of continuum cardinality.
-/
namespace CubeGames
open Set Function Filter
open scoped Topology Cardinal
noncomputable section
attribute [local instance] Classical.decEq Classical.propDecidable

def betaToUF : StoneCech ℕ → Ultrafilter ℕ :=
  stoneCechExtend (g:=pure) continuous_of_discreteTopology

def ufToBeta : Ultrafilter ℕ → StoneCech ℕ :=
  Ultrafilter.extend stoneCechUnit

def betaUFEq : StoneCech ℕ ≃ₜ Ultrafilter ℕ where
  toFun := betaToUF
  invFun := ufToBeta
  left_inv := by
    have h : (ufToBeta ∘ betaToUF : StoneCech ℕ→StoneCech ℕ)=id := by
      apply stoneCech_hom_ext ((continuous_ultrafilter_extend _).comp
        (continuous_stoneCechExtend _)) continuous_id
      funext a
      simp [Function.comp_apply]
    intro x
    exact congrFun h x
  right_inv := by
    have h : (betaToUF ∘ ufToBeta : Ultrafilter ℕ→Ultrafilter ℕ)=id := by
      apply ((continuous_stoneCechExtend _).comp (continuous_ultrafilter_extend _)).ext_on
        denseRange_pure continuous_id
      rintro _ ⟨a,rfl⟩
      simp [Function.comp_apply]
    intro x
    exact congrFun h x
  continuous_toFun := continuous_stoneCechExtend _
  continuous_invFun := continuous_ultrafilter_extend _

lemma betaToUF_unit (n : ℕ) : betaToUF (stoneCechUnit n)=pure n := by
  simp [betaToUF]

lemma pure_isOpen (n : ℕ) : IsOpen ({pure n} : Set (Ultrafilter ℕ)) := by
  convert ultrafilter_isOpen_basic ({n} : Set ℕ) using 1
  ext p
  change p=pure n ↔ ({n}:Set ℕ)∈p
  constructor
  · rintro rfl
    simp
  · intro h
    exact Ultrafilter.eq_of_le (Filter.le_pure_iff.2 h)

lemma principal_open : IsOpen (range (pure : ℕ→Ultrafilter ℕ)) := by
  convert isOpen_iUnion pure_isOpen using 1
  ext p
  simp only [mem_range,mem_iUnion,mem_singleton_iff]
  exact exists_congr fun _ => eq_comm

lemma principal_beta_iff (z : StoneCech ℕ) :
    betaToUF z ∈ range (pure : ℕ→Ultrafilter ℕ) ↔
      z∈range (stoneCechUnit : ℕ→StoneCech ℕ) := by
  constructor
  · rintro ⟨n,hn⟩
    refine ⟨n,betaUFEq.injective ?_⟩
    change betaToUF (stoneCechUnit n)=betaToUF z
    rwa [betaToUF_unit]
  · rintro ⟨n,rfl⟩
    exact ⟨n,(betaToUF_unit n).symm⟩

/-- The actual remainder βℕ minus the embedded copy of ℕ, with the
subspace topology inherited from Mathlib's StoneCech. -/
abbrev OmegaStar := {z : StoneCech ℕ // z∉range (stoneCechUnit : ℕ→StoneCech ℕ)}

lemma omegaStar_closed :
    IsClosed ({z : StoneCech ℕ | z∉range (stoneCechUnit : ℕ→StoneCech ℕ)}) := by
  convert (principal_open.preimage betaUFEq.continuous_toFun).isClosed_compl using 1
  ext z
  exact not_congr (principal_beta_iff z).symm

instance : CompactSpace OmegaStar := isCompact_iff_compactSpace.1 omegaStar_closed.isCompact

def omegaUF (z : OmegaStar) : Ultrafilter ℕ := betaToUF z.1

lemma omegaUF_continuous : Continuous omegaUF :=
  betaUFEq.continuous_toFun.comp continuous_subtype_val

lemma omegaUF_injective : Injective omegaUF :=
  fun _ _ h => Subtype.ext (betaUFEq.injective h)

def cubeMap (z : OmegaStar) (r : ℕ→Bool) : Bool :=
  decide ({n | label n r=true}∈omegaUF z)

lemma cubeMap_continuous : Continuous cubeMap := by
  apply continuous_pi
  intro r
  apply (continuous_bool_rng true).2
  have he : (fun z : OmegaStar => cubeMap z r) ⁻¹' {true} =
      omegaUF ⁻¹' {p : Ultrafilter ℕ | {n | label n r=true}∈p} := by
    ext z
    simp [cubeMap]
  rw [he]
  exact ⟨(ultrafilter_isClosed_basic _).preimage omegaUF_continuous,
    (ultrafilter_isOpen_basic _).preimage omegaUF_continuous⟩

lemma cubeMap_surjective : Surjective cubeMap := by
  intro y
  obtain ⟨p,hp,hpattern⟩ := ultrafilter_pattern y
  have h : betaToUF (betaUFEq.symm p)=p := betaUFEq.apply_symm_apply p
  let z : OmegaStar := ⟨betaUFEq.symm p,by
    intro hz
    obtain ⟨n,hn⟩ := (principal_beta_iff _).2 hz
    exact hp n (h.symm.trans hn.symm)⟩
  refine ⟨z,?_⟩
  funext r
  change decide ({n | label n r=true}∈betaToUF (betaUFEq.symm p))=y r
  rw [h]
  cases he : y r <;> simp [hpattern r,he]

lemma mk_binary : #(ℕ→Bool)=𝔠 := by
  rw [Cardinal.mk_arrow,Cardinal.lift_id,Cardinal.lift_id,Cardinal.mk_bool,Cardinal.mk_nat,
    Cardinal.continuum]

def fixedTarget : Set OmegaStar := cubeMap ⁻¹' parityTarget (ℕ→Bool)

theorem below_continuum_no_membership (α : Ordinal.{0}) (hα : α < (𝔠 : Cardinal.{0}).ord)
    (σ : Strategy OmegaStar α.ToType) : ¬ WinsMembership σ fixedTarget := by
  apply cube_lower cubeMap_continuous cubeMap_surjective mk_binary _ σ
  rw [Cardinal.mk_toType]
  exact Cardinal.lt_ord.1 hα

theorem below_continuum_no_separation (α : Ordinal.{0}) (hα : α < (𝔠 : Cardinal.{0}).ord)
    (σ : Strategy OmegaStar α.ToType) : ¬ WinsSeparation σ := by
  apply cube_lower_separation cubeMap_continuous cubeMap_surjective mk_binary _ σ
  rw [Cardinal.mk_toType]
  exact Cardinal.lt_ord.1 hα

abbrev ContinuumMoves := (𝔠 : Cardinal.{0}).ord.ToType

def moveIndex : ContinuumMoves ≃ Set ℕ :=
  Classical.choice (Cardinal.eq.mp (by
    rw [Cardinal.mk_toType,Cardinal.card_ord,Cardinal.mk_set_nat]))

/-- Ask each clopen corresponding to a subset of the discrete naturals.
This is an actual open-query strategy of length the continuum. -/
def upperStrategy : Strategy OmegaStar ContinuumMoves :=
  fun j _ => ⟨{z | moveIndex j∈omegaUF z},
    (ultrafilter_isOpen_basic (moveIndex j)).preimage omegaUF_continuous⟩

lemma upperStrategy_test (h : ContinuumMoves→Bool) {x : OmegaStar}
    (hx : x∈outcome upperStrategy h) (j : ContinuumMoves) :
    (moveIndex j∈omegaUF x) ↔ h j=true := by
  have ha := hx j
  change x∈(if h j then {z : OmegaStar | moveIndex j∈omegaUF z}
                  else {z : OmegaStar | moveIndex j∈omegaUF z}ᶜ) at ha
  cases he : h j with
  | false =>
    simp [he] at ha ⊢
    exact ha
  | true =>
    simpa [he] using ha

lemma upperStrategy_wins : WinsSeparation upperStrategy := by
  intro h x hx y hy
  apply omegaUF_injective
  apply Ultrafilter.ext
  intro s
  obtain ⟨j,rfl⟩ := moveIndex.surjective s
  exact (upperStrategy_test h hx j).trans (upperStrategy_test h hy j).symm

/-- Source Definition 1.1's ordinal-valued point-separating number. -/
def ps (X : Type) [TopologicalSpace X] : Ordinal.{0} :=
  sInf {α | ∃ σ : Strategy X α.ToType,WinsSeparation σ}

/-- Source Definition 1.1's set-membership number for one target. -/
def smTarget (X : Type) [TopologicalSpace X] (Y : Set X) : Ordinal.{0} :=
  sInf {α | ∃ σ : Strategy X α.ToType,WinsMembership σ Y}

/-- The supremum over all targets, as in the source. -/
def sm (X : Type) [TopologicalSpace X] : Ordinal.{0} :=
  sSup (range (smTarget X))

lemma ps_eq_continuum : ps OmegaStar=(𝔠 : Cardinal.{0}).ord := by
  unfold ps
  have hu : (𝔠 : Cardinal.{0}).ord∈{α | ∃ σ : Strategy OmegaStar α.ToType,
      WinsSeparation σ} := ⟨upperStrategy,upperStrategy_wins⟩
  apply le_antisymm (csInf_le (OrderBot.bddBelow _) hu)
  apply le_of_not_gt
  intro h
  obtain ⟨σ,hσ⟩ := csInf_mem ⟨_,hu⟩
  exact below_continuum_no_separation _ h σ hσ

lemma sm_upper (Y : Set OmegaStar) : smTarget OmegaStar Y≤(𝔠 : Cardinal.{0}).ord :=
  csInf_le (OrderBot.bddBelow _)
    ⟨upperStrategy,separation_wins_membership upperStrategy upperStrategy_wins Y⟩

lemma smTarget_eq_continuum : smTarget OmegaStar fixedTarget=(𝔠 : Cardinal.{0}).ord := by
  apply le_antisymm (sm_upper _)
  apply le_of_not_gt
  intro h
  have hu : (𝔠 : Cardinal.{0}).ord∈{α | ∃ σ : Strategy OmegaStar α.ToType,
      WinsMembership σ fixedTarget} :=
    ⟨upperStrategy,separation_wins_membership upperStrategy upperStrategy_wins _⟩
  obtain ⟨σ,hσ⟩ := csInf_mem ⟨_,hu⟩
  exact below_continuum_no_membership _ h σ hσ

lemma sm_eq_continuum : sm OmegaStar=(𝔠 : Cardinal.{0}).ord := by
  unfold sm
  have hb : BddAbove (range (smTarget OmegaStar)) :=
    ⟨_,by rintro a ⟨Y,rfl⟩; exact sm_upper Y⟩
  apply le_antisymm
  · apply csSup_le (range_nonempty _)
    rintro a ⟨Y,rfl⟩
    exact sm_upper Y
  · rw [← smTarget_eq_continuum]
    exact le_csSup hb (mem_range_self fixedTarget)

/-- Full original Problem 7.2. Both ordinal-valued numbers are precisely
the continuum initial ordinal, with no cardinal-arithmetic hypotheses. -/
theorem problem72 :
    ps OmegaStar = (𝔠 : Cardinal.{0}).ord ∧
      sm OmegaStar = (𝔠 : Cardinal.{0}).ord :=
  ⟨ps_eq_continuum,sm_eq_continuum⟩

#print axioms problem72
#print axioms smTarget_eq_continuum
#print axioms below_continuum_no_membership

end
end CubeGames
