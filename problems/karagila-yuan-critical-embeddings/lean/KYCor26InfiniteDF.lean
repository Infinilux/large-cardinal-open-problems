import KYOriginal33FamilyReads
import KYOriginal33LocalDedekind
import KYOriginal33MinimumSurjection

/-! An actual infinite Dedekind-finite row set in the small source model.
The subtype of rows with a minimum maps onto the infinite stage ordinal. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableEaston.Original
open InternalLos InternalZF InternalOmega
open KYGroundModel ZFSyntax GroundDischarge GroundHS
open KYGroundModel.PortableMeasure (Graph)
open PortableCohen PortableCohen.Original31 PortableMove PortableCheck
open KYForcingNames.Atomic (GenericOver)
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 850000
set_option quotPrecheck false
universe u
noncomputable section
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)
local notation "z₀" => zero R M
local notation "z₁" => succ R M z₀

/-- A set with a subfamily surjecting onto an ordinal above all natural
numbers is not internally equipotent to any finite ordinal. -/
theorem infinite_of_partial_ordinal_surjection {B X a G : A}
    (subX : sub R X B) (inf : sub R (omega R M) a)
    (gr : Graph R M G X a) (onto : ∀ y, R y a → ∃ x, R x X ∧ ordEdge R M G x y) :
    ∀ n, R n (omega R M) → ¬ ∃ J, CodedBijection R M n B J := by
  intro n hn h
  obtain ⟨J,hJ⟩ := h
  let P (i y : A) := ∃ x, ordEdge R M J i x ∧ ordEdge R M G x y
  let ψ : Def R (fun w => ∃ i y, w=pair R M i y ∧ P i y) := by
    refine ⟨2,.ex (.ex ((pairAt 2 1 0).and
      (.ex ((pairMemAt 4 2 0).and (pairMemAt 5 0 1))))),![J,G],fun w => ?_⟩
    simp only [realize,realize_pairAt_any R M,realize_pairMemAt_any R M,P]
    rfl
  obtain ⟨T,hT,_⟩ := owned_graph_trace R M n a P ψ
  have hSingle (i y z : A) (hy : ordEdge R M T i y) (hz : ordEdge R M T i z) : y=z := by
    obtain ⟨_,_,x,hx,hxy⟩ := (hT _ _).1 hy
    obtain ⟨_,_,x',hx',hxz⟩ := (hT _ _).1 hz
    exact gr.single x y z hxy ((hJ.single i x x' hx hx').symm ▸ hxz)
  have hOnto (y : A) (hy : R y a) : ∃ i, R i n ∧ ordEdge R M T i y := by
    obtain ⟨x,hx,hxy⟩ := onto y hy
    obtain ⟨i,hi,hix⟩ := hJ.onto x (subX x hx)
    exact ⟨i,hi,(hT i y).2 ⟨hi,hy,x,hix,hxy⟩⟩
  have ordN := CodedOrdinal.member R M (NativeTarski.coded_omega R M) hn
  obtain ⟨V,hV⟩ := injection_of_partial_ordinal_cover R M ordN hSingle hOnto
  obtain ⟨I,hI⟩ := coded_inclusion R M inf
  exact no_owned_omega_into_internal_nat R M n hn (coded_compose R M hI hV)

variable {D Cuts : A} (Y : ExactSystem R M D Cuts)
local notation "d" => nativeValues R M Y.action.Q Y.action.G Y.I Y.Inc Y.action.Act
local notation "P" => Cond R nativeLanguage d
local notation "BP" => codeFrame R nativeLanguage d
  (native_code_laws R M Y.action.Q Y.action.G Y.I Y.Inc Y.action.Act)
local instance : Preorder P := codePreorder R nativeLanguage d
  (native_code_laws R M Y.action.Q Y.action.G Y.I Y.Inc Y.action.Act)
local notation "orb" => Y.orbit R M
local notation "rs" => Y.emptySupport R M
local notation "S₀" => Y.action.stageActions R M Y.keyRead Y.supportRead Y.incidenceRead orb
local notation "ck" => literalCheck R M Y.action.Q Y.action.G Y.I Y.Inc Y.action.Act z₀
  (Y.orbit R M).topCondition z₀ rs (Y.orbit R M).topFixed

theorem ExactSystem.actual_infinite_dedekind_finite_row {K a : A}
    (hK : CodedOrdinal R K) (hωK : R (omega R M) K) (below : sub R D K)
    (ha : R a D)
    (F : Set P) (f : GenericOver (obligations BP) F)
    (W : WModelOfZF (genericMem BP F f))
    (meet : ∀ E : A, (∀ p : P, ∃ q≤p, R q.val E) → ∃ q∈F, R q.val E) :
    let V := genericMem BP F f
    ∃ B X G, sub V X B ∧ Graph V W G X (classOf BP F f (ck a)) ∧
      (∀ y, V y (classOf BP F f (ck a)) → ∃ x, V x X ∧ ordEdge V W G x y) ∧
      (∀ n, V n (omega V W) → ¬ ∃ J, CodedBijection V W n B J) ∧
      ¬ ∃ J, CodedInjection V W (omega V W) B J := by
  let V := genericMem BP F f
  let val := classOf BP F f
  let E : EndExtension R V := literalCheck_endExtension R M Y.action.Q Y.action.G Y.I Y.Inc Y.action.Act z₀
    (Y.orbit R M).topCondition (Y.orbit R M).topLargest z₀ rs (Y.orbit R M).topFixed F f meet
  obtain ⟨C,_,_,hMin,read⟩ := Y.owned_family_with_minima_and_reads R M below F f W meet
  have aD : V (val (ck a)) (val (ck D)) := (E.mem_iff a D).2 ha
  have aOrd : CodedOrdinal V (val (ck a)) := E.codedOrdinal_map R V (Y.active a ha).2.1.1
  have hωa : V (omega V W) (val (ck a)) := (E.omega_map R V M W) ▸ (E.mem_iff _ _).2 (Y.active a ha).1
  obtain ⟨B,X,G,hB,hX,hG,hOnto⟩ :=
    PortableGroundUltrapower.owned_minimum_surjection V W (C:=C) (I:=val (ck D)) (a:=val (ck a)) aD aOrd hMin
  have fromRow (x : GenericModel BP F f) (hx : V x B) :
      ∃ ξ, x=val (singleRow R M Y.action.Q D Y.action.G Y.I Y.Inc Y.action.Act z₀ z₀ z₁ S₀ a ha ξ) := by
    have he := (rankGraph_edge_iff V W C (val (ck a)) x).2 ((hB x).1 hx)
    obtain ⟨s,hs,ξ,eq,ex⟩ := (read _ _).1 he
    have eq' : E.map a = E.map s := eq
    have r : a=s := E.map.injective eq'
    subst s
    exact ⟨ξ,ex⟩
  refine ⟨B,X,G,hX,hG,hOnto,?_,?_⟩
  · exact infinite_of_partial_ordinal_surjection V W hX (fun i hi => aOrd.1 _ _ hi hωa) hG hOnto
  · exact Y.original_row_no_omega R M hK ⟨omega R M,hωK⟩ below ha F f W meet B fromRow

#print axioms infinite_of_partial_ordinal_surjection
#print axioms ExactSystem.actual_infinite_dedekind_finite_row
end
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableEaston.Original
