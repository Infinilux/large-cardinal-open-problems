import KYPriorSeedGraphRead
import KYPriorRepresentativeFamily

/-! Actual closure under bounded sequences whose literal graph is
owned by the prior ground and whose index set is a subset of the
literal measured ordinal. No external completeness or ambient
collection of representatives is used. -/
namespace KYGroundModel.ActualPriorGroundCollapse

open Set
open GroundDischarge GroundHS GroundOrbit
open KaragilaYuan.InternalLos
open PriorGroundUltrapower PriorEastonTransport
open UltrapowerSentence (NormalOn)
open CriticalSentenceParts (GraphFunction arrowAt realize_arrowAt)
open WBaseClosure (modelSep)
open scoped Classical

universe u
variable {P : Type u} {C : CodedGround P} {M : GroundModelZF C}
variable {K Ω U : GroundType C}
variable (AC : GroundWellOrdering C) (hΩ : Ω.val = KYFinalRank.ωSet)
    (hΩK : Ω.val ∈ K.val) (hU : NormalOn C K U)

local notation "V₁" => liftedGround M AC hΩ hΩK hU
local notation "Z₁" => liftedZF M AC hΩ hΩK hU
local notation "J" => j M AC hΩ hΩK hU

/-- A prior-owned subset of the literal seed ordinal is owned by the
lifted model: its literal value is j(I) intersected with κ. -/
theorem prior_subset_index_in_target (hK : K.val.IsOrdinal)
    (I : GroundType C) (hI : I.val ⊆ K.val) : I.val ∈ (V₁).ground := by
  let k : GroundType V₁ := ⟨K.val,literal_index_in_target (M:=M) AC hΩ hΩK hU hK⟩
  obtain ⟨I',hI'⟩ := modelSep (n:=1) V₁ Z₁ (.mem 0 1) (fun _ => (J) I) k
  have eq : I'.val = I.val := by
    ext z
    constructor
    · intro hz
      let a : GroundType V₁ := ⟨z,(V₁).transitive hz I'.property⟩
      have h := (hI' a).mp hz
      let i : Index C K := ⟨z,h.1⟩
      have hi : ((J) (idx C K i)).val = z :=
        relativeJ_fixes_below (M:=M) AC hΩ hΩK hU hK (idx C K i) i.property
      exact (j_mem_j M AC hΩ hΩK hU (idx C K i) I).mp (hi.symm ▸ h.2)
    · intro hz
      have hzK := hI hz
      let i : Index C K := ⟨z,hzK⟩
      have hi : ((J) (idx C K i)).val = z :=
        relativeJ_fixes_below (M:=M) AC hΩ hΩK hU hK (idx C K i) i.property
      let a : GroundType V₁ := ⟨z,(V₁).transitive hzK k.property⟩
      have hl : z ∈ ((J) I).val := by
        rw [← hi]
        exact (j_mem_j M AC hΩ hΩK hU (idx C K i) I).mpr hz
      exact (hI' a).mpr ⟨hzK,hl⟩
  exact eq ▸ I'.property

/-- Graph-function transport for the genuine prior lift, with both
domain and codomain the exact literal image objects. -/
theorem j_graph_function (F A B : GroundType C) (h : GraphFunction F.val A.val B.val) :
    GraphFunction ((J) F).val ((J) A).val ((J) B).val :=
  (realize_arrowAt V₁ Z₁ (0 : Fin 3) 1 2 (fun i => (J) (vec3 F A B i))).mp
    ((j_elementary M AC hΩ hΩK hU (arrowAt 0 1 2) (vec3 F A B)).mpr
      ((realize_arrowAt C M 0 1 2 (vec3 F A B)).mpr h))

/-- The two graph applications: first choose the native representative
graph for a source row, then read that graph at the literal κ. -/
def selectedSeedPairF : Formula 3 :=
  .ex <| .ex <| .ex <|
    (pairAt 3 2 0).and ((pairMemAt 4 2 1).and (pairMemAt 1 5 0))

theorem realize_selectedSeedPairF (A : CodedGround P) (Z : GroundModelZF A)
    (p F k i y : GroundType A) (hp : p.val = ZFSet.pair i.val y.val) :
    realize GroundMem selectedSeedPairF (vec3 p F k) ↔
      ∃ f : GroundType A, ZFSet.pair i.val f.val ∈ F.val ∧ ZFSet.pair k.val y.val ∈ f.val := by
  simp only [selectedSeedPairF,realize,ground_realize_pairAt A Z,realize_pairMemAt A Z]
  change (∃ a f b : GroundType A, p.val = ZFSet.pair a.val b.val ∧
    ZFSet.pair a.val f.val ∈ F.val ∧ ZFSet.pair k.val b.val ∈ f.val) ↔ _
  constructor
  · rintro ⟨a,f,b,he,ha,hb⟩
    obtain ⟨ha',hb'⟩ := ZFSet.pair_inj.1 (hp.symm.trans he)
    exact ⟨f,ha'.symm ▸ ha,hb'.symm ▸ hb⟩
  · rintro ⟨f,ha,hb⟩
    exact ⟨i,f,y,hp,ha,hb⟩

set_option maxHeartbeats 1100000 in
/-- Exact κ-index closure for prior-coded sequences bounded by a
single lifted target set (in particular a sequence of tail conditions).
The output is the literal original graph, not a new graph with an
ambient label encoding. -/
theorem prior_coded_bounded_sequence_in_target (hK : K.val.IsOrdinal)
    (b : GroundType V₁) (I S : GroundType C) (hI : I.val ⊆ K.val)
    (hS : GraphFunction S.val I.val b.val) : S.val ∈ (V₁).ground := by
  obtain ⟨B,E,F,hF,rep⟩ := prior_representative_family (M:=M) AC hΩ hΩK hU b I S hS
  let I' : GroundType V₁ := ⟨I.val,prior_subset_index_in_target (M:=M) AC hΩ hΩK hU hK I hI⟩
  let k : GroundType V₁ := ⟨K.val,literal_index_in_target (M:=M) AC hΩ hΩK hU hK⟩
  let F' := (J) F
  have hF' : GraphFunction F'.val ((J) I).val ((J) E).val :=
    j_graph_function (M:=M) AC hΩ hΩK hU F I E hF
  have point (i y : GroundType V₁) (hi : i.val ∈ I.val) :
      (∃ f : GroundType V₁, ZFSet.pair i.val f.val ∈ F'.val ∧
        ZFSet.pair k.val y.val ∈ f.val) ↔ ZFSet.pair i.val y.val ∈ S.val := by
    let a : GroundType C := ⟨i.val,C.transitive hi I.property⟩
    obtain ⟨v,hv,hiv⟩ := hF.total i.val hi
    let v' : GroundType C := ⟨v,C.transitive hv E.property⟩
    obtain ⟨y₀,_,hiy₀⟩ := hS.total i.val hi
    let y₀' : GroundType C := ⟨y₀,(pair_components_ground C S.property hiy₀).2⟩
    obtain ⟨read,he⟩ := rep a v' y₀' hi hiv hiy₀
    have ha : ((J) a).val = i.val := relativeJ_fixes_below (M:=M) AC hΩ hΩK hU hK a (hI hi)
    have edge₁ : ZFSet.pair i.val ((J) v').val ∈ F'.val :=
      ha ▸ (j_pair_mem_j M AC hΩ hΩK hU F a v').mpr hiv
    let f : FunCode K M := decodeGraph read
    have edge₂ : ZFSet.pair k.val y₀ ∈ ((J) v').val := by
      have seedRead := prior_seed_reads_function_graph (M:=M) AC hΩ hΩK hU hK v' f
        (fun u => (decodeGraph_read (M:=M) read u (f.val u)).mpr rfl)
      have eq : collapse (M:=M) AC hΩ hΩK hU (cls hU f) = y₀ := he
      rw [eq] at seedRead
      exact seedRead
    have hf : GraphFunction ((J) v').val ((J) K).val ((J) B).val :=
      j_graph_function (M:=M) AC hΩ hΩK hU v' K B read
    constructor
    · rintro ⟨g,hg,hy⟩
      have eg := hF'.single i.val g.val ((J) v').val hg edge₁
      have ey := hf.single k.val y.val y₀ (eg ▸ hy) edge₂
      exact ey.symm ▸ hiy₀
    · intro hy
      have ey := hS.single i.val y.val y₀ hy hiy₀
      exact ⟨(J) v',edge₁,ey.symm ▸ edge₂⟩
  let bound : GroundType V₁ := ⟨ZFSet.prod I.val b.val,prod_ground V₁ Z₁ I'.property b.property⟩
  obtain ⟨T,hT⟩ := modelSep (n:=2) V₁ Z₁ selectedSeedPairF (vec2 F' k) bound
  have equal : T.val = S.val := by
    ext z
    constructor
    · intro hz
      let z' : GroundType V₁ := ⟨z,(V₁).transitive hz T.property⟩
      obtain ⟨i,hi,y,hy,he⟩ : ∃ i ∈ I.val, ∃ y ∈ b.val, z = ZFSet.pair i y :=
        ZFSet.mem_prod.mp ((hT z').mp hz).1
      let i' : GroundType V₁ := ⟨i,(V₁).transitive hi I'.property⟩
      let y' : GroundType V₁ := ⟨y,(V₁).transitive hy b.property⟩
      have hr := (realize_selectedSeedPairF V₁ Z₁ z' F' k i' y' he).mp ((hT z').mp hz).2
      exact he.symm ▸ (point i' y' hi).mp hr
    · intro hz
      obtain ⟨i,hi,y,hy,he⟩ := hS.entries z hz
      let i' : GroundType V₁ := ⟨i,(V₁).transitive hi I'.property⟩
      let y' : GroundType V₁ := ⟨y,(V₁).transitive hy b.property⟩
      have hzP : z ∈ bound.val := he.symm ▸ ZFSet.pair_mem_prod.mpr ⟨hi,hy⟩
      let z' : GroundType V₁ := ⟨z,(V₁).transitive hzP bound.property⟩
      exact (hT z').mpr ⟨hzP,(realize_selectedSeedPairF V₁ Z₁ z' F' k i' y' he).mpr
        ((point i' y' hi).mpr (he ▸ hz))⟩
  exact equal ▸ T.property

#print axioms prior_subset_index_in_target
#print axioms j_graph_function
#print axioms prior_coded_bounded_sequence_in_target
end KYGroundModel.ActualPriorGroundCollapse
