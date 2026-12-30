import UltraexactingNativeDiagram

/-! Native OD verification of the jointly coded elementary-diagram family.
Each definition is a fixed first-order formula over the ambient ZF model
with finitely many OD parameters. The OD class and closure are the
actual internal notions of YesMetaZFC. -/
namespace UltraNative
open YesMetaZFC.SetTheory
open Definitional.Project Internal InnerModel LargeCardinal
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

theorem od_unique_many (Z : M.Models ZF) {o : M.Domain} (ho : M.IsOrdinal o)
    {n} (φ : UnarySchema n) (ρ : Env M n)
    (params : ∀ i, Od_d (ρ.bound i)) {x}
    (uniq : ∀ y, φ.denote ρ y ↔ y=x) : Od_d x :=
  (ob_ordinal_parameter_l Z ho).mp (ob_closed_l Z o φ ρ
    (fun i => (ob_ordinal_parameter_l Z ho).mpr (params i)) uniq)

theorem od_rank (Z : M.Models ZF) {ν X : M.Domain} (hV : V_d I ν X) : Od_d X := by
  let φ : UnarySchema 1 := {code := closedₛ (v_m (𝒞:=𝒞) (.bound 1) .newest)}
  let ρ : Env M 1 := ⟨fun _ => ν,fun _ => ν⟩
  have sat y : φ.denote ρ y ↔ V_d I ν y := readₛ v_sat_l I Z.1 ..
  exact od_of_unique_l Z φ ρ (fun _ => v_ordinal_l I hV)
    (fun y => (sat y).trans ⟨fun h => ZF.v_unique_l I Z h hV,fun h => h.symm ▸ hV⟩)

theorem od_name (Z : M.Models ZF) {X tag names o : M.Domain}
    (ho : M.IsOrdinal o) (hX : Od_d X) (ht : Od_d tag) (hn : Name_d I X tag names) :
    Od_d names := by
  let φ : UnarySchema 2 := {code := closedₛ (name_m (𝒞:=𝒞) (.bound 1) (.bound 2) .newest)}
  let ρ : Env M 2 := ⟨Fin.cases X (fun _ => tag),fun _ => tag⟩
  have sat y : φ.denote ρ y ↔ Name_d I X tag y := readₛ name_sat_l I Z.1 ..
  exact od_unique_many Z ho φ ρ (Fin.cases hX (fun _ => ht))
    (fun y => (sat y).trans ⟨fun h => name_unique I Z h hn,fun e => e.symm ▸ hn⟩)

set_predicate PairOD_d / pairod_m (p a b) in M using I :=
  ⟪OrderedPairConvention.Interpretation.satisfies_code_iff(p,a,b)⟫

theorem od_pair_code (Z : M.Models ZF) {o a b p : M.Domain} (ho : M.IsOrdinal o)
    (ha : Od_d a) (hb : Od_d b) (hp : I.Codes p a b) : Od_d p := by
  let φ : UnarySchema 2 := {code := closedₛ (pairod_m (𝒞:=𝒞) .newest (.bound 1) (.bound 2))}
  let ρ : Env M 2 := ⟨Fin.cases a (fun _ => b),fun _ => a⟩
  have sat y : φ.denote ρ y ↔ I.Codes y a b := readₛ pairod_sat_l I ..
  exact od_unique_many Z ho φ ρ (Fin.cases ha (fun _ => hb))
    (fun y => (sat y).trans ⟨fun h => I.unique h hp,fun e => e.symm ▸ hp⟩)

theorem spred_code_unique (Z : M.Models ZF) {c d X A R S : M.Domain}
    (h : Spred_d I c X A R) (g : Spred_d I d X A S) : c=d := by
  have eq := h.1.2.2.1.eq_of_pairMember_iff Z.1 g.1.2.2.1 (fun x y => (h.2.2 x y).trans (g.2.2 x y).symm)
  exact I.unique h.1.1 (eq.symm ▸ g.1.1)

theorem od_spred_code (Z : M.Models ZF) {o X A c R : M.Domain}
    (ho : M.IsOrdinal o) (hX : Od_d X) (hA : Od_d A) (h : Spred_d I c X A R) :
    Od_d c := by
  let φ : UnarySchema 2 := {code := closedₛ .existsE (spred_m (𝒞:=𝒞) (.bound 1) (.bound 2) (.bound 3) .newest)}
  let ρ : Env M 2 := ⟨Fin.cases X (fun _ => A),fun _ => A⟩
  have sat y : φ.denote ρ y ↔ ∃ S, Spred_d I y X A S := by
    simp only [φ,schema_eval,Formula.satisfies_exists_iff,spred_sat_l I Z.1]; rfl
  exact od_unique_many Z ho φ ρ (Fin.cases hX (fun _ => hA))
    (fun y => (sat y).trans ⟨fun ⟨S,hS⟩ => spred_code_unique I Z hS h,
      fun e => ⟨R,e.symm ▸ h⟩⟩)

theorem od_diagramfamily (Z : M.Models ZF) {ω X lam c names cut pos neg mt nt B : M.Domain}
    (hlam : M.IsOrdinal lam)
    (hω : Od_d ω) (hX : Od_d X) (hc : Od_d c) (hn : Od_d names) (hcut : Od_d cut)
    (hp : Od_d pos) (hneg : Od_d neg) (hm : Od_d mt) (ht : Od_d nt)
    (hB : DiagramFamily_d I ω X lam c names cut pos neg mt nt B) : Od_d B := by
  let φ : UnarySchema 10 := {code := closedₛ (diagramfamily_m (𝒞:=𝒞) (.bound 10) (.bound 9) (.bound 8)
    (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest)}
  let ρ := (((((((((⟨fun _ => ω,fun _ => ω⟩ : Env M 1).push X).push lam).push c).push names).push cut).push pos).push neg).push mt).push nt
  have sat y : φ.denote ρ y ↔ DiagramFamily_d I ω X lam c names cut pos neg mt nt y := readₛ diagramfamily_sat_l I Z.1 ..
  have hρ : ∀ i, Od_d (ρ.bound i) :=
    Fin.cases ht (Fin.cases hm (Fin.cases hneg (Fin.cases hp (Fin.cases hcut
      (Fin.cases hn (Fin.cases hc (Fin.cases (od_ordinal_l Z hlam) (Fin.cases hX (fun _ => hω)))))))))
  exact od_unique_many Z hlam φ ρ hρ
    (fun y => (sat y).trans ⟨fun h => Z.1.eq_of_same_members y B (fun r => (h r).trans (hB r).symm),
      fun e => e.symm ▸ hB⟩)

#print axioms od_unique_many
#print axioms od_diagramfamily

set_predicate MovedOrdinal_d / movedordinal_m (j a) in M using I :=
  ⟪∃ y, Formula.satisfies_orderedPairMem_iff(a,y,j) ∧ ¬ Formula.satisfies_extensionalEq_iff_eq(a,y)⟫

section Reverse
variable (Z : M.Models ZF)
local_alias "J" => fp_interpretation_l (ZF.models_kpi_l Z)

/-- An expansion satisfying the entire OD diagram chain has a genuine native
elementary self-embedding moving an ordinal below lam. The least moved
ordinal exists internally by actual separation. -/
theorem uniform_diagram_critical {ω lam ν X A c R names cut pos neg mt nt B : M.Domain}
    (hω : M.IsOmega ω) (hlam : M.IsOrdinal lam)
    (hV : V_d J ν X) (hωX : M.mem ω X) (lamX : M.mem lam X)
    (hM : Spred_d J c X A R)
    (hn : Name_d J X pos names)
    (tags : TagsDistinct_d pos neg mt nt)
    (hp : M.mem pos X) (hneg : M.mem neg X) (hmt : M.mem mt X) (hnt : M.mem nt X)
    (cutX : M.mem cut X)
    (hB : DiagramFamily_d J ω X lam c names cut pos neg mt nt B)
    (result : UniformResult_d J ω X lam c B pos neg mt nt) :
    ∃ j κ k, M.mem κ lam ∧ Spred_emb_d J ω X A X A j ∧ Wd_crit_d J X j κ k := by
  classical
  obtain ⟨μ,hμ,hw,lim,g,hg,hs⟩ := result
  have ht := v_transitive_l J hV
  have μX := ht lam lamX μ hμ
  have stage {i q} (hi : M.mem i μ) (hq : M.mem q X)
      (h : DiagramStage_d J ω X c names cut pos neg mt nt μ i q) :=
    hs i hi q hq ((diagramfamily_entry Z hω hV hωX lamX hB hμ hw hi hq).mpr h)
  have diag : ∀ q, M.mem q X → Diagram_d J ω X c names pos neg nt q →
      ConstraintSat_d J ω X c g pos neg mt nt q :=
    fun q hq h => stage hw hq (Or.inl h)
  obtain ⟨j,rec,hj⟩ := diagram_embedding Z hω hV hωX hM.1 hn hg tags hp hneg hnt diag
  have emb : Spred_emb_d J ω X A X A j := ⟨c,R,c,R,hM,hM,hj⟩
  have moved : ∃ ξ, M.mem ξ lam ∧ ∃ y, M.PairMember J ξ y j ∧ ξ ≠ y := by
    apply Classical.byContradiction
    intro hno
    have fixed {ξ} (hξ : M.mem ξ lam) : M.PairMember J ξ ξ j := by
      obtain ⟨y,_,hy⟩ := hj.1.1.2.2 ξ (ht lam lamX ξ hξ)
      have eq : ξ=y := Classical.byContradiction fun he => hno ⟨ξ,hξ,y,hy,he⟩
      exact eq.symm ▸ hy
    obtain ⟨u,uX,hu⟩ := hg.2.2 cut cutX
    obtain ⟨l,lX,hl⟩ := hn.1.2.2 μ μX
    obtain ⟨x,xX,hx⟩ := hg.2.2 l lX
    have jμx := (rec.2 μ x).mpr ⟨l,hl,hx⟩
    have ex := hj.1.1.1.2 μ x μ jμx (fixed hμ)
    obtain ⟨q,hq,code⟩ := direct_code_exists Z hω hV hωX hmt cutX lX
    have hmux := (pure_mem_constraint J tags hg.1 code hu hx).mp
      (stage hw hq (Or.inr (Or.inl ⟨l,hl,code⟩)))
    have humu := ex ▸ hmux
    obtain ⟨i,hi,hui⟩ := lim.2.2 u humu
    have hulam := hlam.transitive μ hμ u humu
    obtain ⟨l',l'X,hl'⟩ := hn.1.2.2 u uX
    obtain ⟨y,yX,hy⟩ := hg.2.2 l' l'X
    have juy := (rec.2 u y).mpr ⟨l',hl',hy⟩
    have ey := hj.1.1.1.2 u y u juy (fixed hulam)
    obtain ⟨q',hq',cd⟩ := direct_code_exists Z hω hV hωX hmt l'X cutX
    have hself := (pure_mem_constraint J tags hg.1 cd hy hu).mp
      (stage hi hq' (Or.inr (Or.inr ⟨u,humu,hui,l',hl',cd⟩)))
    exact KP.mem_irrefl_d (ZF.modelsKP Z) u (ey ▸ hself)
  obtainₛ L,hL := ⟪a∈lam | MovedOrdinal_d(j,a)⟫ using J
  have sub : M.MemberSubset L lam := fun ξ hξ => ((hL ξ).mp hξ).1
  obtain ⟨ξ,hξ,y,hy,hne⟩ := moved
  obtain ⟨κ,hκL,least⟩ := hlam.least_eq_l Z.1 sub ⟨ξ,(hL ξ).mpr ⟨hξ,y,hy,hne⟩⟩
  obtain ⟨hκ,k,hκk,hmoved⟩ := (hL κ).mp hκL
  have fixed {a} (ha : M.mem a κ) : M.PairMember J a a j := by
    have halam := hlam.transitive κ hκ a ha
    obtain ⟨b,_,hb⟩ := hj.1.1.2.2 a (ht lam lamX a halam)
    have eq : a=b := by
      apply Classical.byContradiction
      intro h
      have haL := (hL a).mpr ⟨halam,b,hb,h⟩
      obtain (e|hka) := least a haL
      · exact KP.mem_irrefl_d (ZF.modelsKP Z) κ (e ▸ ha)
      · exact KP.mem_irrefl_d (ZF.modelsKP Z) κ ((hlam.mem hκ).transitive a ha κ hka)
    exact eq.symm ▸ hb
  let nc : Nonempty {x : M.Domain // M.mem x X} := ⟨⟨ω,hωX⟩⟩
  let s : (rt_model_l X nc).Domain := ⟨κ,ht lam lamX κ hκ⟩
  let t : (rt_model_l X nc).Domain := ⟨k,hj.1.1.output_mem_of_pairMember hκk⟩
  have tr := spred_source_l J Z hω emb nc nc
    (Formula.isOrdinal (.bound 0 : Term 1)) (by simp -implicitDefEqProofs)
    ⟨fun _ => s,fun _ => s⟩ ⟨fun _ => t,fun _ => t⟩ (fun _ => hκk)
  simp only [Formula.satisfies_isOrdinal_iff] at tr
  have hkOrd : M.IsOrdinal k := (rt_ordinal_iff_l ht nc (ZF.modelsKP Z) t).mp
    (tr.mp (rt_ordinal_l ht nc s (hlam.mem hκ)))
  exact ⟨j,κ,k,hκ,emb,hlam.mem hκ,ht lam lamX κ hκ,hkOrd,hκk,hmoved,fun a ha => fixed ha⟩

/-- Reverse implication: uniform OD constant-family compactness implies the
native OD-predicate condition for ultraexactness. All code and structure
parameters in the elementary-diagram family are actually OD. -/
theorem uniform_cp_to_ue {ω lam ν X : M.Domain}
    (hω : M.IsOmega ω) (hlam : M.IsOrdinal lam) (hν : M.SuccessorOf ν lam)
    (hV : V_d J ν X) (hωX : M.mem ω X)
    (hCP : UniformCP_d J ω X lam) : UE_d J ω X lam := by
  intro A hA odA
  have hωOrd := hω.isOrdinal (ZF.modelsKP Z)
  have odω := od_ordinal_l Z hωOrd
  have odX := od_rank J Z hV
  have ht := v_transitive_l J hV
  have lamX := ZF.v_ordinal_mem_l J Z hV hν.predecessor_mem
  obtain ⟨c,R,hM⟩ := spred_exists_l J Z ⟨ω,hωX⟩ hA
  have odc := od_spred_code J Z hlam odX odA hM
  obtain ⟨pos,np⟩ := num_exists_l (ZF.modelsKP Z) 0
  obtain ⟨neg,nn⟩ := num_exists_l (ZF.modelsKP Z) 1
  obtain ⟨mt,nm⟩ := num_exists_l (ZF.modelsKP Z) 2
  obtain ⟨nt,ntn⟩ := num_exists_l (ZF.modelsKP Z) 3
  have memNat {n x} (h : Num_d n x) : M.mem x ω := num_mem_l Z.1 hω h
  have odNat {n x} (h : Num_d n x) : Od_d x := od_ordinal_l Z (hω.members_areOrdinals (ZF.modelsKP Z) x (memNat h))
  have inX {n x} (h : Num_d n x) : M.mem x X := ht ω hωX x (memNat h)
  have ne {n m x y} (hx : Num_d n x) (hy : Num_d m y) (hnm : n≠m) : x≠y :=
    fun e => hnm (num_injective_l (ZF.modelsKP Z) hx (e.symm ▸ hy))
  have tags : TagsDistinct_d pos neg mt nt :=
    ⟨ne np nn (by decide),ne np nm (by decide),ne np ntn (by decide),
      ne nn nm (by decide),ne nn ntn (by decide),ne nm ntn (by decide)⟩
  obtain ⟨names,hname⟩ := name_exists Z hω hV hωX (inX np)
  have odNames := od_name J Z hlam odX (odNat np) hname
  have hων : M.MemberSubset ω ν := (v_ordinal_l J hV).transitive ω
    (ZF.v_ordinal_height_l Z hV hωOrd hωX)
  obtain ⟨cut,cutX,hcut⟩ := fp_rank_pair_l J Z hω hV hων (inX nn) (inX np)
  have odCut := od_pair_code J Z hlam (odNat nn) (odNat np) hcut
  obtain ⟨B,hB⟩ := diagramfamily_exists J Z
    (ω:=ω) (X:=X) (lam:=lam) (c:=c) (names:=names) (cut:=cut)
    (pos:=pos) (neg:=neg) (mt:=mt) (nt:=nt)
  have odB := od_diagramfamily J Z hlam odω odX odc odNames odCut (odNat np) (odNat nn) (odNat nm) (odNat ntn) hB
  have subB : M.MemberSubset B X := fun r hr => ((hB r).mp hr).1
  have locals := diagramfamily_local Z hω hV hωX hlam lamX hM.1 hname hcut tags cutX (inX np) hB
  have res := hCP A hA odA c R hM B subB odB pos (memNat np) neg (memNat nn) mt (memNat nm) nt (memNat ntn) tags locals
  obtain ⟨j,κ,k,hκ,emb,hcrit⟩ := uniform_diagram_critical Z hω hlam hV hωX lamX hM hname tags
    (inX np) (inX nn) (inX nm) (inX ntn) cutX hB res
  exact ⟨j,κ,k,hκ,emb,hcrit.ordinal,hcrit.source,hcrit.ordinal_image,hcrit.image,hcrit.moved,hcrit.fixed⟩

/-- Answer to Osinski Question 7.4 in its uniform OD-family,
constant-expansion compactness formulation. This is a different and
narrower formulation than the arbitrary-vocabulary paper candidate.
The left side is the native ABGL OD-predicate definition. The proof takes
place in a genuine background ZF model and makes no choice assumption
in that model. -/
theorem question7_4_constant_families {ω lam ν X : M.Domain}
    (hω : M.IsOmega ω) (hlam : M.IsOrdinal lam) (hν : M.SuccessorOf ν lam)
    (hV : V_d J ν X) (hωX : M.mem ω X) :
    UE_d J ω X lam ↔ UniformCP_d J ω X lam :=
  ⟨ue_to_uniform_cp Z hω hlam hν hV hωX,uniform_cp_to_ue Z hω hlam hν hV hωX⟩
/-- Stated for exactly the infinite cardinals of the ambient ZF model.
The ω-in-rank condition used by the implementation follows from infinitude
and the successor rank; it is not an additional cardinal hypothesis. -/
theorem question7_4_infinite_cardinal {ω lam ν X : M.Domain}
    (hω : M.IsOmega ω) (hCard : M.IsCardinal J lam)
    (inf : ω = lam ∨ M.mem ω lam) (hν : M.SuccessorOf ν lam)
    (hV : V_d J ν X) :
    UE_d J ω X lam ↔ UniformCP_d J ω X lam := by
  have lamX := ZF.v_ordinal_mem_l J Z hV hν.predecessor_mem
  have hωX : M.mem ω X := inf.elim (fun e => e.symm ▸ lamX) (fun h => v_transitive_l J hV lam lamX ω h)
  exact question7_4_constant_families Z hω hCard.1 hν hV hωX
end Reverse

#print axioms question7_4_infinite_cardinal
#print axioms uniform_cp_to_ue
#print axioms question7_4_constant_families
end UltraNative
