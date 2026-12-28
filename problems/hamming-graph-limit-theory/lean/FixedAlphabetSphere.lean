import FixedAlphabetMorleyLower

/-! Explicit sphere rank for the previously verified fixed-alphabet
infinite-direction theory. This is a corollary of the finite-region
upper bound, the rank-cell lower bound, and graph isomorphism
invariance. The root is not assumed to be the zero vector. -/
namespace HammingLimit
open Set Function Finsupp FirstOrder FirstOrder.Language
open scoped Classical
noncomputable section
universe u v w
variable {K : Type w} [AddCommGroup K] {F : Frame.{u,v}}

def negVertex (o : Vertex K F) : Vertex K F :=
  ⟨o.comp,-o.coord,fun d hd => o.valid _ (by simpa using hd)⟩

def translateFun (o x : Vertex K F) : Vertex K F :=
  if hc : x.comp=o.comp then
    ⟨x.comp,x.coord+o.coord,by
      intro d hd
      by_cases hx : x.coord d=0
      · have ho : o.coord d≠0 := by simpa [Finsupp.add_apply,hx] using hd
        exact hc.symm ▸ o.valid d ho
      · exact x.valid d hx⟩
  else x

theorem translate_comp (o x : Vertex K F) : (translateFun o x).comp=x.comp := by
  by_cases h : x.comp=o.comp <;> simp [translateFun,h]

theorem translate_coord (o x : Vertex K F) :
    (translateFun o x).coord=if x.comp=o.comp then x.coord+o.coord else x.coord := by
  by_cases h : x.comp=o.comp <;> simp [translateFun,h]

theorem neg_translate (o x : Vertex K F) :
    translateFun (negVertex o) (translateFun o x)=x := by
  refine Vertex.ext' (by rw [translate_comp,translate_comp]) ?_
  rw [translate_coord,translate_coord,translate_comp]
  change (if x.comp=o.comp then (if x.comp=o.comp then x.coord+o.coord else x.coord)+(-o.coord)
    else if x.comp=o.comp then x.coord+o.coord else x.coord)=x.coord
  by_cases h : x.comp=o.comp <;> simp [h]

def translateEquiv (o : Vertex K F) : Vertex K F ≃ Vertex K F :=
  ⟨translateFun o,translateFun (negVertex o),neg_translate o,fun x => by
    have hn : negVertex (negVertex o)=o := Vertex.ext' rfl (by simp [negVertex])
    simpa only [hn] using neg_translate (negVertex o) x⟩

theorem translate_adj (o x y : Vertex K F) :
    (hammingGraph K F).Adj x y ↔
      (hammingGraph K F).Adj (translateEquiv o x) (translateEquiv o y) := by
  change x.comp=y.comp ∧ (x.coord-y.coord).support.card=1 ↔
    (translateFun o x).comp=(translateFun o y).comp ∧
      ((translateFun o x).coord-(translateFun o y).coord).support.card=1
  rw [translate_comp,translate_comp]
  apply and_congr_right
  intro hxy
  rw [translate_coord,translate_coord]
  by_cases hx : x.comp=o.comp
  · have hy : y.comp=o.comp := hxy.symm.trans hx
    rw [ite_eq_left hx,ite_eq_left hy,add_sub_add_right_eq_sub]
  · have hy : y.comp≠o.comp := fun h => hx (hxy.trans h)
    rw [ite_eq_right hx,ite_eq_right hy]

theorem sphere_translate (o x : Vertex K F) (r : ℕ) :
    graphDistEq (hammingGraph K F) r (cellRoot o.comp) x ↔
      graphDistEq (hammingGraph K F) r o (translateEquiv o x) := by
  rw [graphDistEq_hamming_iff,graphDistEq_hamming_iff]
  change o.comp=x.comp ∧ (0-x.coord).support.card=r ↔
    o.comp=(translateFun o x).comp ∧ (o.coord-(translateFun o x).coord).support.card=r
  rw [translate_comp]
  apply and_congr_right
  intro h
  rw [translate_coord,ite_eq_left h.symm]
  have he : o.coord-(x.coord+o.coord)=0-x.coord := by abel
  rw [he]

theorem zero_sphere_rank [Finite K] [Nontrivial K]
    (hInf : ∀ c, (F.allowed c).Infinite) (c : F.C) (r : ℕ) :
    MRge r {x | graphDistEq (hammingGraph K F) r (cellRoot c) x} ∧
      ¬MRge (r+1) {x | graphDistEq (hammingGraph K F) r (cellRoot c) x} := by
  have hEq : {x | graphDistEq (hammingGraph K F) r (cellRoot c) x} =
      rankCell (K:=K) c ∅ (fun _ => 0) r := by
    ext x
    change graphDistEq (hammingGraph K F) r (cellRoot c) x ↔ x∈rankCell c ∅ (fun _ => 0) r
    rw [graphDistEq_hamming_iff]
    change c=x.comp ∧ (0-x.coord).support.card=r ↔
      x.comp=c ∧ (∀ i∈(∅:Finset F.D),x.coord i=0) ∧ (anonSupp (↑(∅:Finset F.D) : Set F.D) x).card=r
    simp [anonSupp,eq_comm]
  refine ⟨?_,?_⟩
  · rw [hEq]
    exact rankCell_lower hInf r c ∅ (fun _ => 0) (by simp)
  · intro h
    apply ball_rank_upper (K:=K) hInf (cellRoot c) r
    exact h.mono (fun x hx => (graphDistEq_hamming_iff r (cellRoot c) x).mp hx |>.imp_right Eq.le)

theorem frame_sphere_rank [Finite K] [Nontrivial K]
    (hInf : ∀ c, (F.allowed c).Infinite) (o : Vertex K F) (r : ℕ) :
    @ModelMRge (Vertex K F) (hammingGraph K F).structure r
        {x | graphDistEq (hammingGraph K F) r o x} ∧
      ¬@ModelMRge (Vertex K F) (hammingGraph K F).structure (r+1)
        {x | graphDistEq (hammingGraph K F) r o x} := by
  let H := hammingGraph K F
  let _ : Language.graph.Structure (Vertex K F) := H.structure
  let e := graphFOEquiv H H (translateEquiv o) (translate_adj o)
  let X : Set (Vertex K F) := {x | graphDistEq H r (cellRoot o.comp) x}
  let Y : Set (Vertex K F) := {x | graphDistEq H r o x}
  have hEq : X=e ⁻¹' Y := by ext x; exact sphere_translate o x r
  obtain ⟨hl,hu⟩ := zero_sphere_rank (K:=K) hInf o.comp r
  have hlow : ModelMRge r X := (frame_modelMRge r X).mpr hl
  have hupp : ¬ModelMRge (r+1) X := fun h => hu ((frame_modelMRge _ X).mp h)
  change ModelMRge r Y ∧ ¬ModelMRge (r+1) Y
  refine ⟨?_,fun h => ?_⟩
  · have he : e.symm ⁻¹' X=Y := by rw [hEq]; ext x; simp
    rw [← he]
    exact modelMRge_preimage e.symm hlow
  · exact hupp (by rw [hEq]; exact modelMRge_preimage e h)

/-- Every sphere of radius r in every fixed-q model has Morley rank r. -/
theorem fixed_q_any_model_sphere_rank (q : ℕ) [Fact (1<q)]
    (M : Type u) [Language.graph.Structure M] [M ⊨ limitTheory (ZMod q)]
    (H : SimpleGraph M) (hH : H.structure=(inferInstance : Language.graph.Structure M))
    (o : M) (r : ℕ) :
    ModelMRge r {x | graphDistEq H r o x} ∧ ¬ModelMRge (r+1) {x | graphDistEq H r o x} := by
  obtain ⟨F,_,hInf,⟨e⟩⟩ := (fixed_q_model_classification q M).mp inferInstance
  let J := hammingGraph (ZMod q) F
  let _ : Language.graph.Structure (Vertex (ZMod q) F) := J.structure
  have hDist (x : M) : graphDistEq H r o x ↔ graphDistEq J r (e o) (e x) := by
    have h₁ : sat H (distanceForm r (0:Fin 2) 1) ![o,x] ↔ graphDistEq H r o x :=
      sat_distanceForm H r 0 1 ![o,x]
    have h₂ : sat J (distanceForm r (0:Fin 2) 1) ![e o,e x] ↔ graphDistEq J r (e o) (e x) :=
      sat_distanceForm J r 0 1 ![e o,e x]
    rw [← h₁,← h₂]
    have he : (e : M→Vertex (ZMod q) F) ∘ (![o,x] : Fin 2→M) = ![e o,e x] := by
      funext j; fin_cases j <;> rfl
    have h₀ : (e : M→Vertex (ZMod q) F) ∘ Empty.elim=Empty.elim := Subsingleton.elim _ _
    have hp := StrongHomClass.realize_boundedFormula e (distanceForm r (0:Fin 2) 1)
      (v:=Empty.elim) (xs:=![o,x])
    rw [he,h₀] at hp
    unfold sat
    rw [hH]
    exact hp.symm
  let Y : Set (Vertex (ZMod q) F) := {x | graphDistEq J r (e o) x}
  let X : Set M := {x | graphDistEq H r o x}
  have hEq : X=e ⁻¹' Y := by ext x; exact hDist x
  obtain ⟨hl,hu⟩ := frame_sphere_rank hInf (e o) r
  change ModelMRge r X ∧ ¬ModelMRge (r+1) X
  rw [hEq]
  refine ⟨modelMRge_preimage e hl,fun h => ?_⟩
  apply hu
  have he : e.symm ⁻¹' (e ⁻¹' Y)=Y := by ext x; simp
  change ModelMRge (r+1) Y
  rw [← he]
  exact modelMRge_preimage e.symm h

#print axioms fixed_q_any_model_sphere_rank
end
end HammingLimit
