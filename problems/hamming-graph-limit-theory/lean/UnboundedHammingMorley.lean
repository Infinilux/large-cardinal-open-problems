import UnboundedHammingMorleyLower
import UnboundedHammingMorleyUpper

/-! The simultaneous-unbounded Hamming theory has universe rank
omega and every sphere of radius r has exact rank 2*r. These are
statements about the actual graph-language rank in every model, not
only about a selected countable presentation. -/
namespace HammingLimit
open Set Function FirstOrder FirstOrder.Language
open scoped Classical BigOperators
noncomputable section
universe u v w
variable {F : VariableFrame.{u,v,w}}
local instance : Language.graph.Structure (VarVertex F) := (varHamming F).structure

theorem varZero_sphere_rank [Nonempty F.dirs.C]
    (hD : ∀ c, (F.dirs.allowed c).Infinite) (hA : ∀ d, Infinite (F.alphabet d))
    (c : F.dirs.C) (r : ℕ) :
    ModelMRge (2*r) {x | graphDistEq (varHamming F) r (varZero F c) x} ∧
      ¬ModelMRge (2*r+1) {x | graphDistEq (varHamming F) r (varZero F c) x} := by
  have he : {x | graphDistEq (varHamming F) r (varZero F c) x} =
      varCell c ∅ ∅ (fun _ => none) r := by
    ext x
    rw [Set.mem_ofPred,graphDistEq_var_iff,varDist_comm,varDist_zeroRoot]
    simp [varCell,varAnonSupp,varZero,eq_comm]
  rw [he]
  exact ⟨varCell_lower hD hA _ c ∅ ∅ _ _ (by simp) (by simp) (by simp),
    varCell_upper hD hA _ c ∅ ∅ _ _ (by simp) (by simp) (by simp)⟩

theorem varSphere_rank [Nonempty F.dirs.C]
    (hD : ∀ c, (F.dirs.allowed c).Infinite) (hA : ∀ d, Infinite (F.alphabet d))
    (o : VarVertex F) (r : ℕ) :
    ModelMRge (2*r) {x | graphDistEq (varHamming F) r o x} ∧
      ¬ModelMRge (2*r+1) {x | graphDistEq (varHamming F) r o x} := by
  let H := varHamming F
  let e := graphFOEquiv H H (varSwapEquiv o) (varSwap_adj o)
  let X : Set (VarVertex F) := {x | graphDistEq H r (varZero F o.comp) x}
  let Y : Set (VarVertex F) := {x | graphDistEq H r o x}
  have hEq : X=e ⁻¹' Y := by ext x; exact varSphere_swap o x r
  obtain ⟨hl,hu⟩ := varZero_sphere_rank hD hA o.comp r
  change ModelMRge (2*r) Y ∧ ¬ModelMRge (2*r+1) Y
  refine ⟨?_,fun h => ?_⟩
  · have he : e.symm ⁻¹' X=Y := by rw [hEq]; ext x; simp
    rw [← he]
    exact modelMRge_preimage e.symm hl
  · apply hu
    change ModelMRge (2*r+1) X
    rw [hEq]
    exact modelMRge_preimage e h

theorem varBall_rank_upper [Nonempty F.dirs.C]
    (hD : ∀ c, (F.dirs.allowed c).Infinite) (hA : ∀ d, Infinite (F.alphabet d))
    (o : VarVertex F) (r : ℕ) :
    ¬ ModelMRge (2*r+1) {x | varClose r o x} := by
  intro h
  let X (s : ℕ) := {x | graphDistEq (varHamming F) s o x}
  have hs : {x | varClose r o x} ⊆ ⋃ s∈Finset.range (r+1),X s := by
    intro x hx
    exact Set.mem_iUnion.mpr ⟨varDist o x,Set.mem_iUnion.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hx.2),(graphDistEq_var_iff _ _ _).mpr ⟨hx.1,rfl⟩⟩⟩
  obtain ⟨s,hs,hR⟩ := (ModelMRge.finite_union _ X).mp (h.mono hs)
  have hsr : s≤r := Nat.le_of_lt_succ (Finset.mem_range.mp hs)
  exact (varSphere_rank hD hA o s).2 (hR.le (by omega))

theorem varDef_locality [Nonempty F.dirs.C]
    (hD : ∀ c, (F.dirs.allowed c).Infinite) (hA : ∀ d, Infinite (F.alphabet d))
    {X : Set (VarVertex F)} (hX : ModelUnaryDef X) :
    ∃ B : Finset (VarVertex F), ∃ r : ℕ, ∀ x y,
      (∀ b∈B, ¬varClose r b x) → (∀ b∈B,¬varClose r b y) →
      (x∈X ↔ y∈X) := by
  obtain ⟨φ,hφ⟩ := hX
  obtain ⟨n,a,ψ,_,hψ⟩ := var_finite_unary_formula φ (id : VarVertex F→VarVertex F)
  refine ⟨Finset.univ.image a,3^qRank ψ,fun x y hx hy => ?_⟩
  rw [hφ x,hφ y,hψ x,hψ y]
  exact varFiniteLocality hD hA ψ a
    (fun j => hx _ (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩))
    (fun j => hy _ (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩))

theorem varFar_finset [Nonempty F.dirs.C]
    (hD : ∀ c, (F.dirs.allowed c).Infinite) (hA : ∀ d, Infinite (F.alphabet d))
    (B : Finset (VarVertex F)) (r : ℕ) :
    ∃ x : VarVertex F, ∀ b∈B, ¬varClose r b x := by
  let e : Fin B.card ≃ ↑B := (Fintype.equivFinOfCardEq (by simp)).symm
  obtain ⟨x,hx⟩ := var_exists_far (fun i => (e i).val)
    (enough_of_infinite _ hD (B.card*(r+1))) (enoughValues_of_infinite hA 2) le_rfl
  refine ⟨x,fun b hb => ?_⟩
  have he : (e (e.symm ⟨b,hb⟩)).val=b := by simp
  rw [← he]
  exact hx _

theorem varRank_omega_far [Nonempty F.dirs.C]
    (hD : ∀ c, (F.dirs.allowed c).Infinite) (hA : ∀ d, Infinite (F.alphabet d))
    {X : Set (VarVertex F)} (hX : ModelMRgeOmega X)
    (B : Finset (VarVertex F)) (r : ℕ) :
    ∃ x∈X, ∀ b∈B, ¬varClose r b x := by
  by_contra! hn
  have hs : X⊆⋃ b∈B,{x | varClose r b x} := by
    intro x hx
    obtain ⟨b,hb,he⟩ := hn x hx
    exact Set.mem_iUnion.mpr ⟨b,Set.mem_iUnion.mpr ⟨hb,he⟩⟩
  obtain ⟨b,_,hr⟩ := (ModelMRge.finite_union B (fun b => {x | varClose r b x})).mp
    ((hX (2*r+1)).mono hs)
  exact varBall_rank_upper hD hA b r hr

theorem varUniverse_rank_omega [Nonempty F.dirs.C]
    (hD : ∀ c, (F.dirs.allowed c).Infinite) (hA : ∀ d, Infinite (F.alphabet d)) :
    ModelMRgeOmega (Set.univ : Set (VarVertex F)) ∧
      ¬ModelMRgeOmegaSucc (Set.univ : Set (VarVertex F)) := by
  refine ⟨fun n => ?_,?_⟩
  · let c := Classical.choice ‹Nonempty F.dirs.C›
    exact (((varZero_sphere_rank hD hA c n).1).le (by omega)).mono (Set.subset_univ _)
  · rintro ⟨D,hDdef,hdis,hr⟩
    obtain ⟨B,r,hB⟩ := varDef_locality hD hA (hDdef 0)
    obtain ⟨C,s,hC⟩ := varDef_locality hD hA (hDdef 1)
    obtain ⟨x,hx,hxf⟩ := varRank_omega_far hD hA (hr 0) B r
    obtain ⟨y,hy,hyf⟩ := varRank_omega_far hD hA (hr 1) C s
    obtain ⟨z,hzf⟩ := varFar_finset hD hA (B∪C) (max r s)
    have hz₀ : z∈D 0 := (hB x z hxf (fun b hb h =>
      hzf b (Finset.mem_union_left _ hb) (varClose_mono h (le_max_left _ _)))).mp hx.2
    have hz₁ : z∈D 1 := (hC y z hyf (fun b hb h =>
      hzf b (Finset.mem_union_right _ hb) (varClose_mono h (le_max_right _ _)))).mp hy.2
    exact Set.disjoint_left.mp (hdis (by decide : (0:ℕ)≠1)) ⟨Set.mem_univ _,hz₀⟩ ⟨Set.mem_univ _,hz₁⟩

/-- Exact universe rank in every model of the actual complete theory. -/
theorem unbounded_any_model_rank_omega (M : Type u) [Language.graph.Structure M]
    [M ⊨ unboundedLimitTheory] :
    ModelMRgeOmega (Set.univ : Set M) ∧ ¬ModelMRgeOmegaSucc (Set.univ : Set M) := by
  obtain ⟨F,hF,hD,hA,⟨e⟩⟩ := (unbounded_model_classification M).mp inferInstance
  let _ : Nonempty F.dirs.C := hF
  obtain ⟨hl,hu⟩ := varUniverse_rank_omega hD hA
  refine ⟨?_,fun h => ?_⟩
  · have hh := modelMRgeOmega_preimage e hl
    simpa using hh
  · apply hu
    have hh := modelMRgeOmegaSucc_preimage e.symm h
    simpa using hh

/-- Exact sphere rank at every center in every graph model of the
simultaneous-unbounded limit. -/
theorem unbounded_any_model_sphere_rank (M : Type u) [Language.graph.Structure M]
    [M ⊨ unboundedLimitTheory]
    (H : SimpleGraph M) (hH : H.structure=(inferInstance : Language.graph.Structure M))
    (o : M) (r : ℕ) :
    ModelMRge (2*r) {x | graphDistEq H r o x} ∧
      ¬ModelMRge (2*r+1) {x | graphDistEq H r o x} := by
  obtain ⟨F,hF,hD,hA,⟨e⟩⟩ := (unbounded_model_classification M).mp inferInstance
  let _ : Nonempty F.dirs.C := hF
  let J := varHamming F
  let _ : Language.graph.Structure (VarVertex F) := J.structure
  have hDist (x : M) : graphDistEq H r o x ↔ graphDistEq J r (e o) (e x) := by
    have h₁ : sat H (distanceForm r (0:Fin 2) 1) ![o,x] ↔ graphDistEq H r o x :=
      sat_distanceForm H r 0 1 ![o,x]
    have h₂ : sat J (distanceForm r (0:Fin 2) 1) ![e o,e x] ↔ graphDistEq J r (e o) (e x) :=
      sat_distanceForm J r 0 1 ![e o,e x]
    rw [← h₁,← h₂]
    have he : (e : M→VarVertex F) ∘ (![o,x] : Fin 2→M) = ![e o,e x] := by
      funext j; fin_cases j <;> rfl
    have h₀ : (e : M→VarVertex F) ∘ Empty.elim=Empty.elim := Subsingleton.elim _ _
    have hp := StrongHomClass.realize_boundedFormula e (distanceForm r (0:Fin 2) 1)
      (v:=Empty.elim) (xs:=![o,x])
    rw [he,h₀] at hp
    unfold sat
    rw [hH]
    exact hp.symm
  let Y : Set (VarVertex F) := {x | graphDistEq J r (e o) x}
  let X : Set M := {x | graphDistEq H r o x}
  have hEq : X=e ⁻¹' Y := by ext x; exact hDist x
  obtain ⟨hl,hu⟩ := varSphere_rank hD hA (e o) r
  change ModelMRge (2*r) X ∧ ¬ModelMRge (2*r+1) X
  rw [hEq]
  refine ⟨modelMRge_preimage e hl,fun h => ?_⟩
  apply hu
  have he : e.symm ⁻¹' (e ⁻¹' Y)=Y := by ext x; simp
  change ModelMRge (2*r+1) Y
  rw [← he]
  exact modelMRge_preimage e.symm h

#print axioms unbounded_any_model_rank_omega
#print axioms unbounded_any_model_sphere_rank
end
end HammingLimit
