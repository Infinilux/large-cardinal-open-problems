import KY.Ground
import KY.Inner
namespace KY
open YesMetaZFC YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal LargeCardinal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-! Object-language sentences, using all syntax codes *of the model*
in Smap_d. The choice clause is the layer principle used in the paper. -/
section
variable {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate RankMap / rankMapCode[𝒞] (ω κ X Y j k) in M using I :=
  ⟪(∃ b R d S, smem_sat_l(b,X,R) ∧ smem_sat_l(d,Y,S) ∧ smap_sat_l(ω,b,d,X,Y,j)) ∧
    Formula.satisfies_isTransitive_iff(Y) ∧ wd_crit_sat_l(X,j,κ,k)⟫

set_predicate SomeCritical / criticalCode[𝒞] () bound in M using I :=
  ⟪∃ ω κ V X, Formula.satisfies_isOmega_iff(ω) ∧ v_sat_l(κ,V) ∧
    Formula.satisfies_isPowerSet_iff(X,V) ∧ ∃ Y j k, RankMap(ω,κ,X,Y,j,k)⟫

set_predicate Layered / layeredCode (ω) in M :=
  ⟪∀ Y, ∃ L T, fn0_sat_l(ω,T,L) ∧
    (∀ y ∈ Y, ∃ i ∈ ω, ∃ B, Rd_entry_d(i,B,L) ∧ y ∈ B) ∧
    ∀ i B, Rd_entry_d(i,B,L) → ∃ δ e, Formula.satisfies_isOrdinal_iff(δ) ∧
      fn0_sat_l(δ,B,e) ∧ ∀ y ∈ B, ∃ j ∈ δ, Rd_entry_d(j,y,e)⟫

set_predicate Precedes / precedesCode (U g f) in M :=
  ⟪∃ A ∈ U, ∀ i ∈ A, ∃ x y, Rd_entry_d(i,x,g) ∧ Rd_entry_d(i,y,f) ∧ x ∈ y⟫

set_predicate Minima / minimaCode[𝒞] (κ U) in M using I :=
  ⟪∀ D, (∃ f, f ∈ D) →
    (∀ f ∈ D, Formula.satisfies_isFunction_iff(f) ∧ Formula.satisfies_isDomain_iff(κ,f)) →
    ∃ f ∈ D, ∀ g ∈ D, ¬ Precedes(U,g,f)⟫

set_predicate Omits / omitsCode[𝒞] (ω κ X V) in M using I :=
  ⟪∀ Y j k, RankMap(ω,κ,X,Y,j,k) → ∃ W w,
    Rd_entry_d(V,W,j) ∧ fn0_sat_l(ω,W,w) ∧ (∀ t ∈ w, t ∈ W) ∧ w ∉ Y⟫

set_predicate SeparationWitness / witnessCode[𝒞] () bound in M using I :=
  ⟪∃ ω κ V X U, Formula.satisfies_isOmega_iff(ω) ∧ v_sat_l(κ,V) ∧
    Formula.satisfies_isPowerSet_iff(X,V) ∧
    (∃ Y j k, RankMap(ω,κ,X,Y,j,k)) ∧
    nm_measure_sat_l(κ,U) ∧ Layered(ω) ∧ Minima(κ,U) ∧ Omits(ω,κ,X,V)⟫
end

noncomputable def criticalSentence : Sentence :=
  ⟨criticalCode kpair_convention_l, criticalCode_freeClosed _⟩
noncomputable def separationSentence : Sentence :=
  ⟨witnessCode kpair_convention_l, witnessCode_freeClosed _⟩

def Plus (σ : Sentence) : SetTheory.Theory := fun s => ZF s ∨ s = σ
abbrev CriticalTheory := Plus criticalSentence
abbrev Target := Plus separationSentence

local_alias "I" => kp_pair_l (ZF.modelsKP Z)

theorem modelsPlus {σ : Sentence} {P : M.Models ZF → Prop}
    (read : ∀ (z : M.Models ZF) (ρ : Env M 0), Formula.satisfies ρ σ.formula ↔ P z) :
    M.Models (Plus σ) ↔ ∃ z, P z := by
  constructor
  · intro h
    obtain ⟨a⟩ := M.nonempty
    let z : M.Models ZF := ⟨h.1,fun s hs => h.2 s (.inl hs)⟩
    exact ⟨z,(read z ⟨Fin.elim0,fun _ => a⟩).mp (h.2 _ (.inr rfl) _)⟩
  · rintro ⟨z,h⟩
    refine ⟨z.1,fun s hs => ?_⟩
    rcases hs with hs | rfl
    · exact z.2 s hs
    · exact fun f => (read z ⟨Fin.elim0,f⟩).mpr h

theorem criticalIff : M.Models CriticalTheory ↔
    ∃ z : M.Models ZF, SomeCritical (kp_pair_l (ZF.modelsKP z)) :=
  modelsPlus fun z => criticalCode_sat_l _ z.1

theorem targetIff : M.Models Target ↔
    ∃ z : M.Models ZF, SeparationWitness (kp_pair_l (ZF.modelsKP z)) :=
  modelsPlus fun z => witnessCode_sat_l _ z.1

theorem criticalLower (con : Consistent CriticalTheory) : Consistent Source := by
  obtain ⟨N,model,_⟩ := countableModel (.inl .extensionality) con
  obtain ⟨z,ω,κ,V,X,hw,rank,power,emb⟩ := criticalIff.mp model
  obtain ⟨L,_,C,_,m⟩ := consistencyLower z hw rank power emb
  exact FirstOrderSemantics.consistent_l (sourceIff.mpr ⟨C,m⟩)

theorem targetLower (con : Consistent Target) : Consistent Source := by
  obtain ⟨N,model,_⟩ := countableModel (.inl .extensionality) con
  obtain ⟨z,ω,κ,V,X,_,hw,rank,power,emb,_⟩ := targetIff.mp model
  exact criticalLower (FirstOrderSemantics.consistent_l
    (criticalIff.mpr ⟨z,ω,κ,V,X,hw,rank,power,emb⟩))

/-- Unpack a single first-order sentence. The same measure gives the
diagonal embedding, the critical point and the internal minimum property. -/
theorem targetMeaning (h : M.Models Target) :
    ∃ (z : M.Models ZF) (ω κ V X U : M.Domain), M.IsOmega ω ∧
      V_d (kp_pair_l (ZF.modelsKP z)) κ V ∧ M.IsPowerSetOf X V ∧
      (∃ Y j k, RankMap (kp_pair_l (ZF.modelsKP z)) ω κ X Y j k) ∧
      Ultrapower z κ U ∧ Missing z ω κ X V ∧ MissingClass z ω κ X V := by
  obtain ⟨z,ω,κ,V,X,U,hw,rank,pow,emb,m,lay,wf,miss⟩ := targetIff.mp h
  refine ⟨z,ω,κ,V,X,U,hw,rank,pow,emb,?_,?_,?_⟩
  · obtain ⟨Y,j,k,p,ty,hc⟩ := emb
    obtain ⟨_,e⟩ := asPredicate z p
    have wk := ed_critical_omega_l _ z hw e (transPower z rank pow) ty hc
    have mc : ModChoice z κ (fun A => M.mem A U) := modChoice z m.ultra (m.complete ω wk) lay
    exact ⟨m,mc,elementary z m.ultra mc,
      critical z m.ultra hc.ordinal m.nonprincipal m.complete m.normal,
      ky_models_zf z m.ultra mc,wf,setLike z m.ultra⟩
  · exact fun Y j k p ty hc => miss Y j k ⟨p,ty,hc⟩
  · intro Y j k p ty hc T incl cut
    obtain ⟨W,w,im,fn,sub,neg⟩ := miss Y j k ⟨p,ty,hc⟩
    obtain ⟨_,_,_,_,_,_,map⟩ := p
    exact ⟨W,w,im,fn,fun x hx => incl x (ty W (map.1.1.output_mem_of_pairMember im) x hx),
      fun h => neg (cut W im w h sub)⟩
end KY
