import KYOriginal33TarskiEndAssignment

namespace KaragilaYuan.SyntacticForcingModel.InternalZF.NativeTarski

open KYGroundModel GroundHS ZFSyntax InternalSeed InternalLos InternalOmega
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 900000
universe u v
variable {A : Type u} {B : Type v} (R : A → A → Prop) (S : B → B → Prop)
variable (M : WModelOfZF R) (N : WModelOfZF S) (e : EndExtension R S)
variable (j : B → A) (elem : Elementary S R j)
variable (hω : e.map (omega R M)=omega S N)

include elem in
theorem edge_elem_iff (a b c : B) :
    Edge R M (j a) (j b) (j c) ↔ Edge S N a b c :=
  ((realize_pairMemAt_any R M 0 1 2 (j ∘ (![a,b,c] : Fin 3 → B))).symm.trans
    ((elem (pairMemAt 0 1 2) ![a,b,c]).trans (realize_pairMemAt_any S N 0 1 2 ![a,b,c])))

theorem correlation_reads_matching {n} (K Ω D N₀ E₀ F g : Fin n) (ρ : Fin n → B)
    (hω' : ρ Ω=omega S N)
    (h : realize S (TarskiCorrelation.correlationAt K Ω D N₀ E₀ F g) ρ)
    {r t : B} (he : Edge S N (ρ K) r t) :
    S r (ρ E₀) ∧ S t (ρ F) ∧ Matching S N (ρ D) (ρ N₀) (ρ g) r t := by
  simp only [TarskiCorrelation.correlationAt,TarskiCorrelation.corrEntryAt,
    TarskiCorrelation.matchAt,Axioms.realize_all,Axioms.realize_equiv,Axioms.realize_imp,
    UltrapowerSentence.boundedEx,UltrapowerSentence.boundedAll,realize,realize_pairAt_any S N,
    realize_pairMemAt_any S N] at h
  obtain ⟨r',hr,t',ht,hp,hm⟩ := (h (pair S N r t)).1 he
  obtain ⟨rfl,rfl⟩ := pair_inj S N hp
  refine ⟨hr,ht,?_⟩
  have hm' : ∀ i, S i (ρ Ω) → ∃ x, S x (ρ D) ∧ ∃ y, S y (ρ N₀) ∧
      Edge S N r i x ∧ Edge S N t i y ∧ Edge S N (ρ g) x y := hm
  unfold Matching
  rw [← hω']
  exact hm'

include elem hω in
theorem matched_assignment_is_image {D T g r t : B}
    (hT : T=e.map (j D))
    (fixed : ∀ i, S i (omega S N) → e.map (j i)=i)
    (graph : ∀ x, S x D → ∀ y, Edge S N g x y ↔ y=e.map (j x))
    (hm : Matching S N D T g r t)
    (hR : FunctionCode R M (j r) (omega R M) (j D))
    (hTg : FunctionCode S N t (omega S N) T) : e.map (j r)=t := by
  have hr0 := function_end_image R S M N e hR
  have hr : FunctionCode S N (e.map (j r)) (omega S N) T := by
    rw [hT,← hω]
    exact hr0
  apply function_ext S N hr hTg
  intro i y hi hy
  obtain ⟨x,hx,z,hz,he,hEt,hg⟩ := hm i hi
  have hzEq := (graph x hx z).1 hg
  have hh : Edge S N (e.map (j r)) i z := by
    rw [← fixed i hi, hzEq]
    exact (e.edge_iff R S M N _ _ _).2 ((edge_elem_iff R S M N j elem r i x).2 he)
  exact ⟨fun h => (hr.single i y z h hh).symm ▸ hEt,
    fun h => (hTg.single i y z h hEt).symm ▸ hh⟩

include elem hω in
/-- Transfer exact Tarski truth across the elementary lift on all matched
assignments on the common internal codebook. Only the target subpool
coming from the literal end model is used; no closure of the target
under arbitrary ω-sequences is assumed. -/
theorem positive_rank_compare {D T g E₀ L₀ P₀ V E₁ L₁ P₁ W K HF Syn H : B}
    {τ Decl : Fin 5 → B}
    (hT : T=e.map (j D)) (jω : j (omega S N)=omega R M)
    (fixedNat : ∀ i, S i (omega S N) → e.map (j i)=i)
    (fixedCodes : ∀ i, S i Syn → e.map (j i)=i)
    (declFix : ∀ i, e.map (j (Decl i))=Decl i)
    (hist : LiteralHistory S N (omega S N) H) (hH : Edge S N H (omega S N) HF)
    (bound : sub S Syn HF) (shape : ∀ a, S a Syn → Cases S N Syn a τ Decl)
    (graph : ∀ x, S x D → ∀ y, Edge S N g x y ↔ y=e.map (j x))
    (sourceBook : realize S (TarskiAssignment.assignmentBookAt (0 : Fin 6) 1 2 3 4 5)
      ![omega S N,D,zero S N,E₀,L₀,P₀])
    (targetBook : Assignment S N T E₁ L₁ P₁)
    (sourceRules : Rules S N ![D,E₀,L₀,P₀,V,Decl 0,Decl 1,Decl 2,Decl 3,Decl 4])
    (targetRules : Rules S N ![T,E₁,L₁,P₁,W,Decl 0,Decl 1,Decl 2,Decl 3,Decl 4])
    (sourceMarks : ∀ f r, Edge S N V f r → S f Syn)
    (targetMarks : ∀ f r, Edge S N W f r → S f Syn)
    (corr : ∀ r t, Edge S N K r t → S r E₀ ∧ S t E₁ ∧ Matching S N D T g r t) :
    realize S TarskiCertificate.compare ![V,W,K] := by
  have jzero : j (zero S N)=zero R M :=
    (PortableMeasure.realize_empty_model R M 0 (j ∘ (![zero S N] : Fin 1 → B))).1
      ((elem (CriticalSentenceParts.emptyAt 0) ![zero S N]).2
        ((PortableMeasure.realize_empty_model S N 0 ![zero S N]).2 rfl))
  have lowerBook := (elem (TarskiAssignment.assignmentBookAt (0 : Fin 6) 1 2 3 4 5) _).2 sourceBook
  have lb := assignment_of_realize R M 0 1 2 3 4 5
    (j ∘ (![omega S N,D,zero S N,E₀,L₀,P₀] : Fin 6 → B)) jω jzero lowerBook
  have lowerRules := (realize_tarski R M _).1 ((elem TarskiCertificate.tarski
    (![D,E₀,L₀,P₀,V,Decl 0,Decl 1,Decl 2,Decl 3,Decl 4] : Fin 10 → B)).2
    ((realize_tarski S N _).2 sourceRules))
  have er := rules_end_image R S M N e lowerRules
  have hParams :
      e.map ∘ (j ∘ (![D,E₀,L₀,P₀,V,Decl 0,Decl 1,Decl 2,Decl 3,Decl 4] : Fin 10 → B)) =
        ![T,e.map (j E₀),e.map (j L₀),e.map (j P₀),e.map (j V),Decl 0,Decl 1,Decl 2,Decl 3,Decl 4] := by
    funext i
    fin_cases i
    · exact hT.symm
    · rfl
    · rfl
    · rfl
    · rfl
    · exact declFix 0
    · exact declFix 1
    · exact declFix 2
    · exact declFix 3
    · exact declFix 4
  rw [hParams] at er
  have tb : Assignment S N (e.map (j D)) E₁ L₁ P₁ := hT ▸ targetBook
  have outerAgrees := native_agreement_on_subpool S N hist hH bound shape
    (assignments_end_subpool R S M N e hω lb tb)
    (assignment_lookups_end_agree R S M N e hω lb tb)
    (hT.symm ▸ assignment_pushes_end_agree R S M N e hω lb tb)
    er targetRules
  apply (realize_native_compare (R:=S) (M:=N) _ _ _).2
  intro f r t hc
  obtain ⟨hr,ht,hm⟩ := corr r t hc
  have hrJ := (mem_map S R j elem r E₀).2 hr
  have htEq := matched_assignment_is_image R S M N e j elem hω hT fixedNat graph hm
    ((lb.pool _).1 hrJ) ((targetBook.pool _).1 ht)
  have transfer (hf : S f Syn) :
      Edge S N V f r ↔ Edge S N W f t := by
    have hh : Edge S N V f r ↔ Edge S N (e.map (j V)) f t := by
      have hpair := (e.edge_iff R S M N (j V) (j f) (j r)).trans
        (edge_elem_iff R S M N j elem V f r)
      change Edge S N V f r ↔ S (pair S N f t) (e.map (j V))
      simpa only [fixedCodes f hf,htEq] using hpair.symm
    exact hh.trans (outerAgrees f hf t (htEq ▸ (e.mem_iff _ _).2 hrJ))
  exact ⟨fun h => (transfer (sourceMarks f r h)).1 h,
    fun h => (transfer (targetMarks f t h)).2 h⟩

end KaragilaYuan.SyntacticForcingModel.InternalZF.NativeTarski
