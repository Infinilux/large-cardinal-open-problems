import KYOriginal33TarskiFixedBook
import KYSyntacticCumulativeHierarchy
import KYOriginal31HFFixedLevels

namespace KaragilaYuan.SyntacticForcingModel.InternalZF.NativeTarski

open KYGroundModel GroundHS ZFSyntax InternalSeed InternalLos InternalOmega GroundOrbit
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 1500000
universe u v
variable {A : Type u} {B : Type v} (R : A → A → Prop) (S : B → B → Prop)
variable (M : WModelOfZF R) (N : WModelOfZF S) (e : EndExtension R S)
variable (j : B → A) (elem : Elementary S R j)

theorem literal_hierarchy_of_actual_stage (θ H : B) (h : HierarchyStage S N θ H) :
    realize S (TarskiSyntax.hierarchyValueAt (0 : Fin 2) 1) ![θ,H] := by
  obtain ⟨F,⟨C,hB⟩,hH⟩ := h
  refine ⟨F,?_,(realize_pairMemAt_any S N 0 1 2 (extend F ![θ,H])).2 hH⟩
  simp only [InternalHierarchy.hierarchyAt,InternalHierarchy.throughAt,
    InternalHierarchy.subsetAt,Axioms.realize_all,Axioms.realize_imp,
    Axioms.realize_equiv,Axioms.realize_disj,realize,realize_pairAt_any S N,
    realize_pairMemAt_any S N]
  change (∀ a, S a θ ∨ a=θ → ∃ y, Edge S N F a y) ∧
    (∀ p, S p F → ∃ a y, (S a θ ∨ a=θ) ∧ p=pair S N a y) ∧
    (∀ a y, Edge S N F a y → ∀ x, S x y ↔ ∃ b v, S b a ∧ Edge S N F b v ∧ sub S x v)
  refine ⟨?_,?_,?_⟩
  · intro a ha
    obtain ⟨y,_,he⟩ := hB.fn.total a ((mem_succ S N θ a).2 (ha.elim Or.inr Or.inl))
    exact ⟨y,he⟩
  · intro p hp
    obtain ⟨a,y,ha,_,he⟩ := hB.fn.entries p hp
    exact ⟨a,y,((mem_succ S N θ a).1 ha).elim Or.inr Or.inl,he⟩
  · intro a y he
    obtain ⟨a',y',ha,hy,ep⟩ := hB.fn.entries (pair S N a y) he
    obtain ⟨rfl,rfl⟩ := pair_inj S N ep
    obtain ⟨G,hG,hRec⟩ := hB.steps a y ha hy he
    intro x
    rw [(historyStep_hierarchy S N a G y).1 hRec x]
    constructor
    · rintro ⟨b,v,hb,hev,hsv⟩
      exact ⟨b,v,hb,((restrictOrderGraph_edge S N hG b v).1 hev).2,hsv⟩
    · rintro ⟨b,v,hb,hev,hsv⟩
      exact ⟨b,v,hb,(restrictOrderGraph_edge S N hG b v).2 ⟨hb,hev⟩,hsv⟩


theorem pull_realize {m n} (φ : Formula m) (ι : Fin m → Fin n) (ρ : Fin n → B)
    (v : Fin m → B) (he : ρ ∘ ι=v) (h : realize S φ v) :
    realize S (relabel ι φ) ρ :=
  (realize_relabel S ι φ ρ).2 (he.symm ▸ h)

structure NativeBodyData {n} (Ω D T g : Fin n) (ρ : Fin n → B) where
  HF : B
  Syn : B
  Decl : Fin 5 → B
  E₀ : B
  L₀ : B
  P₀ : B
  V : B
  E₁ : B
  L₁ : B
  P₁ : B
  W : B
  K : B
  hΩ : ρ Ω=omega S N
  gc : FunctionCode S N (ρ g) (ρ D) (ρ T)
  litH : realize S (TarskiSyntax.hierarchyValueAt (0 : Fin 2) 1) ![omega S N,HF]
  hSyn : realize S (TarskiSyntax.syntaxNodesAt (0 : Fin 8) 1 2 (fun i => ⟨i.val+3,by omega⟩))
      ![omega S N,HF,Syn,numeral S N 0,numeral S N 1,numeral S N 2,numeral S N 3,numeral S N 4]
  hDecl : realize S (TarskiSyntax.declarationBookAt (0 : Fin 12) 1
      (fun i => ⟨i.val+2,by omega⟩) (fun i => ⟨i.val+7,by omega⟩))
      ![omega S N,Syn,numeral S N 0,numeral S N 1,numeral S N 2,numeral S N 3,numeral S N 4,
        Decl 0,Decl 1,Decl 2,Decl 3,Decl 4]
  hSource : realize S (TarskiAssignment.assignmentBookAt (0 : Fin 6) 1 2 3 4 5)
      ![omega S N,ρ D,zero S N,E₀,L₀,P₀]
  hTarget : realize S (TarskiAssignment.assignmentBookAt (0 : Fin 6) 1 2 3 4 5)
      ![omega S N,ρ T,zero S N,E₁,L₁,P₁]
  hV : realize S TarskiCertificate.tarski ![ρ D,E₀,L₀,P₀,V,Decl 0,Decl 1,Decl 2,Decl 3,Decl 4]
  hW : realize S TarskiCertificate.tarski ![ρ T,E₁,L₁,P₁,W,Decl 0,Decl 1,Decl 2,Decl 3,Decl 4]
  hVm : realize S (TarskiElementarity.markedAt (0 : Fin 3) 1 2) ![V,Syn,E₀]
  hWm : realize S (TarskiElementarity.markedAt (0 : Fin 3) 1 2) ![W,Syn,E₁]
  hK : realize S (TarskiCorrelation.correlationAt (0 : Fin 7) 1 2 3 4 5 6)
      ![K,omega S N,ρ D,ρ T,E₀,E₁,ρ g]
  hAgree : realize S TarskiCertificate.compare ![V,W,K]


include elem in
theorem owned_rank_has_literal_body_data {n} (Ω D T g : Fin n) (ρ : Fin n → B)
    {κ : B} (hκ : CodedOrdinal S κ) (hωκ : S (omega S N) κ) (hΩ : ρ Ω=omega S N)
    (sameOmega : e.map (omega R M)=omega S N)
    (critFixed : ∀ x, S x κ → e.map (j x)=x)
    (images : ∀ D₀ : B, ∃ G, ∀ a b, InternalSeed.Edge S N G a b ↔ S a D₀ ∧ b=e.map (j a))
    (hT : ρ T=e.map (j (ρ D))) (gc : FunctionCode S N (ρ g) (ρ D) (ρ T))
    (graph : ∀ x, S x (ρ D) → ∀ y, InternalSeed.Edge S N (ρ g) x y ↔ y=e.map (j x)) :
    Nonempty (NativeBodyData S N Ω D T g ρ) := by
  let ω := omega S N
  let z := zero S N
  let τ : Fin 5 → B := fun i => numeral S N i.val
  have hω : j ω=omega R M :=
    (realize_omegaAt_internal R M 0 (j ∘ (![ω] : Fin 1 → B))).1
      ((elem (CriticalSentenceParts.omegaAt 0) ![ω]).2
        ((realize_omegaAt_internal S N 0 ![ω]).2 rfl))
  have hImageω : e.map (j ω)=ω := (congrArg e.map hω).trans sameOmega
  have fixNat (x : B) (hx : S x ω) : e.map (j x)=x := critFixed x (hκ.1 x ω hx hωκ)
  obtain ⟨HF,hHF⟩ := hierarchy_stage_exists S N (coded_omega S N)
  obtain ⟨hImageHF,fixHF⟩ := owned_lift_fixes_HF_structure S N R M e j elem hκ hωκ hHF critFixed hImageω images
  have tagFixed (i : Fin 5) : e.map (j (τ i))=τ i := fixNat (τ i) (numeral_mem_omega S N i.val)
  have litH := literal_hierarchy_of_actual_stage S N ω HF hHF
  obtain ⟨H,hHist,hH⟩ := hierarchy_value_of_realize S N 0 1 ![ω,HF] litH
  obtain ⟨Syn,hSyn⟩ := exists_syntax_nodes S N ω HF τ
  obtain ⟨Decl,hDecl⟩ := exists_realize_declaration_book S N ω Syn τ
  let tags : Fin 5 → Fin 13 := fun i => ⟨i.val+3,by omega⟩
  let decls : Fin 5 → Fin 13 := fun i => ⟨i.val+8,by omega⟩
  let bk : Fin 13 → B := ![ω,HF,Syn,τ 0,τ 1,τ 2,τ 3,τ 4,Decl 0,Decl 1,Decl 2,Decl 3,Decl 4]
  have htags : realize S (TarskiSyntax.tagsAt tags) bk := by
    simp only [TarskiSyntax.tagsAt,realize,PortableMeasure.realize_empty_model S N,realize_native_succAt S N]
    exact ⟨rfl,rfl,rfl,rfl,rfl⟩
  have rawH : realize S (TarskiSyntax.hierarchyValueAt 0 1) bk := by
    exact pull_realize S _ (![0,1] : Fin 2 → Fin 13) bk _ (by funext i; fin_cases i <;> rfl) litH
  have rawSyn : realize S (TarskiSyntax.syntaxNodesAt 0 1 2 tags) bk := by
    exact pull_realize S _ (![0,1,2,3,4,5,6,7] : Fin 8 → Fin 13) bk _
      (by funext i; fin_cases i <;> rfl) hSyn
  have rawDecl : realize S (TarskiSyntax.declarationBookAt 0 2 tags decls) bk := by
    exact pull_realize S _ (![0,2,3,4,5,6,7,8,9,10,11,12] : Fin 12 → Fin 13) bk _
      (by funext i; fin_cases i <;> rfl) hDecl
  have htBook (i : Fin 5) : e.map (j (bk (tags i)))=bk (tags i) := by
    fin_cases i
    · exact tagFixed 0
    · exact tagFixed 1
    · exact tagFixed 2
    · exact tagFixed 3
    · exact tagFixed 4
  have hImageSyn : e.map (j Syn)=Syn := syntax_set_fixed R S M N e j elem 0 1 2 tags bk rfl hω sameOmega hHist hH
    hImageHF fixHF htBook rawSyn
  have dfixed' := declaration_sets_fixed R S M N e j elem 0 2 tags decls bk rawDecl hImageω hImageSyn htBook
  have dfixed (i : Fin 5) : e.map (j (Decl i))=Decl i := by
    fin_cases i
    · exact dfixed' 0
    · exact dfixed' 1
    · exact dfixed' 2
    · exact dfixed' 3
    · exact dfixed' 4
  have hsShape := shape_of_raw_books S N 0 1 2 tags decls bk rfl rawH rawSyn rawDecl
  obtain ⟨E₀,L₀,P₀,hSource⟩ := exists_realize_assignment S N ω (ρ D) z
  obtain ⟨E₁,L₁,P₁,hTarget⟩ := exists_realize_assignment S N ω (ρ T) z
  obtain ⟨V,hV,hVm⟩ := exists_truth_for_raw_books S N 0 1 2 tags decls bk rfl htags rawH rawSyn rawDecl
    (ρ D) E₀ L₀ P₀
  obtain ⟨W,hW,hWm⟩ := exists_truth_for_raw_books S N 0 1 2 tags decls bk rfl htags rawH rawSyn rawDecl
    (ρ T) E₁ L₁ P₁
  obtain ⟨K,hK⟩ := exists_realize_correlation S N ω (ρ D) (ρ T) E₀ E₁ (ρ g)
  have extract_mark (X Env₀ : B) (hx : realize S (TarskiElementarity.markedAt (0 : Fin 3) 1 2) ![X,Syn,Env₀])
      (f r : B) (he : Edge S N X f r) : S f Syn := by
    simp only [TarskiElementarity.markedAt,UltrapowerSentence.boundedEx,UltrapowerSentence.boundedAll,
      Axioms.realize_all,Axioms.realize_imp,realize,realize_pairAt_any S N] at hx
    obtain ⟨f',hf,r',_,hep⟩ := hx (pair S N f r) he
    exact (pair_inj S N hep).1.symm ▸ hf
  have hAgree := positive_rank_compare R S M N e j elem sameOmega hT hω fixNat
    (fun x hx => fixHF x (hsShape.1 x hx)) dfixed hHist hH hsShape.1 hsShape.2 graph
    hSource (assignment_of_realize S N 0 1 2 3 4 5 ![ω,ρ T,z,E₁,L₁,P₁] rfl rfl hTarget)
    ((realize_tarski S N _).1 hV) ((realize_tarski S N _).1 hW)
    (extract_mark V E₀ hVm) (extract_mark W E₁ hWm)
    (fun _ _ he => correlation_reads_matching S N 0 1 2 3 4 5 6 ![K,ω,ρ D,ρ T,E₀,E₁,ρ g] rfl hK he)
  exact ⟨⟨HF,Syn,Decl,E₀,L₀,P₀,V,E₁,L₁,P₁,W,K,hΩ,gc,
    litH,hSyn,hDecl,hSource,hTarget,hV,hW,hVm,hWm,hK,hAgree⟩⟩

#print axioms owned_rank_has_literal_body_data
end KaragilaYuan.SyntacticForcingModel.InternalZF.NativeTarski
