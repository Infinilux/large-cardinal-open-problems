import KYOriginal33TarskiPositiveData

namespace KaragilaYuan.SyntacticForcingModel.InternalZF.NativeTarski

open KYGroundModel GroundHS ZFSyntax InternalSeed InternalLos InternalOmega GroundOrbit TargetBlock
open TarskiElementarity (elementarityBlock elementaryBodyAt elementaryAt paramsAt markedAt tagPositions declarationPositions)
open TarskiSyntax (syntaxBookAt hierarchyValueAt tagsAt syntaxNodesAt declarationBookAt)
open TarskiAssignment (assignmentBookAt)
open TarskiCorrelation (correlationAt)
open TarskiCertificate (tarski compare)
open CriticalSentenceParts (omegaAt arrowAt)
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 350000
universe u v
variable {A : Type u} {B : Type v} (R : A → A → Prop) (S : B → B → Prop)
variable (M : WModelOfZF R) (N : WModelOfZF S) (e : EndExtension R S)
variable (j : B → A) (elem : Elementary S R j)

private theorem body_of_components {n} (Ω D T g HF Syn : Fin n) (τ Q : Fin 5 → Fin n)
    (E L P V F J U W C : Fin n) (δ : Fin n → B)
    (hG : realize S (arrowAt g D T) δ)
    (ho : realize S (omegaAt Ω) δ)
    (ht : realize S (tagsAt τ) δ)
    (hH : realize S (hierarchyValueAt Ω HF) δ)
    (hs : realize S (syntaxNodesAt Ω HF Syn τ) δ)
    (hQ : realize S (declarationBookAt Ω Syn τ Q) δ)
    (hS : realize S (assignmentBookAt Ω D (τ 0) E L P) δ)
    (hT : realize S (assignmentBookAt Ω T (τ 0) F J U) δ)
    (hV : realize S (relabel (paramsAt D E L P V Q) tarski) δ)
    (hW : realize S (relabel (paramsAt T F J U W Q) tarski) δ)
    (hmV : realize S (markedAt V Syn E) δ)
    (hmW : realize S (markedAt W Syn F) δ)
    (hC : realize S (correlationAt C Ω D T E F g) δ)
    (hA : realize S (relabel ![V,W,C] TarskiCertificate.compare) δ) :
    realize S (elementaryBodyAt Ω D T g HF Syn τ Q E L P V F J U W C) δ := by
  unfold elementaryBodyAt syntaxBookAt
  exact ⟨hG,⟨ho,ht,hH,hs⟩,hQ,hS,hT,hV,hW,hmV,hmW,hC,hA⟩

private theorem reembed_hierarchy {n} (a b : Fin n) (δ : Fin n → B)
    (h : realize S (hierarchyValueAt (0 : Fin 2) 1) ![δ a,δ b]) :
    realize S (hierarchyValueAt a b) δ :=
  pull_realize S (hierarchyValueAt (0 : Fin 2) 1) ![a,b] δ _
    (by funext i; fin_cases i <;> rfl) h

private theorem reembed_syntax_nodes {n} (a b c : Fin n) (τ : Fin 5 → Fin n) (δ : Fin n → B)
    (h : realize S (syntaxNodesAt (0 : Fin 8) 1 2 (fun i => ⟨i.val+3,by omega⟩))
      ![δ a,δ b,δ c,δ (τ 0),δ (τ 1),δ (τ 2),δ (τ 3),δ (τ 4)]) :
    realize S (syntaxNodesAt a b c τ) δ := by
  have hm : (fun i : Fin 5 => (![a,b,c,τ 0,τ 1,τ 2,τ 3,τ 4] : Fin 8 → Fin n)
      ⟨i.val+3,by omega⟩) = τ := by funext i; fin_cases i <;> rfl
  rw [← hm]
  exact pull_realize S _ (![a,b,c,τ 0,τ 1,τ 2,τ 3,τ 4] : Fin 8 → Fin n) δ _
    (by funext i; fin_cases i <;> rfl) h

private theorem reembed_declarations {n} (a b : Fin n) (τ Q : Fin 5 → Fin n) (δ : Fin n → B)
    (h : realize S (declarationBookAt (0 : Fin 12) 1 (fun i => ⟨i.val+2,by omega⟩)
      (fun i => ⟨i.val+7,by omega⟩))
       ![δ a,δ b,δ (τ 0),δ (τ 1),δ (τ 2),δ (τ 3),δ (τ 4),δ (Q 0),δ (Q 1),δ (Q 2),δ (Q 3),δ (Q 4)]) :
    realize S (declarationBookAt a b τ Q) δ := by
  let f : Fin 12 → Fin n := ![a,b,τ 0,τ 1,τ 2,τ 3,τ 4,Q 0,Q 1,Q 2,Q 3,Q 4]
  have ht : (fun i : Fin 5 => f ⟨i.val+2,by omega⟩) = τ := by funext i; fin_cases i <;> rfl
  have hq : (fun i : Fin 5 => f ⟨i.val+7,by omega⟩) = Q := by funext i; fin_cases i <;> rfl
  rw [← ht,← hq]
  exact pull_realize S _ f δ _ (by funext i; fin_cases i <;> rfl) h

private theorem reembed_assignment {n} (a d z E L P : Fin n) (δ : Fin n → B)
    (h : realize S (assignmentBookAt (0 : Fin 6) 1 2 3 4 5) ![δ a,δ d,δ z,δ E,δ L,δ P]) :
    realize S (assignmentBookAt a d z E L P) δ :=
  pull_realize S (assignmentBookAt (0 : Fin 6) 1 2 3 4 5) ![a,d,z,E,L,P] δ _
    (by funext i; fin_cases i <;> rfl) h

private theorem reembed_marked {n} (a b c : Fin n) (δ : Fin n → B)
    (h : realize S (markedAt (0 : Fin 3) 1 2) ![δ a,δ b,δ c]) :
    realize S (markedAt a b c) δ :=
  pull_realize S (markedAt (0 : Fin 3) 1 2) ![a,b,c] δ _
    (by funext i; fin_cases i <;> rfl) h

private theorem reembed_correlation {n} (C a d t E F g : Fin n) (δ : Fin n → B)
    (h : realize S (correlationAt (0 : Fin 7) 1 2 3 4 5 6)
      ![δ C,δ a,δ d,δ t,δ E,δ F,δ g]) :
    realize S (correlationAt C a d t E F g) δ :=
  pull_realize S (correlationAt (0 : Fin 7) 1 2 3 4 5 6) ![C,a,d,t,E,F,g] δ _
    (by funext i; fin_cases i <;> rfl) h

private theorem reembed_tarski {n} (d E L P V : Fin n) (Q : Fin 5 → Fin n) (δ : Fin n → B)
    (h : realize S tarski ![δ d,δ E,δ L,δ P,δ V,δ (Q 0),δ (Q 1),δ (Q 2),δ (Q 3),δ (Q 4)]) :
    realize S (relabel (paramsAt d E L P V Q) tarski) δ :=
  pull_realize S tarski (paramsAt d E L P V Q) δ _ (by funext i; fin_cases i <;> rfl) h

private theorem reembed_compare {n} (V W C : Fin n) (δ : Fin n → B)
    (h : realize S TarskiCertificate.compare ![δ V,δ W,δ C]) :
    realize S (relabel ![V,W,C] TarskiCertificate.compare) δ :=
  pull_realize S TarskiCertificate.compare ![V,W,C] δ _ (by funext i; fin_cases i <;> rfl) h

theorem NativeBodyData.realizes {n} (Ω D T g : Fin n) (ρ : Fin n → B)
    (X : NativeBodyData S N Ω D T g ρ) :
    realize S (elementaryAt Ω D T g) ρ := by
  let ν : Fin 21 → B :=
    ![X.HF,X.Syn,numeral S N 0,numeral S N 1,numeral S N 2,numeral S N 3,numeral S N 4,
      X.Decl 0,X.Decl 1,X.Decl 2,X.Decl 3,X.Decl 4,X.E₀,X.L₀,X.P₀,X.V,X.E₁,X.L₁,X.P₁,X.W,X.K]
  let δ := appendEnv 21 ν ρ
  let a := oldSlot 21 Ω
  let d := oldSlot 21 D
  let t := oldSlot 21 T
  let g' := oldSlot 21 g
  let w (i : Fin 21) : Fin (n+21) := newSlot i
  let τ := w ∘ tagPositions
  let Q := w ∘ declarationPositions
  have h₀ (i : Fin 21) : δ (w i)=ν i := appendEnv_new ν ρ i
  have oa : δ a=omega S N := (appendEnv_old ν ρ Ω).trans X.hΩ
  have od : δ d=ρ D := appendEnv_old ν ρ D
  have ot : δ t=ρ T := appendEnv_old ν ρ T
  have og : δ g'=ρ g := appendEnv_old ν ρ g
  have hτ (i : Fin 5) : δ (τ i)=numeral S N i.val := by
    change δ (w (tagPositions i))=_
    rw [h₀]
    fin_cases i <;> rfl
  have hQ (i : Fin 5) : δ (Q i)=X.Decl i := by
    change δ (w (declarationPositions i))=_
    rw [h₀]
    fin_cases i <;> rfl
  have harrow : realize S (arrowAt g' d t) δ := (realize_arrowAt_any S N _ _ _ _).2 (by
    rw [og,od,ot]; exact X.gc)
  have htags : realize S (tagsAt τ) δ := by
    simp only [tagsAt,realize,PortableMeasure.realize_empty_model S N,realize_native_succAt S N,hτ]
    exact ⟨rfl,rfl,rfl,rfl,rfl⟩
  have hf : realize S (hierarchyValueAt a (w 0)) δ := reembed_hierarchy S a (w 0) δ (by
    rw [oa,h₀]; exact X.litH)
  have hs : realize S (syntaxNodesAt a (w 0) (w 1) τ) δ :=
    reembed_syntax_nodes S a (w 0) (w 1) τ δ (by
      simp only [oa,hτ,h₀]; exact X.hSyn)
  have hq : realize S (declarationBookAt a (w 1) τ Q) δ :=
    reembed_declarations S a (w 1) τ Q δ (by
      simp only [oa,hτ,hQ,h₀]; exact X.hDecl)
  have bs : realize S (assignmentBookAt a d (τ 0) (w 12) (w 13) (w 14)) δ :=
    reembed_assignment S a d (τ 0) (w 12) (w 13) (w 14) δ (by
      simp only [oa,od,hτ,h₀]; exact X.hSource)
  have bt : realize S (assignmentBookAt a t (τ 0) (w 16) (w 17) (w 18)) δ :=
    reembed_assignment S a t (τ 0) (w 16) (w 17) (w 18) δ (by
      simp only [oa,ot,hτ,h₀]; exact X.hTarget)
  have hv := reembed_tarski S d (w 12) (w 13) (w 14) (w 15) Q δ (by
    simp only [od,h₀,hQ]; exact X.hV)
  have hw := reembed_tarski S t (w 16) (w 17) (w 18) (w 19) Q δ (by
    simp only [ot,h₀,hQ]; exact X.hW)
  have hmV := reembed_marked S (w 15) (w 1) (w 12) δ (by
    simp only [h₀]; exact X.hVm)
  have hmW := reembed_marked S (w 19) (w 1) (w 16) δ (by
    simp only [h₀]; exact X.hWm)
  have hc := reembed_correlation S (w 20) a d t (w 12) (w 16) g' δ (by
    simp only [oa,od,ot,og,h₀]; exact X.hK)
  have ha := reembed_compare S (w 15) (w 19) (w 20) δ (by
    simp only [h₀]; exact X.hAgree)
  have hbody : realize S (elementaryBodyAt a d t g' (w 0) (w 1) τ Q
      (w 12) (w 13) (w 14) (w 15) (w 16) (w 17) (w 18) (w 19) (w 20)) δ :=
    body_of_components S _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ δ harrow
      ((realize_omegaAt_internal S N a δ).2 oa) htags hf hs hq bs bt hv hw hmV hmW hc ha
  exact (realize_native_existBlock S (k:=21) (elementarityBlock Ω D T g) ρ).2 ⟨ν,hbody⟩

include elem in
theorem owned_rank_has_literal_elementaryAt {n} (Ω D T g : Fin n) (ρ : Fin n → B)
    {κ : B} (hκ : CodedOrdinal S κ) (hωκ : S (omega S N) κ) (hΩ : ρ Ω=omega S N)
    (sameOmega : e.map (omega R M)=omega S N)
    (critFixed : ∀ x, S x κ → e.map (j x)=x)
    (images : ∀ D₀ : B, ∃ G, ∀ a b, InternalSeed.Edge S N G a b ↔ S a D₀ ∧ b=e.map (j a))
    (hT : ρ T=e.map (j (ρ D))) (gc : FunctionCode S N (ρ g) (ρ D) (ρ T))
    (graph : ∀ x, S x (ρ D) → ∀ y, InternalSeed.Edge S N (ρ g) x y ↔ y=e.map (j x)) :
    realize S (TarskiElementarity.elementaryAt Ω D T g) ρ := by
  obtain ⟨X⟩ := owned_rank_has_literal_body_data R S M N e j elem Ω D T g ρ hκ hωκ hΩ
    sameOmega critFixed images hT gc graph
  exact X.realizes S N Ω D T g ρ

#print axioms owned_rank_has_literal_elementaryAt
end KaragilaYuan.SyntacticForcingModel.InternalZF.NativeTarski
