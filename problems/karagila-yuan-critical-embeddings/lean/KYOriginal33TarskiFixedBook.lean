import KYOriginal33TarskiFixedSyntax

namespace KaragilaYuan.SyntacticForcingModel.InternalZF.NativeTarski

open KYGroundModel GroundHS ZFSyntax InternalSeed InternalLos InternalOmega
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 900000
universe u v
variable {A : Type u} {B : Type v} (R : A → A → Prop) (S : B → B → Prop)
variable (M : WModelOfZF R) (N : WModelOfZF S) (e : EndExtension R S)
variable (j : B → A) (elem : Elementary S R j)

include elem M N in
theorem syntax_set_fixed {n} (Ω HF Syn : Fin n) (τ : Fin 5 → Fin n) (ρ : Fin n → B)
    (hΩ : ρ Ω=omega S N) (jΩ : j (omega S N)=omega R M)
    (hω : e.map (omega R M)=omega S N)
    {H : B} (hist : LiteralHistory S N (omega S N) H) (hHist : Edge S N H (omega S N) (ρ HF))
    (hHF : e.map (j (ρ HF))=ρ HF) (fixed : ∀ x, S x (ρ HF) → e.map (j x)=x)
    (hτ : ∀ i, e.map (j (ρ (τ i)))=ρ (τ i))
    (nodes : realize S (TarskiSyntax.syntaxNodesAt Ω HF Syn τ) ρ) :
    e.map (j (ρ Syn))=ρ Syn := by
  have outer := syntaxNodes_of_realize S N Ω HF Syn τ ρ nodes
  have inner := syntaxNodes_of_realize R M Ω HF Syn τ (j ∘ ρ)
    ((elem (TarskiSyntax.syntaxNodesAt Ω HF Syn τ) ρ).2 nodes)
  have tEq : e.map ∘ ((j ∘ ρ) ∘ τ) = ρ ∘ τ := funext hτ
  have innerΩ : (j ∘ ρ) Ω = omega R M := (congrArg j hΩ).trans jΩ
  rw [hΩ] at outer
  rw [innerΩ] at inner
  apply ext S N
  intro f
  constructor
  · intro hf
    obtain ⟨a,ha,haf⟩ := e.lift_member _ _ hf
    obtain ⟨haHF,hval⟩ := (inner a).1 ha
    have hfHF : S f (ρ HF) := hHF ▸ haf ▸ (e.mem_iff _ _).2 haHF
    have jfa : j f=a := e.map.injective ((fixed f hfHF).trans haf.symm)
    rw [← jfa] at hval
    have he := (valid_book_end_iff R S M N e j hω hist hHist fixed hfHF).2 hval
    rw [tEq] at he
    exact (outer f).2 ⟨hfHF,he⟩
  · intro hf
    obtain ⟨hfHF,hval⟩ := (outer f).1 hf
    rw [← tEq] at hval
    have he := (valid_book_end_iff R S M N e j hω hist hHist fixed hfHF).1 hval
    exact (fixed f hfHF) ▸ (e.mem_iff _ _).2
      ((inner (j f)).2 ⟨(mem_map S R j elem f (ρ HF)).2 hfHF,he⟩)

theorem unary_table_exact {n} (D X Y t : Fin n) (ρ : Fin n → A)
    (h : realize R (TarskiSyntax.unaryTableAt D X Y t) ρ) :
    ∀ p, R p (ρ D) ↔ ∃ f x, R f (ρ X) ∧ R x (ρ Y) ∧
      p=pair R M f x ∧ f=pair R M (ρ t) x := by
  simp only [TarskiSyntax.unaryTableAt,Axioms.realize_all,Axioms.realize_equiv,realize,
    realize_native_unary_declaration R M] at h
  exact h

theorem binary_table_exact {n} (D X Y t : Fin n) (ρ : Fin n → A)
    (h : realize R (TarskiSyntax.binaryTableAt D X Y t) ρ) :
    ∀ p, R p (ρ D) ↔ ∃ f x y, R f (ρ X) ∧ R x (ρ Y) ∧ R y (ρ Y) ∧
      p=pair R M f (pair R M x y) ∧ f=pair R M (ρ t) (pair R M x y) := by
  simp only [TarskiSyntax.binaryTableAt,Axioms.realize_all,Axioms.realize_equiv,realize,
    realize_native_binary_declaration R M] at h
  exact h

include elem M N in
theorem unary_table_fixed {n} (D X Y t : Fin n) (ρ : Fin n → B)
    (h : realize S (TarskiSyntax.unaryTableAt D X Y t) ρ)
    (hX : e.map (j (ρ X))=ρ X) (hY : e.map (j (ρ Y))=ρ Y) (ht : e.map (j (ρ t))=ρ t) :
    e.map (j (ρ D))=ρ D := by
  have outer := unary_table_exact S N D X Y t ρ h
  have inner := unary_table_exact R M D X Y t (j ∘ ρ) ((elem _ _).2 h)
  apply ext S N
  intro p
  constructor
  · intro hp
    obtain ⟨q,hq,rfl⟩ := e.lift_member _ _ hp
    obtain ⟨f,x,hf,hx,rfl,he⟩ := (inner q).1 hq
    exact (outer _).2 ⟨e.map f,e.map x,hX ▸ (e.mem_iff _ _).2 hf,
      hY ▸ (e.mem_iff _ _).2 hx,e.pair_map R S M N _ _,
      by simpa only [e.pair_map R S M N,Function.comp_apply,ht] using congrArg e.map he⟩
  · intro hp
    obtain ⟨f,x,hf,hx,rfl,he⟩ := (outer p).1 hp
    obtain ⟨f',hf',rfl⟩ := e.lift_member _ _ (hX.symm ▸ hf)
    obtain ⟨x',hx',rfl⟩ := e.lift_member _ _ (hY.symm ▸ hx)
    rw [← e.pair_map R S M N,e.mem_iff]
    refine (inner _).2 ⟨f',x',hf',hx',rfl,e.map.injective ?_⟩
    simpa only [Function.comp_apply,e.pair_map R S M N,ht] using he

include elem M N in
theorem binary_table_fixed {n} (D X Y t : Fin n) (ρ : Fin n → B)
    (h : realize S (TarskiSyntax.binaryTableAt D X Y t) ρ)
    (hX : e.map (j (ρ X))=ρ X) (hY : e.map (j (ρ Y))=ρ Y) (ht : e.map (j (ρ t))=ρ t) :
    e.map (j (ρ D))=ρ D := by
  have outer := binary_table_exact S N D X Y t ρ h
  have inner := binary_table_exact R M D X Y t (j ∘ ρ) ((elem _ _).2 h)
  apply ext S N
  intro p
  constructor
  · intro hp
    obtain ⟨q,hq,rfl⟩ := e.lift_member _ _ hp
    obtain ⟨f,x,y,hf,hx,hy,rfl,he⟩ := (inner q).1 hq
    exact (outer _).2 ⟨e.map f,e.map x,e.map y,hX ▸ (e.mem_iff _ _).2 hf,
      hY ▸ (e.mem_iff _ _).2 hx,hY ▸ (e.mem_iff _ _).2 hy,by simp only [e.pair_map R S M N],
      by simpa only [e.pair_map R S M N,Function.comp_apply,ht] using congrArg e.map he⟩
  · intro hp
    obtain ⟨f,x,y,hf,hx,hy,rfl,he⟩ := (outer p).1 hp
    obtain ⟨f',hf',rfl⟩ := e.lift_member _ _ (hX.symm ▸ hf)
    obtain ⟨x',hx',rfl⟩ := e.lift_member _ _ (hY.symm ▸ hx)
    obtain ⟨y',hy',rfl⟩ := e.lift_member _ _ (hY.symm ▸ hy)
    rw [← e.pair_map R S M N,← e.pair_map R S M N,e.mem_iff]
    refine (inner _).2 ⟨f',x',y',hf',hx',hy',rfl,e.map.injective ?_⟩
    simpa only [Function.comp_apply,e.pair_map R S M N,ht] using he

include elem M N in
theorem declaration_sets_fixed {n} (Ω Syn : Fin n) (τ C : Fin 5 → Fin n) (ρ : Fin n → B)
    (h : realize S (TarskiSyntax.declarationBookAt Ω Syn τ C) ρ)
    (hΩ : e.map (j (ρ Ω))=ρ Ω) (hs : e.map (j (ρ Syn))=ρ Syn)
    (ht : ∀ i, e.map (j (ρ (τ i)))=ρ (τ i)) :
    ∀ i, e.map (j (ρ (C i)))=ρ (C i) := by
  rcases h with ⟨eq,mem,neg,conj,ex⟩
  intro i
  fin_cases i
  · exact binary_table_fixed R S M N e j elem _ _ _ _ ρ eq hs hΩ (ht 0)
  · exact binary_table_fixed R S M N e j elem _ _ _ _ ρ mem hs hΩ (ht 1)
  · exact unary_table_fixed R S M N e j elem _ _ _ _ ρ neg hs hs (ht 2)
  · exact binary_table_fixed R S M N e j elem _ _ _ _ ρ conj hs hs (ht 3)
  · exact unary_table_fixed R S M N e j elem _ _ _ _ ρ ex hs hs (ht 4)

end KaragilaYuan.SyntacticForcingModel.InternalZF.NativeTarski
