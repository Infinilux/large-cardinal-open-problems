import KYOriginal33TarskiTruthSemantics

namespace KaragilaYuan.SyntacticForcingModel.InternalZF.NativeTarski

open KYGroundModel GroundHS ZFSyntax InternalSeed InternalLos InternalOmega
open TarskiCertificate (tarski)
open TarskiElementarity (markedAt)
open UltrapowerSentence (boundedEx boundedAll)
open scoped Classical
set_option Elab.async false
universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)

theorem numeral_mem_numeral {i j : ℕ} (h : i<j) : R (numeral R M i) (numeral R M j) := by
  induction j with
  | zero => exact (Nat.not_lt_zero i h).elim
  | succ j ih =>
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with hr|rfl
    · exact (mem_succ R M _ _).2 (.inr (ih hr))
    · exact (mem_succ R M _ _).2 (.inl rfl)

theorem numeral_injective : Function.Injective (numeral R M) := by
  intro i j h
  rcases lt_trichotomy i j with hij|hij|hji
  · exact (not_self R M _ (h ▸ numeral_mem_numeral R M hij)).elim
  · exact hij
  · exact (not_self R M _ (h ▸ numeral_mem_numeral R M hji)).elim

theorem native_unary_table_spec {n} (D S B t : Fin n) (ρ : Fin n → A)
    (h : realize R (TarskiSyntax.unaryTableAt D S B t) ρ) :
    ∀ f a, Edge R M (ρ D) f a → R f (ρ S) ∧ R a (ρ B) ∧ f=pair R M (ρ t) a := by
  simp only [TarskiSyntax.unaryTableAt,Axioms.realize_all,Axioms.realize_equiv,realize,
    realize_native_unary_declaration R M] at h
  intro f a he
  obtain ⟨f',a',hf,ha,hp,hc⟩ := (h (pair R M f a)).1 he
  obtain ⟨rfl,rfl⟩ := pair_inj R M hp
  exact ⟨hf,ha,hc⟩

theorem native_binary_table_spec {n} (D S B t : Fin n) (ρ : Fin n → A)
    (h : realize R (TarskiSyntax.binaryTableAt D S B t) ρ) :
    ∀ f a b, Triple R M (ρ D) f a b →
      R f (ρ S) ∧ R a (ρ B) ∧ R b (ρ B) ∧ f=pair R M (ρ t) (pair R M a b) := by
  simp only [TarskiSyntax.binaryTableAt,Axioms.realize_all,Axioms.realize_equiv,realize,
    realize_native_binary_declaration R M] at h
  intro f a b he
  obtain ⟨f',a',b',hf,ha,hb,hp,hc⟩ := (h (pair R M f (pair R M a b))).1 he
  obtain ⟨rfl,hs⟩ := pair_inj R M hp
  obtain ⟨rfl,rfl⟩ := pair_inj R M hs
  exact ⟨hf,ha,hb,hc⟩

theorem syntax_table_of_realize {n} (Ω S : Fin n) (τ B : Fin 5 → Fin n) (ρ : Fin n → A)
    (ht : ∀ i, ρ (τ i)=numeral R M i.val)
    (h : realize R (TarskiSyntax.declarationBookAt Ω S τ B) ρ) :
    SyntaxTable R M (ρ S) (ρ ∘ τ) (ρ ∘ B) := by
  rcases h with ⟨eq,mem,neg,conj,ex⟩
  refine ⟨?_,?_⟩
  · intro a b hab
    exact Fin.ext (numeral_injective R M ((ht a).symm.trans (hab.trans (ht b))))
  · intro f c hC
    cases c with
    | eq i j =>
      obtain ⟨hf,_,_,he⟩ := native_binary_table_spec R M _ _ _ _ ρ eq f i j hC
      exact ⟨hf,he,trivial⟩
    | mem i j =>
      obtain ⟨hf,_,_,he⟩ := native_binary_table_spec R M _ _ _ _ ρ mem f i j hC
      exact ⟨hf,he,trivial⟩
    | neg a =>
      obtain ⟨hf,ha,he⟩ := native_unary_table_spec R M _ _ _ _ ρ neg f a hC
      exact ⟨hf,he,ha⟩
    | conj a b =>
      obtain ⟨hf,ha,hb,he⟩ := native_binary_table_spec R M _ _ _ _ ρ conj f a b hC
      exact ⟨hf,he,ha,hb⟩
    | ex a =>
      obtain ⟨hf,ha,he⟩ := native_unary_table_spec R M _ _ _ _ ρ ex f a hC
      exact ⟨hf,he,ha⟩

theorem exists_truth_for_raw_books
    {n} (Ω H S : Fin n) (τ B : Fin 5 → Fin n) (ρ : Fin n → A)
    (hω : ρ Ω=omega R M) (ht : realize R (TarskiSyntax.tagsAt τ) ρ)
    (hH : realize R (TarskiSyntax.hierarchyValueAt Ω H) ρ)
    (hS : realize R (TarskiSyntax.syntaxNodesAt Ω H S τ) ρ)
    (hD : realize R (TarskiSyntax.declarationBookAt Ω S τ B) ρ)
    (D E L P : A) :
    ∃ V, realize R tarski ![D,E,L,P,V,ρ (B 0),ρ (B 1),ρ (B 2),ρ (B 3),ρ (B 4)] ∧
      realize R (markedAt (0 : Fin 3) 1 2) ![V,ρ S,E] := by
  obtain ⟨F,hF,hH'⟩ := hierarchy_value_of_realize R M Ω H ρ hH
  rw [hω] at hF hH'
  have hs := (shape_of_raw_books R M Ω H S τ B ρ hω hH hS hD).1
  have table := syntax_table_of_realize R M Ω S τ B ρ (tags_of_realize R M τ ρ ht) hD
  obtain ⟨V,hV,hm⟩ := exists_internal_truth R M (D:=D) (E:=E) (L:=L) (P:=P) hF hH' hs table
  refine ⟨V,(realize_tarski R M _).2 hV,?_⟩
  simp only [markedAt,boundedAll,boundedEx,Axioms.realize_all,Axioms.realize_imp,realize,
    realize_pairAt_any R M]
  exact hm

end KaragilaYuan.SyntacticForcingModel.InternalZF.NativeTarski
