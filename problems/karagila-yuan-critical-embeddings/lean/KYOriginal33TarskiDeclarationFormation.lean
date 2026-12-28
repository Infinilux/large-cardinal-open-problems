import KYOriginal33TarskiSyntaxFormation

namespace KaragilaYuan.SyntacticForcingModel.InternalZF.NativeTarski

open KYGroundModel GroundHS ZFSyntax InternalSeed InternalLos InternalOmega
open UltrapowerSentence (boundedEx)
open TarskiSyntax (unaryDeclarationAt binaryDeclarationAt unaryTableAt binaryTableAt declarationBookAt)
open scoped Classical
set_option Elab.async false
universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)

theorem realize_native_unary_declaration {n} (p S B t : Fin n) (ρ : Fin n → A) :
    realize R (unaryDeclarationAt p S B t) ρ ↔
      ∃ f x, R f (ρ S) ∧ R x (ρ B) ∧ ρ p=pair R M f x ∧ f=pair R M (ρ t) x := by
  simp only [unaryDeclarationAt,boundedEx,realize,realize_pairAt_any R M]
  change (∃ f, R f (ρ S) ∧ ∃ x, R x (ρ B) ∧ ρ p=pair R M f x ∧ f=pair R M (ρ t) x) ↔ _
  exact ⟨fun ⟨f,hf,x,hx,hp,ht⟩ => ⟨f,x,hf,hx,hp,ht⟩,
    fun ⟨f,x,hf,hx,hp,ht⟩ => ⟨f,hf,x,hx,hp,ht⟩⟩

theorem realize_native_binary_declaration {n} (p S B t : Fin n) (ρ : Fin n → A) :
    realize R (binaryDeclarationAt p S B t) ρ ↔
      ∃ f x y, R f (ρ S) ∧ R x (ρ B) ∧ R y (ρ B) ∧
        ρ p=pair R M f (pair R M x y) ∧ f=pair R M (ρ t) (pair R M x y) := by
  simp only [binaryDeclarationAt,boundedEx,realize,realize_native_double R M]
  change (∃ f, R f (ρ S) ∧ ∃ x, R x (ρ B) ∧ ∃ y, R y (ρ B) ∧
    ρ p=pair R M f (pair R M x y) ∧ f=pair R M (ρ t) (pair R M x y)) ↔ _
  exact ⟨fun ⟨f,hf,x,hx,y,hy,hp,ht⟩ => ⟨f,x,y,hf,hx,hy,hp,ht⟩,
    fun ⟨f,x,y,hf,hx,hy,hp,ht⟩ => ⟨f,hf,x,hx,y,hy,hp,ht⟩⟩

theorem exists_unary_declarations (S B t : A) :
    ∃ D, ∀ p, R p D ↔ ∃ f x, R f S ∧ R x B ∧ p=pair R M f x ∧ f=pair R M t x := by
  have he (p : A) := realize_native_unary_declaration R M 0 1 2 3 (extend p ![S,B,t])
  obtain ⟨D,hD⟩ := exists_separated_table R M _ _ (product R M S B) (fun p hp => by
    obtain ⟨f,x,hf,hx,he',_⟩ := (he p).1 hp
    change p=pair R M f x at he'
    exact he'.symm ▸ (pair_mem_product R M S B f x).2 ⟨hf,hx⟩)
  exact ⟨D,fun p => (hD p).trans (he p)⟩

theorem exists_binary_declarations (S B t : A) :
    ∃ D, ∀ p, R p D ↔ ∃ f x y, R f S ∧ R x B ∧ R y B ∧
      p=pair R M f (pair R M x y) ∧ f=pair R M t (pair R M x y) := by
  have he (p : A) := realize_native_binary_declaration R M 0 1 2 3 (extend p ![S,B,t])
  obtain ⟨D,hD⟩ := exists_separated_table R M _ _ (product R M S (product R M B B)) (fun p hp => by
    obtain ⟨f,x,y,hf,hx,hy,he',_⟩ := (he p).1 hp
    change p=pair R M f (pair R M x y) at he'
    exact he'.symm ▸ (pair_mem_product R M _ _ _ _).2 ⟨hf,(pair_mem_product R M _ _ _ _).2 ⟨hx,hy⟩⟩)
  exact ⟨D,fun p => (hD p).trans (he p)⟩

include M in
theorem exists_realize_declaration_book (Ω S : A) (τ : Fin 5 → A) :
    ∃ B : Fin 5 → A, realize R (declarationBookAt (0 : Fin 12) 1
      (fun i => ⟨i.val+2,by omega⟩) (fun i => ⟨i.val+7,by omega⟩))
      ![Ω,S,τ 0,τ 1,τ 2,τ 3,τ 4,B 0,B 1,B 2,B 3,B 4] := by
  obtain ⟨eq,hEq⟩ := exists_binary_declarations R M S Ω (τ 0)
  obtain ⟨mem,hMem⟩ := exists_binary_declarations R M S Ω (τ 1)
  obtain ⟨neg,hNeg⟩ := exists_unary_declarations R M S S (τ 2)
  obtain ⟨and₀,hAnd⟩ := exists_binary_declarations R M S S (τ 3)
  obtain ⟨ex,hEx⟩ := exists_unary_declarations R M S S (τ 4)
  let δ : Fin 12 → A := ![Ω,S,τ 0,τ 1,τ 2,τ 3,τ 4,eq,mem,neg,and₀,ex]
  refine ⟨![eq,mem,neg,and₀,ex],?_,?_,?_,?_,?_⟩
  · change realize R (binaryTableAt 7 1 0 2) δ
    simp only [binaryTableAt,Axioms.realize_all,Axioms.realize_equiv,realize,realize_native_binary_declaration R M]
    exact hEq
  · change realize R (binaryTableAt 8 1 0 3) δ
    simp only [binaryTableAt,Axioms.realize_all,Axioms.realize_equiv,realize,realize_native_binary_declaration R M]
    exact hMem
  · change realize R (unaryTableAt 9 1 1 4) δ
    simp only [unaryTableAt,Axioms.realize_all,Axioms.realize_equiv,realize,realize_native_unary_declaration R M]
    exact hNeg
  · change realize R (binaryTableAt 10 1 1 5) δ
    simp only [binaryTableAt,Axioms.realize_all,Axioms.realize_equiv,realize,realize_native_binary_declaration R M]
    exact hAnd
  · change realize R (unaryTableAt 11 1 1 6) δ
    simp only [unaryTableAt,Axioms.realize_all,Axioms.realize_equiv,realize,realize_native_unary_declaration R M]
    exact hEx

end KaragilaYuan.SyntacticForcingModel.InternalZF.NativeTarski
