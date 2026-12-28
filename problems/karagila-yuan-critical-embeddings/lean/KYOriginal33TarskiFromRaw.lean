import KYOriginal33TarskiAssignment
import KYTarskiElementarity
import KYSyntacticPreparedEndpoint

namespace KaragilaYuan.SyntacticForcingModel.InternalZF.NativeTarski

open KYGroundModel GroundHS ZFSyntax InternalSeed InternalLos InternalOmega TargetBlock
open TarskiCertificate (tarski compare Expr)
open GroundOrbit (relabel realize_relabel)
open TarskiElementarity (elementaryAt elementarityBlock elementaryBodyAt paramsAt)
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 900000
universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)

theorem realize_native_existBlock {n k} (f : Formula (n+k)) (ρ : Fin n → A) :
    realize R (existBlock k f) ρ ↔ ∃ ν : Fin k → A, realize R f (appendEnv k ν ρ) := by
  induction k with
  | zero => exact ⟨fun h => ⟨Fin.elim0,h⟩,fun ⟨_,h⟩ => h⟩
  | succ k ih =>
    rw [existBlock,ih]
    change (∃ ν : Fin k → A, ∃ x : A, realize R f (extend x (appendEnv k ν ρ))) ↔ _
    exact ⟨fun ⟨ν,x,h⟩ => ⟨extend x ν,h⟩,fun ⟨ν,h⟩ => ⟨fun i => ν i.succ,ν 0,h⟩⟩

theorem tags_of_realize {n} (τ : Fin 5 → Fin n) (ρ : Fin n → A)
    (h : realize R (TarskiSyntax.tagsAt τ) ρ) :
    ∀ i, ρ (τ i)=numeral R M i.val := by
  simp only [TarskiSyntax.tagsAt,realize,KYGroundModel.PortableMeasure.realize_empty_model R M,
    realize_native_succAt R M] at h
  rcases h with ⟨h₀,h₁,h₂,h₃,h₄⟩
  intro i
  fin_cases i
  · exact h₀
  · exact h₁.trans (congrArg (succ R M) h₀)
  · exact h₂.trans (congrArg (succ R M) (h₁.trans (congrArg (succ R M) h₀)))
  · exact h₃.trans (congrArg (succ R M) (h₂.trans (congrArg (succ R M)
      (h₁.trans (congrArg (succ R M) h₀)))))
  · exact h₄.trans (congrArg (succ R M) (h₃.trans (congrArg (succ R M)
      (h₂.trans (congrArg (succ R M) (h₁.trans (congrArg (succ R M) h₀)))))))

structure NativeDeclarations (τ B : Fin 5 → A) : Prop where
  eqDecl : ∀ i j, Triple R M (B 0) (node R M τ (.eq i j)) (numeral R M i) (numeral R M j)
  memDecl : ∀ i j, Triple R M (B 1) (node R M τ (.mem i j)) (numeral R M i) (numeral R M j)
  notDecl : ∀ a, Edge R M (B 2) (node R M τ (.neg a)) (node R M τ a)
  andDecl : ∀ a b, Triple R M (B 3) (node R M τ (.conj a b)) (node R M τ a) (node R M τ b)
  exDecl : ∀ a, Edge R M (B 4) (node R M τ (.ex a)) (node R M τ a)

theorem declarations_of_realize {n} (Ω S : Fin n) (τ B : Fin 5 → Fin n) (ρ : Fin n → A)
    (hω : ρ Ω=omega R M) (hs : ∀ a, R (node R M (ρ ∘ τ) a) (ρ S))
    (h : realize R (TarskiSyntax.declarationBookAt Ω S τ B) ρ) :
    NativeDeclarations R M (ρ ∘ τ) (ρ ∘ B) := by
  rcases h with ⟨eq,mem,neg,conj,ex⟩
  have hn (i : ℕ) : R (numeral R M i) (ρ Ω) := hω.symm ▸ numeral_mem_omega R M i
  exact ⟨fun i j => binary_decl_of_table R M _ _ _ _ ρ eq (hs _) (hn i) (hn j) rfl,
    fun i j => binary_decl_of_table R M _ _ _ _ ρ mem (hs _) (hn i) (hn j) rfl,
    fun a => unary_decl_of_table R M _ _ _ _ ρ neg (hs _) (hs _) rfl,
    fun a b => binary_decl_of_table R M _ _ _ _ ρ conj (hs _) (hs _) (hs _) rfl,
    fun a => unary_decl_of_table R M _ _ _ _ ρ ex (hs _) (hs _) rfl⟩

noncomputable def coding {D E₀ L P : A} (B : Assignment R M D E₀ L P)
    {τ R₀ : Fin 5 → A} (C : NativeDeclarations R M τ R₀) (V : A) :
    Coding R M ![D,E₀,L,P,V,R₀ 0,R₀ 1,R₀ 2,R₀ 3,R₀ 4] :=
  ⟨node R M τ,numeral R M,get R M B,push R M B,get_push_zero R M B,get_push_succ R M B,
    lookup_of_assignment R M B,push_of_assignment R M B,
    C.eqDecl,C.memDecl,C.notDecl,C.andDecl,C.exDecl⟩

def IsElementary (D N g : A) : Prop :=
  FunctionCode R M g D N ∧ ∃ e : Value R D → Value R N,
    (∀ x, Edge R M g x.val (e x).val) ∧
    ∀ {k} (φ : Formula k) (ν : Fin k → Value R D),
      realize (fun x y => R x.val y.val) φ ν ↔ realize (fun x y => R x.val y.val) φ (e ∘ ν)

theorem realize_tarski_params {n} (D E₀ L P V : Fin n) (B : Fin 5 → Fin n) (ρ : Fin n → A) :
    realize R (relabel (paramsAt D E₀ L P V B) tarski) ρ ↔
      Rules R M ![ρ D,ρ E₀,ρ L,ρ P,ρ V,ρ (B 0),ρ (B 1),ρ (B 2),ρ (B 3),ρ (B 4)] := by
  rw [realize_relabel,realize_tarski R M]
  have he : ρ ∘ paramsAt D E₀ L P V B =
      ![ρ D,ρ E₀,ρ L,ρ P,ρ V,ρ (B 0),ρ (B 1),ρ (B 2),ρ (B 3),ρ (B 4)] := by
    funext i
    fin_cases i <;> rfl
  rw [he]

theorem elementary_of_realize_body {n}
    (Ω D N g H S : Fin n) (τ B : Fin 5 → Fin n)
    (E₀ L P V F J Q W K : Fin n) (ρ : Fin n → A) (a₀ : Value R (ρ D))
    (h : realize R (elementaryBodyAt Ω D N g H S τ B E₀ L P V F J Q W K) ρ) :
    IsElementary R M (ρ D) (ρ N) (ρ g) := by
  rcases h with ⟨hG,⟨hω',hτ',hH,hS⟩,hD,hB,hC,hV,hW,_,_,hK,hAgree⟩
  have hω := (realize_omegaAt_internal R M Ω ρ).1 hω'
  have hτ := tags_of_realize R M τ ρ hτ'
  have hn := node_mem_of_book R M Ω H S τ ρ hω hτ hH hS
  have hDecl := declarations_of_realize R M Ω S τ B ρ hω hn hD
  have bs := assignment_of_realize R M Ω D (τ 0) E₀ L P ρ hω (hτ 0) hB
  have bt := assignment_of_realize R M Ω N (τ 0) F J Q ρ hω (hτ 0) hC
  have rs := (realize_tarski_params R M D E₀ L P V B ρ).1 hV
  have rt := (realize_tarski_params R M N F J Q W B ρ).1 hW
  have hg := (realize_arrowAt_any R M g D N ρ).1 hG
  let e (x : Value R (ρ D)) : Value R (ρ N) :=
    ⟨(hg.total x.val x.property).choose,(hg.total x.val x.property).choose_spec.1⟩
  have he (x : Value R (ρ D)) : Edge R M (ρ g) x.val (e x).val :=
    (hg.total x.val x.property).choose_spec.2
  have hc : realize R compare ![ρ V,ρ W,ρ K] := by
    rw [realize_relabel] at hAgree
    have hr : ρ ∘ (![V,W,K] : Fin 3 → Fin n) = ![ρ V,ρ W,ρ K] := by
      funext i
      fin_cases i <;> rfl
    exact hr ▸ hAgree
  refine ⟨hg,e,he,elementary_of_checked_compare (coding R M bs hDecl (ρ V))
    (coding R M bt hDecl (ρ W)) rs rt (fun _ => rfl) e (ρ K) hc ?_⟩
  intro k ν
  obtain ⟨r,s,hm,hr,hs⟩ := cover_matching R M bs bt a₀ e he ν
  exact ⟨r,s,realization_correlation R M K Ω D N E₀ F g ρ hω hK r.property s.property hm,hr,hs⟩

/-- Negative-use adequacy: a literal, internally checked certificate
forces preservation of every external finite formula. Unlike formation
of the certificate, this direction requires no internal Tarski construction. -/
theorem elementary_of_realize {n} (Ω D N g : Fin n) (ρ : Fin n → A)
    (a₀ : Value R (ρ D)) (h : realize R (elementaryAt Ω D N g) ρ) :
    IsElementary R M (ρ D) (ρ N) (ρ g) := by
  obtain ⟨ν,hν⟩ := (realize_native_existBlock R (elementarityBlock Ω D N g) ρ).1 h
  unfold elementarityBlock at hν
  have he := elementary_of_realize_body R M _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (appendEnv 21 ν ρ) (by rwa [appendEnv_old]) hν
  simpa only [appendEnv_old] using he

end KaragilaYuan.SyntacticForcingModel.InternalZF.NativeTarski
