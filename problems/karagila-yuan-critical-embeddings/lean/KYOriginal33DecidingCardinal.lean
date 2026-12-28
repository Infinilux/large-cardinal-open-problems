import KYOriginal33OrdinalBucket

/-! Cardinal bound for the proposed §3.3 deciding-triple argument.
The relation of decisions must be a ground-owned graph; a mere external
choice of deciding conditions does not meet this hypothesis. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalZF

open InternalLos KYGroundModel GroundDischarge GroundHS ZFSyntax
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 700000
universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)

/-- A coded partial function from a κ-small set cannot cover a larger
initial ordinal. The proof takes least coded indices in the model. -/
theorem no_small_decider_cover {K B X J H : A}
    (hK : CodedOrdinal R K) (hB : CodedInitial R M B) (hKB : R K B)
    (hJ : CodedInjection R M X K J)
    (single : ∀ x y z, ordEdge R M H x y → ordEdge R M H x z → y=z)
    (onto : ∀ y, R y B → ∃ x, R x X ∧ ordEdge R M H x y) : False := by
  let ψ : Def R (fun p => ∃ i y, p=pair R M i y ∧
      ∃ x, ordEdge R M J x i ∧ ordEdge R M H x y) :=
    ⟨2,.ex (.ex ((pairAt 2 1 0).and (.ex ((pairMemAt 4 0 2).and
      (pairMemAt 5 0 1))))),![J,H],fun p => by
      simp only [realize,realize_pairAt_any R M,realize_pairMemAt_any R M]
      rfl⟩
  obtain ⟨G,hG,_⟩ := owned_graph_trace R M K B _ ψ
  have hsingle (i y z : A) (hy : ordEdge R M G i y) (hz : ordEdge R M G i z) : y=z := by
    obtain ⟨_,_,x,hx,hy'⟩ := (hG i y).1 hy
    obtain ⟨_,_,x',hx',hz'⟩ := (hG i z).1 hz
    have he := hJ.one x x' i hx hx'
    exact single x y z hy' (he.symm ▸ hz')
  have honto (y : A) (hy : R y B) : ∃ i, R i K ∧ ordEdge R M G i y := by
    obtain ⟨x,hx,h⟩ := onto y hy
    obtain ⟨i,hi,he⟩ := hJ.total x hx
    exact ⟨i,hi,(hG i y).2 ⟨hi,hy,x,he,h⟩⟩
  exact CodedInitial.no_injection_to_member R M hB hKB
    (injection_of_partial_ordinal_cover R M hK hsingle honto)

/-- Counts support, condition and numeral in the ground, without any
appeal to an externally standard product cardinality. -/
theorem no_deciding_triples_onto_successor {K B I Q Ω J₀ J₁ J₂ Sq H : A}
    (hK : CodedOrdinal R K) (hB : CodedInitial R M B) (hKB : R K B)
    (hI : CodedInjection R M I K J₀) (hQ : CodedInjection R M Q K J₁)
    (hΩ : CodedInjection R M Ω K J₂)
    (hSq : CodedInjection R M (product R M K K) K Sq)
    (single : ∀ x y z, ordEdge R M H x y → ordEdge R M H x z → y=z)
    (onto : ∀ y, R y B → ∃ e q n, R e I ∧ R q Q ∧ R n Ω ∧
      ordEdge R M H (pair R M e (pair R M q n)) y) : False := by
  obtain ⟨QΩ,hQΩ⟩ := coded_product R M hQ hΩ
  obtain ⟨QΩ',hQΩ'⟩ := coded_compose R M hQΩ hSq
  obtain ⟨X,hX⟩ := coded_product R M hI hQΩ'
  obtain ⟨J,hJ⟩ := coded_compose R M hX hSq
  refine no_small_decider_cover R M hK hB hKB hJ single (fun y hy => ?_)
  obtain ⟨e,q,n,he,hq,hn,hEdge⟩ := onto y hy
  exact ⟨_,(pair_mem_product R M I (product R M Q Ω) e _).2
    ⟨he,(pair_mem_product R M Q Ω q n).2 ⟨hq,hn⟩⟩,hEdge⟩

#print axioms no_deciding_triples_onto_successor
end KaragilaYuan.SyntacticForcingModel.InternalZF
