/-
# Property XX need not hold on the top Green J-class: the factorization step

Source: `adjacent-math/random-graph-property-xx/paper/PropertyXXNotTopJ.md`,
Section 4, final paragraph.

## What is formalized

The elementary graph-theoretic step used at the end of Section 4 of the
paper, abstracted from the Rado graph to arbitrary simple graphs:

* `embeddingOfLeftInverse`: if `φ : G →g H` and `ψ : H →g G` are graph
  homomorphisms with `ψ.comp φ = Hom.id`, then `φ` is an induced embedding
  (`G ↪g H`): it is injective, and it reflects adjacency, because `ψ`
  preserves edges. The paper phrases this as: an identity factorization
  `g ∘ f_x ∘ h = id_R` forces `f_x ∘ h` to be an induced embedding, since
  it is injective and reflects edges because `g` preserves edges.
* `surjective_of_leftInverse`: in the same situation `ψ` is surjective.
* `InTopJ` and `exists_embedding_of_inTopJ`: the paper defines the top
  Green J-class of `S = End(R)` by
  `J = {f ∈ S : ∃ g h ∈ S, g ∘ f ∘ h = id_R}`.
  We define the same predicate for the endomorphism monoid of an arbitrary
  simple graph `G` and prove that if `f` lies in it, then for some
  endomorphism `h`, the composite `f.comp h` is (the underlying map of) an
  induced embedding `G ↪g G`. This is exactly the consequence drawn in the
  paper before contradicting the absence of induced Rado copies in `H_x`.

## What is not formalized

Everything specific to the paper's construction: the Rado graph and its
extension property, the pointwise topology on `End(R)` and property XX,
the generic-fiber set `A` of Section 1, the sparse-copy construction of
Section 2, openness in Section 3, the graphs `H_x`, the set `FIN` and its
failure to be `Gδ`, and the continuous reduction in Section 4. Only the
final abstract factorization observation is proved here.
-/
import Mathlib.Combinatorics.SimpleGraph.Maps

open SimpleGraph

namespace RandomGraphPropertyXX

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- Pointwise form of a left-inverse identity between graph homomorphisms. -/
theorem apply_of_comp_eq_id {φ : G →g H} {ψ : H →g G}
    (h : ψ.comp φ = Hom.id) (v : V) : ψ (φ v) = v := by
  have hv := congrFun (congrArg DFunLike.coe h) v
  simpa [Hom.coe_comp] using hv

/-- A graph homomorphism with a homomorphic left inverse is an induced
embedding: injective, and reflecting adjacency because the left inverse
preserves edges. This is the final step of Section 4 of the paper. -/
def embeddingOfLeftInverse (φ : G →g H) (ψ : H →g G)
    (h : ψ.comp φ = Hom.id) : G ↪g H where
  toFun := φ
  inj' :=
    (Function.LeftInverse.injective
      (fun v ↦ apply_of_comp_eq_id h v))
  map_rel_iff' := by
    intro u v
    constructor
    · intro hadj
      change H.Adj (φ u) (φ v) at hadj
      have := ψ.map_adj hadj
      rwa [apply_of_comp_eq_id h u, apply_of_comp_eq_id h v] at this
    · exact φ.map_adj

/-- The embedding produced by `embeddingOfLeftInverse` has the same
underlying map as the original homomorphism. -/
@[simp]
theorem embeddingOfLeftInverse_apply (φ : G →g H) (ψ : H →g G)
    (h : ψ.comp φ = Hom.id) (v : V) :
    embeddingOfLeftInverse φ ψ h v = φ v :=
  rfl

/-- A graph homomorphism with a homomorphic right inverse is surjective. -/
theorem surjective_of_leftInverse {φ : G →g H} {ψ : H →g G}
    (h : ψ.comp φ = Hom.id) : Function.Surjective ψ :=
  Function.LeftInverse.surjective (fun v ↦ apply_of_comp_eq_id h v)

/-- The top Green J-class of the endomorphism monoid of a graph, as defined
in Section 4 of the paper for `S = End(R)`:
`J = {f ∈ S : ∃ g h ∈ S, g ∘ f ∘ h = id}`. -/
def InTopJ (f : G →g G) : Prop :=
  ∃ g h : G →g G, g.comp (f.comp h) = Hom.id

/-- If `f` lies in the top J-class, then some composite `f.comp h` is an
induced embedding. In the paper this is applied to `f_x ∘ h`, whose image
lies in `i_x(H_x)`, contradicting the absence of induced Rado copies. -/
theorem exists_embedding_of_inTopJ {f : G →g G} (hf : InTopJ f) :
    ∃ (h : G →g G) (e : G ↪g G), ∀ v, e v = f (h v) := by
  obtain ⟨g, h, hcomp⟩ := hf
  refine ⟨h, embeddingOfLeftInverse (f.comp h) g ?_, fun v ↦ ?_⟩
  · simpa [Hom.comp_assoc] using hcomp
  · simp

end RandomGraphPropertyXX
