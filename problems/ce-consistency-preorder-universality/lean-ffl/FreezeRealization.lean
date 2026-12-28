import FreezeColor
import FreezeOrder
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
namespace FFL.FirstOrder.Arithmetic.HamkinsStonestrom
open FFL.Entailment Bootstrapping Bootstrapping.Arithmetic

/-- One single Σ₁ formula, specialized at each numeral, realizes all edges
and nonedges of the presented preorder. The two polarities are proved
simultaneously; these are comparisons of the actual PA consistency sentences. -/
theorem realization_of_matrix (P : ℕ → ℕ → Prop) (E : EdgeMatrix)
    (hr : ∀ i, P i i) (ht : ∀ i j k, P i j → P j k → P i k)
    (he : ∀ i j, P i j ↔ ∃ w, ℕ ⊧/![w,i,j] E.val) (b : Bool) :
    ∃ A : CECode, ∀ i j, P i j ↔
      𝗣𝗔 ⊢ (𝗣𝗔 ∪ {pol b (A.At j)}).consistent.val 🡒
           (𝗣𝗔 ∪ {pol b (A.At i)}).consistent.val := by
  refine ⟨fixedCE (machine E b), ?_⟩
  intro i j
  constructor
  · exact fun hij ↦ consistency_of_imp (true_edge E b ((he i j).mp hij))
  · intro hcmp
    by_contra hn
    obtain ⟨p,hp⟩ := proof_from_comparison E b i j hcmp
    let d := i+j+p+1
    have hi : i < d := by dsimp [d]; omega
    have hj : j < d := by dsimp [d]; omega
    have hpd : p < d := by dsimp [d]; omega
    obtain ⟨u,hud,hd,hju,hiu⟩ := finite_color E P hr ht he hi hj hn
    exact no_standard_good E b d u hud ⟨hd,i,hi,j,hj,p,hpd,hju,hiu,hp⟩

#print axioms realization_of_matrix
end FFL.FirstOrder.Arithmetic.HamkinsStonestrom
