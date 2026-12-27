import KYHeadGeneric

/-! Why ambient-universal ground codes cannot themselves admit an
ambient generic filter for an atomless forcing. -/

namespace KaragilaYuan.AmbientGenericBoundary

open Tail Set
variable {P : Type*} [Preorder P]

def Atomless (P : Type*) [Preorder P] : Prop :=
  ∀ p : P, ∃ q r : P, q≤p ∧ r≤p ∧ ¬∃ s : P, s≤q ∧ s≤r

/-- For any actual filter on an atomless poset its actual complement is
dense. Directedness, not any assumption about definability, proves this. -/
theorem complement_dense (h : Atomless P) {G : Set P}
    (hG : IsForcingFilter G) (p₀ : P) : DenseBelow p₀ Gᶜ := by
  intro p _
  by_cases hp : p∈G
  · obtain ⟨q,r,hqp,hrp,hincomp⟩ := h p
    by_cases hq : q∈G
    · have hr : r∉G := by
        intro hr
        obtain ⟨s,_,hsq,hsr⟩ := hG.directed hq hr
        exact hincomp ⟨s,hsq,hsr⟩
      exact ⟨r,hr,hrp⟩
    · exact ⟨q,hq,hqp⟩
  · exact ⟨p,hp,le_rfl⟩

/-- A generic over *all* ambient dense subsets of an atomless forcing is
impossible in that same ambient universe. This does not restrict
genericity over a genuinely smaller model or a countable family. -/
theorem no_ambient_universal_generic (h : Atomless P) (p₀ : P) :
    ¬ ∃ G : Set P, IsForcingFilter G ∧
      ∀ D : Set P, DenseBelow p₀ D → (G ∩ D).Nonempty := by
  rintro ⟨G,hG,hmeet⟩
  obtain ⟨p,hp,hn⟩ := hmeet Gᶜ (complement_dense h hG p₀)
  exact hn hp

#print axioms KaragilaYuan.AmbientGenericBoundary.no_ambient_universal_generic

end KaragilaYuan.AmbientGenericBoundary

