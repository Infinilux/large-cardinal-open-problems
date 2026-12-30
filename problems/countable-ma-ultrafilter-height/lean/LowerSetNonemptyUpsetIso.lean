import FiniteLayerFilterInterval

namespace FiniteOpenFilterLattices
open Set
variable {P : Type*} [PartialOrder P]

def complementUpset (J : LowerSet P) : Set (WithTop P) :=
  ((fun p : P => (p:WithTop P)) '' (J : Set P))ᶜ

theorem coe_mem_complementUpset (J : LowerSet P) (p : P) :
    (p:WithTop P)∈complementUpset J ↔ p∉J := by
  simp [complementUpset]

theorem top_mem_complementUpset (J : LowerSet P) : (⊤:WithTop P)∈complementUpset J := by
  simp [complementUpset]

theorem complementUpset_upper (J : LowerSet P) : IsUpperSet (complementUpset J) := by
  intro x y hxy hx
  by_cases hy : y=⊤
  · rw [hy]; exact top_mem_complementUpset J
  · obtain ⟨q,rfl⟩ := WithTop.ne_top_iff_exists.mp hy
    have hxtop : x≠⊤ := fun he => hy (top_le_iff.mp (he ▸ hxy))
    obtain ⟨p,rfl⟩ := WithTop.ne_top_iff_exists.mp hxtop
    rw [coe_mem_complementUpset] at hx ⊢
    exact fun hq => hx (J.lower' (WithTop.coe_le_coe.mp hxy) hq)

noncomputable def lowerToUpper (J : LowerSet P) : UpsetPoset (WithTop P) :=
  ⟨complementUpset J,⟨⟨⊤,top_mem_complementUpset J⟩,complementUpset_upper J⟩⟩

theorem lowerToUpper_order (J K : LowerSet P) : lowerToUpper J≤lowerToUpper K ↔ J≤K := by
  change complementUpset K⊆complementUpset J ↔ (J : Set P)⊆(K : Set P)
  constructor
  · intro h p hp
    by_contra hk
    exact (coe_mem_complementUpset J p).mp (h ((coe_mem_complementUpset K p).mpr hk)) hp
  · intro h x hx hy
    obtain ⟨p,hp,he⟩ := hy
    exact hx ⟨p,h hp,he⟩

theorem lowerToUpper_surj : Function.Surjective (lowerToUpper (P:=P)) := by
  intro S
  let J : LowerSet P := ⟨{p | (p:WithTop P)∉S.val},
    fun p q hpq hq hp => hq (S.property.2 (WithTop.coe_le_coe.mpr hpq) hp)⟩
  refine ⟨J,Subtype.ext ?_⟩
  ext x
  change x∈complementUpset J ↔ x∈S.val
  by_cases hx : x=⊤
  · rw [hx]
    obtain ⟨p,hp⟩ := S.property.1
    exact iff_of_true (top_mem_complementUpset J) (S.property.2 le_top hp)
  · obtain ⟨p,rfl⟩ := WithTop.ne_top_iff_exists.mp hx
    rw [coe_mem_complementUpset]
    change ¬(p:WithTop P)∉S.val ↔ _
    tauto

noncomputable def lowerSetIso : LowerSet P ≃o UpsetPoset (WithTop P) :=
  OrderIso.ofBijective lowerToUpper
    ⟨fun J K he => le_antisymm ((lowerToUpper_order J K).mp he.le)
      ((lowerToUpper_order K J).mp he.ge), lowerToUpper_surj⟩ lowerToUpper_order

end FiniteOpenFilterLattices
