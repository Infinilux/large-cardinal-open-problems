import KYForcingContextTransport
import KYCanonicalNameConstruction

/-! The actual name-image map commutes with the group action whenever
the group codes are transported. This comes from the pure ground
moving-name recursion formula, not an extra equivariance hypothesis. -/
namespace KYGroundModel.ForcingTransfer.Transport
open KYForcingNames GroundDischarge GroundForcing GroundNameAction
open KaragilaYuan.InternalLos
open scoped Classical

noncomputable section
universe u v w
variable {P Q : Type u} {G : Type v} {K : Type w}
variable [Preorder P] [Preorder Q] [Group G] [Group K] [MulAction G P] [MulAction K Q]
variable {A : Presentation P G} {B : Presentation Q K}

/-- Decode the two genuine source names and transport the exact moving-name
formula. The source admission here is for x and its source translate only. -/
theorem nameImage_smul_of_codes (T : Transport A B) (g : G) (k : K)
    (hgCode : T.map (A.context.supports.groupCode g) = B.context.supports.groupCode k)
    (a b : A.Object) (x : Name P)
    (ha : CanonicalDecoder.decode A.enc A.injective a.val = some x)
    (hb : CanonicalDecoder.decode A.enc A.injective b.val = some (g • x)) :
    T.nameImage (g • x) = k • T.nameImage x := by
  let ρ : Fin 6 → A.Object :=
    ![a,b,A.context.actions.conditions,A.context.actions.actions,A.context.supports.groupCode g,A.parameters 10]
  have hs := realize_moveQueryAt A.codeGround A.model A.enc A.injective g
    (A.context.actions.specialize A.codeGround A.enc A.chain A.context.supports g)
    rfl (0 : Fin 6) 1 2 3 4 5 ρ rfl rfl rfl rfl ha hb
  have htransport := (T.elementary _ ρ).mp (hs.mpr rfl)
  have hc : (T.map ∘ ρ) 2 = B.context.actions.conditions := by
    change T.map A.context.actions.conditions = B.context.actions.conditions
    rw [A.context.conditions_agree,B.context.conditions_agree,T.map_conditions]
  have hGroup : (T.map ∘ ρ) 4 = B.context.supports.groupCode k := hgCode
  have hA : (T.map ∘ ρ) 3 = B.context.actions.actions := T.parameters 9
  have hz : ((T.map ∘ ρ) 5).val = ∅ := by
    change (T.map (A.parameters 10)).val = ∅
    rw [T.parameters 10]
    rfl
  have hta : CanonicalDecoder.decode B.enc B.injective ((T.map ∘ ρ) 0).val =
      some (T.nameImage x) := T.nameImage_decode a x ha
  have htb : CanonicalDecoder.decode B.enc B.injective ((T.map ∘ ρ) 1).val =
      some (T.nameImage (g • x)) := T.nameImage_decode b (g • x) hb
  have ht := realize_moveQueryAt B.codeGround B.model B.enc B.injective k
    (B.context.actions.specialize B.codeGround B.enc B.chain B.context.supports k)
    rfl (0 : Fin 6) 1 2 3 4 5 (T.map ∘ ρ) hc hGroup hA hz hta htb
  exact (ht.mp htransport).symm

/-- In the concrete full ZF ground one can choose the actual canonical
codes of all source names; no appeal to admission in the target ground. -/
theorem nameImage_smul_full_ground (T : Transport A B) (hFull : A.carrier = Set.univ)
    (i : G →* K) (hgCode : ∀ g,
      T.map (A.context.supports.groupCode g) = B.context.supports.groupCode (i g))
    (g : G) (x : Name P) : T.nameImage (g • x) = i g • T.nameImage x := by
  let a : A.Object := ⟨CanonicalDecoder.Construction.encodeName A.enc x,by
    change _ ∈ A.carrier
    rw [hFull]
    exact Set.mem_univ _⟩
  let b : A.Object := ⟨CanonicalDecoder.Construction.encodeName A.enc (g • x),by
    change _ ∈ A.carrier
    rw [hFull]
    exact Set.mem_univ _⟩
  exact T.nameImage_smul_of_codes g (i g) (hgCode g) a b x
    (CanonicalDecoder.Construction.decode_encodeName A.enc A.injective x)
    (CanonicalDecoder.Construction.decode_encodeName A.enc A.injective (g • x))

#print axioms nameImage_smul_of_codes
#print axioms nameImage_smul_full_ground

end
end KYGroundModel.ForcingTransfer.Transport
