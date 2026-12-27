
import KYNestedImageNames

/-! Atomic-only §5 image-comprehension over the actual ground set of
descendants of the elementary graph name. No witness in the whole
hereditarily symmetric pool enters the definition. -/
namespace KYForcingNames.Name

open Atomic FirstOrder KYCohenNames.ChoiceTruth
open UniformSupportChoice.ActualNameBridge
open Relation

universe u v
variable {P : Type u} [Preorder P]

def atomicImageMember (top : P) (E f η : Name P) (p : P) (b : Name P) : Prop :=
  ∃ U ∈ descendants E, ∃ a ∈ descendants E,
    MemForce p (kpairName top f U) E ∧
    MemForce p (kpairName top η a) U ∧ MemForce p b a

noncomputable def atomicNestedValueName (top : P) (E f η : Name P) : Name P :=
  descendantName E (atomicImageMember top E f η)

private theorem outerBelow (f U E : ZFSet.{u}) (h : ZFSet.pair f U∈E) :
    ReflTransGen (fun x y : ZFSet.{u} => x∈y) U E := by
  have h₁ : U∈({f,U} : ZFSet.{u}) := ZFSet.mem_pair.mpr (Or.inr rfl)
  have h₂ : ({f,U} : ZFSet.{u})∈ZFSet.pair f U := ZFSet.mem_pair.mpr (Or.inr rfl)
  have h₀ : ReflTransGen (fun x y : ZFSet.{u} => x∈y) U ({f,U} : ZFSet.{u}) := .single h₁
  exact (h₀.tail h₂).tail h

/-- If the two actual graph lookups are functional and defined, the
atomic cut computes the same value as the previous first-order cut. -/
theorem val_atomicNestedValueName (W : Set (Name P)) (F : Set P)
    (generic : GenericOver (Atomic.obligations W) F)
    (closed : ∀ ⦃x y⦄, x∈W → Child y x → y∈W)
    {top : P} (ht : top∈F) (pairs : PairClosed W top)
    {E f η : Name P} (hE : E∈W) (hf : f∈W) (hη : η∈W)
    (U a : ZFSet.{u})
    (hOuter : ZFSet.pair (val F f) U ∈ val F E)
    (hInner : ZFSet.pair (val F η) a ∈ U)
    (uOuter : ∀ v, ZFSet.pair (val F f) v ∈ val F E → v=U)
    (uInner : ∀ v, ZFSet.pair (val F η) v ∈ U → v=a) :
    val F (atomicNestedValueName top E f η) = a := by
  have dm {y} (h : y∈descendants E) : y∈W := descendant_mem_pool closed hE h
  have test {b d} (hb : b∈W) (hd : d∈W) :
      (∃ p∈F, MemForce p b d) ↔ val F b∈val F d :=
    (atomic_truth W F generic closed b d hb hd).2.1
  have pairTest {i b d} (hi : i∈W) (hb : b∈W) (hd : d∈W) :
      (∃ p∈F, MemForce p (kpairName top i b) d) ↔ ZFSet.pair (val F i) (val F b)∈val F d :=
    (test (kpair_closed pairs hi hb) hd).trans (by rw [val_kpairName ht])
  apply val_descendantName F E _ a
  · intro p hp b hb h
    obtain ⟨X,hX,y,hy,h₁,h₂,h₃⟩ := h
    have he₁ := uOuter _ ((pairTest hf (dm hX) hE).mp ⟨p,hp,h₁⟩)
    have he₂ := uInner _ (he₁ ▸ (pairTest hη (dm hy) (dm hX)).mp ⟨p,hp,h₂⟩)
    exact he₂ ▸ (test (dm hb) (dm hy)).mp ⟨p,hp,h₃⟩
  · intro b hb
    have hU := outerBelow _ _ _ hOuter
    have ha := (outerBelow _ _ _ hInner).trans hU
    have h₀ : ReflTransGen (fun x y : ZFSet.{u} => x∈y) b a := .single hb
    have hB := h₀.trans ha
    obtain ⟨X,hX,hvX⟩ := evaluated_descendant_lift F E U hU
    obtain ⟨y,hy,hvy⟩ := evaluated_descendant_lift F E a ha
    obtain ⟨z,hz,hvz⟩ := evaluated_descendant_lift F E b hB
    obtain ⟨p,hp,h₁⟩ := (pairTest hf (dm hX) hE).mpr (by rwa [hvX])
    obtain ⟨q,hq,h₂⟩ := (pairTest hη (dm hy) (dm hX)).mpr (by rwa [hvy,hvX])
    obtain ⟨r,hr,h₃⟩ := (test (dm hz) (dm hy)).mpr (by rwa [hvz,hvy])
    obtain ⟨pq,hpq,hp₀,hq₀⟩ := generic.directed hp hq
    obtain ⟨s,hs,hs₁,hs₂⟩ := generic.directed hpq hr
    exact ⟨z,hz,s,hs,⟨X,hX,y,hy,memForce_mono (hs₁.trans hp₀) h₁,
      memForce_mono (hs₁.trans hq₀) h₂,memForce_mono hs₂ h₃⟩,hvz⟩

variable {G : Type v} [Group G] [MulAction G P]

theorem atomicImageMember_smul
    (ord : ∀ (g : G) (p q : P), g • p ≤ g • q ↔ p≤q)
    {top : P} (g : G) (ht : g • top=top) (E f η : Name P) (p : P) (b : Name P) :
    atomicImageMember top (g • E) (g • f) (g • η) (g • p) (g • b) ↔
      atomicImageMember top E f η p b := by
  have forwards (h : G) (ht : h • top=top) (E f η : Name P) (p : P) (b : Name P) :
      atomicImageMember top E f η p b →
        atomicImageMember top (h • E) (h • f) (h • η) (h • p) (h • b) := by
    rintro ⟨U,hU,a,ha,h₁,h₂,h₃⟩
    refine ⟨h • U,smul_mem_descendants h hU,h • a,smul_mem_descendants h ha,?_,?_,?_⟩
    · rw [←smul_kpairName h top ht]
      exact (atomic_equivariant ord h p _ _).2.1.mpr h₁
    · rw [←smul_kpairName h top ht]
      exact (atomic_equivariant ord h p _ _).2.1.mpr h₂
    · exact (atomic_equivariant ord h p _ _).2.1.mpr h₃
  refine ⟨fun h => ?_,forwards g ht E f η p b⟩
  have ht' : g⁻¹ • top=top := by calc
    g⁻¹ • top = g⁻¹ • (g • top) := congrArg (g⁻¹ • ·) ht.symm
    _ = top := inv_smul_smul _ _
  simpa only [inv_smul_smul] using forwards g⁻¹ ht' _ _ _ _ _ h

theorem smul_atomicNestedValueName
    (ord : ∀ (g : G) (p q : P), g • p ≤ g • q ↔ p≤q)
    {top : P} (g : G) (ht : g • top=top) {E f η : Name P} (hE : g • E=E) :
    g • atomicNestedValueName top E f η = atomicNestedValueName top E (g • f) (g • η) := by
  apply eq_iff_entries.mpr
  ext ⟨p,a⟩
  rw [entries_smul]
  change (∃ e ∈ entries (atomicNestedValueName top E f η),
    (g • e.1,g • e.2)=(p,a)) ↔ _
  unfold atomicNestedValueName
  rw [mem_entries_descendantName]
  constructor
  · rintro ⟨⟨q,b⟩,hb,he⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    obtain ⟨hb,hF⟩ := (mem_entries_descendantName E _ q b).mp hb
    exact ⟨(fixed_descendants g hE).mpr hb,hE ▸ (atomicImageMember_smul ord g ht E f η q b).mpr hF⟩
  · rintro ⟨ha,hF⟩
    refine ⟨(g⁻¹ • p,g⁻¹ • a),(mem_entries_descendantName E _ _ _).mpr ⟨?_,?_⟩,?_⟩
    · exact (fixed_descendants g hE).mp (by rwa [smul_inv_smul])
    · apply (atomicImageMember_smul ord g ht E f η _ _).mp
      rwa [hE,smul_inv_smul,smul_inv_smul]
    · exact Prod.ext (smul_inv_smul _ _) (smul_inv_smul _ _)

theorem hs_atomicNestedValueName
    (ord : ∀ (g : G) (p q : P), g • p ≤ g • q ↔ p≤q)
    (S : Set (Subgroup G)) (H : Subgroup G) (hH : H∈S)
    (up : ∀ {U V : Subgroup G}, U∈S → U≤V → V∈S)
    {top : P} {E f η : Name P} (hsE : HS S E)
    (fixTop : ∀ g∈H, g • top=top) (fixE : ∀ g∈H, g • E=E)
    (fixF : ∀ g∈H, g • f=f) (fixEta : ∀ g∈H, g • η=η) :
    HS S (atomicNestedValueName top E f η) := by
  apply (hs_iff _ _).mpr
  constructor
  · apply up hH
    intro g hg
    apply MulAction.mem_stabilizer_iff.mpr
    rw [smul_atomicNestedValueName ord g (fixTop g hg) (fixE g hg),fixF g hg,fixEta g hg]
  · rintro x ⟨p,hp⟩
    exact descendants_hs hsE ((mem_entries_descendantName E _ p x).mp hp).1

#print axioms KYForcingNames.Name.val_atomicNestedValueName
#print axioms KYForcingNames.Name.atomicImageMember_smul
#print axioms KYForcingNames.Name.smul_atomicNestedValueName
#print axioms KYForcingNames.Name.hs_atomicNestedValueName
end KYForcingNames.Name

