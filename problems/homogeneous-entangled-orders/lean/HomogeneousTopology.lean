import DeltaSystem
import Mathlib.Topology.Order.Basic

noncomputable section
open Set Filter Function Topology TopologicalSpace
open scoped BigOperators Cardinal Ordinal Pointwise

namespace HomogeneousEntanglement

theorem finiteSums_zero {ι : Type*} (x : ι→K) : (0:K)∈finiteSums x :=
  ⟨∅,by simp⟩

theorem finiteSums_add_single {ι : Type*} (x : ι→K) (a : ι) {z : K}
    (hz : z∈finiteSums x) : x a+z∈finiteSums x := by
  classical
  obtain ⟨F,rfl⟩ := hz
  by_cases h : a∈F
  · refine ⟨F.erase a,?_⟩
    change (∑ j∈F.erase a,x j)= x a+(∑ j∈F,x j)
    rw [← Finset.sum_erase_add _ _ h]
    rw [add_left_comm,add_self_K,add_zero]
  · exact ⟨insert a F,Finset.sum_insert h⟩

theorem finiteSums_add {ι : Type*} (x : ι→K) {u v : K}
    (hu : u∈finiteSums x) (hv : v∈finiteSums x) : u+v∈finiteSums x := by
  classical
  obtain ⟨F,rfl⟩ := hu
  induction F using Finset.induction_on with
  | empty => simpa using hv
  | insert a F ha ih =>
    change (∑ j∈insert a F,x j)+v∈finiteSums x
    rw [Finset.sum_insert ha,add_assoc]
    exact finiteSums_add_single x a ih

def sumGroup {ι : Type*} (x : ι→K) : AddSubgroup K where
  carrier := finiteSums x
  zero_mem' := finiteSums_zero _
  add_mem' := finiteSums_add _
  neg_mem' := by
    intro u hu
    have hu' : -u=u := neg_eq_of_add_eq_zero_right (add_self_K u)
    simpa [hu'] using hu

theorem translate_continuous (p : K) : Continuous (fun x : K => p+x) := by
  apply continuous_pi
  intro n
  exact (continuous_of_discreteTopology (f := fun b : Bit => p n+b)).comp
    (show Continuous (fun x : K => x n) from continuous_apply n)

/-- Translation acts transitively on the finite-sum subgroup. -/
def groupTranslation {ι : Type*} (x : ι→K) (p : sumGroup x) :
    sumGroup x ≃ₜ sumGroup x where
  toEquiv :=
    { toFun := fun z => ⟨p.val+z.val,(sumGroup x).add_mem p.property z.property⟩
      invFun := fun z => ⟨p.val+z.val,(sumGroup x).add_mem p.property z.property⟩
      left_inv := fun z => Subtype.ext (by change p.val+(p.val+z.val)=z.val; rw [← add_assoc,add_self_K,zero_add])
      right_inv := fun z => Subtype.ext (by change p.val+(p.val+z.val)=z.val; rw [← add_assoc,add_self_K,zero_add]) }
  continuous_toFun := (translate_continuous p.val |>.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (translate_continuous p.val |>.comp continuous_subtype_val).subtype_mk _

theorem group_homogeneous {ι : Type*} (x : ι→K) :
    ∀ u v : sumGroup x, ∃ h : sumGroup x ≃ₜ sumGroup x,h u=v := by
  intro u v
  let p : sumGroup x := ⟨v.val+u.val,(sumGroup x).add_mem v.property u.property⟩
  refine ⟨groupTranslation x p,?_⟩
  apply Subtype.ext
  change (v.val+u.val)+u.val=v.val
  rw [add_assoc,add_self_K,add_zero]

def imageGroupHomeo {ι : Type*} (x : ι→K) (s : Par) :
    sumGroup x ≃ₜ (treeMap s '' finiteSums x : Set K) :=
  (treeHomeo s).subtype (by
    intro z
    change z∈finiteSums x ↔ treeMap s z∈treeMap s '' finiteSums x
    constructor
    · exact fun h => ⟨z,h,rfl⟩
    · rintro ⟨y,hy,he⟩
      exact (treeMap_injective s he) ▸ hy)

theorem image_homogeneous {ι : Type*} (x : ι→K) (s : Par) :
    ∀ u v : (treeMap s '' finiteSums x : Set K),
      ∃ h : (treeMap s '' finiteSums x : Set K) ≃ₜ (treeMap s '' finiteSums x : Set K), h u=v := by
  intro u v
  let f := imageGroupHomeo x s
  obtain ⟨g,hg⟩ := group_homogeneous x (f.symm u) (f.symm v)
  exact ⟨f.symm.trans (g.trans f),by simp [hg]⟩

theorem image_card (x : Index→K) (hx : Injective x) (s : Par) :
    #(treeMap s '' finiteSums x : Set K)=ℵ₁ := by
  have hlow : #Index≤#(treeMap s '' finiteSums x : Set K) :=
    Cardinal.mk_le_of_injective (f := fun α : Index =>
      (⟨treeMap s (x α),⟨x α,finiteSums_singleton x α,rfl⟩⟩ : (treeMap s '' finiteSums x : Set K)))
      (fun a b h => hx (treeMap_injective s (congrArg Subtype.val h)))
  let f : Finset Index→(treeMap s '' finiteSums x : Set K) :=
    fun F => ⟨treeMap s (∑ j∈F,x j),⟨_,⟨F,rfl⟩,rfl⟩⟩
  have hf : Surjective f := by
    rintro ⟨z,⟨y,⟨F,rfl⟩,rfl⟩⟩
    exact ⟨F,rfl⟩
  have hhigh := Cardinal.mk_le_of_surjective hf
  have : Infinite Index := Cardinal.aleph0_le_mk_iff.mp (by rw [index_card]; exact Cardinal.aleph0_lt_aleph_one.le)
  rw [Cardinal.mk_finset_of_infinite,index_card] at hhigh
  rw [index_card] at hlow
  exact le_antisymm hhigh hlow

abbrev TailCode := Σ m : ℕ, (Fin m→Bit) × Bit

def decodeTail (c : TailCode) : K :=
  fun k => if h : k<c.1 then c.2.1 ⟨k,h⟩ else c.2.2

theorem endpoints_countable : {x : K | ¬NonEndpoint x}.Countable := by
  classical
  apply (countable_range decodeTail).mono
  intro x hx
  change ¬NonEndpoint x at hx
  unfold NonEndpoint at hx
  push Not at hx
  obtain ⟨b,m,h⟩ := hx
  let c : TailCode := ⟨m,(fun i => x i),x m⟩
  refine ⟨c,funext fun k => ?_⟩
  by_cases hk : k<m
  · simp [decodeTail,c,hk]
  · have h₁ := h m le_rfl
    have h₂ := h k (Nat.le_of_not_gt hk)
    have he : x m=x k := by
      rcases bit_cases b with hb|hb
      · rw [hb] at h₁ h₂
        exact ((bit_cases (x m)).resolve_left h₁).trans ((bit_cases (x k)).resolve_left h₂).symm
      · rw [hb] at h₁ h₂
        exact ((bit_cases (x m)).resolve_right h₁).trans ((bit_cases (x k)).resolve_right h₂).symm
    simp [decodeTail,c,hk,he]

theorem bad_endpoints_countable (s : Par) : {x : K | ¬NonEndpoint (treeMap s x)}.Countable :=
  endpoints_countable.preimage (treeMap_injective s)

/-- Lex K is the actual Mathlib lexicographic linear order, endowed with
the product topology transported from K, not the pointwise order. -/
instance : TopologicalSpace (Lex K) := TopologicalSpace.induced ofLex inferInstance

def lexHomeo : K ≃ₜ Lex K where
  toEquiv := (toLex : K ≃ Lex K)
  continuous_toFun := continuous_induced_rng.mpr continuous_id
  continuous_invFun := continuous_induced_dom

abbrev LexSubset (E : Set K) := {x : Lex K // ofLex x ∈ E}

def lexSubsetHomeo (E : Set K) : E ≃ₜ LexSubset E :=
  lexHomeo.subtype (fun _ => Iff.rfl)

theorem lexSubset_val_cont (E : Set K) : Continuous (fun x : LexSubset E => ofLex x.val) :=
  lexHomeo.symm.continuous.comp continuous_subtype_val

/-- Lexicographic cylinders are convex. -/
theorem cylinder_convex {x y z w : K} {m : ℕ}
    (hy : y∈PiNat.cylinder x m) (hz : z∈PiNat.cylinder x m)
    (hyw : lexLT y w) (hwz : lexLT w z) : w∈PiNat.cylinder x m := by
  classical
  by_contra h
  have hne : w≠x := fun he => h (he.symm ▸ PiNat.self_mem_cylinder x m)
  let k := PiNat.firstDiff w x
  have hk : k<m := by
    by_contra! hh
    apply h
    exact PiNat.mem_cylinder_iff.mpr (fun j hj => PiNat.apply_eq_of_lt_firstDiff (hj.trans_le hh))
  have hp : ∀ j<k,w j=x j := fun j hj => PiNat.apply_eq_of_lt_firstDiff hj
  have hdiff := PiNat.apply_firstDiff_ne hne
  have hyy := PiNat.mem_cylinder_iff.mp hy
  have hzz := PiNat.mem_cylinder_iff.mp hz
  rcases (bit_ne_iff _ _).mp hdiff with ⟨hw,hx⟩|⟨hw,hx⟩
  · have hh : lexLT w y := lexLT_iff.mpr ⟨k,fun j hj => (hp j hj).trans (hyy j (hj.trans hk)).symm,
      hw,(hyy k hk).trans hx⟩
    exact (lt_asymm hyw) hh
  · have hh : lexLT z w := lexLT_iff.mpr ⟨k,fun j hj => (hzz j (hj.trans hk)).trans (hp j hj).symm,
      (hzz k hk).trans hx,hw⟩
    exact (lt_asymm hwz) hh

theorem cylinder_sides {E : Set K} (hd : Dense E) {x : K} (hx : NonEndpoint x) (m : ℕ) :
    ∃ y∈E, ∃ z∈E, y∈PiNat.cylinder x m ∧ z∈PiNat.cylinder x m ∧ lexLT y x ∧ lexLT x z := by
  classical
  obtain ⟨k,hk,hxk⟩ := hx 1 m
  obtain ⟨l,hl,hxl⟩ := hx 0 m
  let y := Function.update x k 0
  let z := Function.update x l 1
  have hy : y∈PiNat.cylinder x m := PiNat.mem_cylinder_iff.mpr
    (fun j hj => Function.update_of_ne (ne_of_lt (hj.trans_le hk)) _ _)
  have hz : z∈PiNat.cylinder x m := PiNat.mem_cylinder_iff.mpr
    (fun j hj => Function.update_of_ne (ne_of_lt (hj.trans_le hl)) _ _)
  have hyl : lexLT y x := lexLT_iff.mpr ⟨k,fun j hj => Function.update_of_ne (ne_of_lt hj) _ _,
    Function.update_self _ _ _,hxk⟩
  have hzl : lexLT x z := lexLT_iff.mpr ⟨l,fun j hj => (Function.update_of_ne (ne_of_lt hj) _ _).symm,
    hxl,Function.update_self _ _ _⟩
  let U := PiNat.cylinder x m ∩ {y | lexLT y x}
  let V := PiNat.cylinder x m ∩ {z | lexLT x z}
  have hoU : IsOpen U := (PiNat.isOpen_cylinder _ _ _).inter (isOpen_lex.preimage (continuous_id.prodMk continuous_const))
  have hoV : IsOpen V := (PiNat.isOpen_cylinder _ _ _).inter (isOpen_lex.preimage (continuous_const.prodMk continuous_id))
  obtain ⟨y',hy'U,hy'E⟩ := (dense_iff_inter_open.mp hd) U hoU ⟨y,hy,hyl⟩
  obtain ⟨z',hz'V,hz'E⟩ := (dense_iff_inter_open.mp hd) V hoV ⟨z,hz,hzl⟩
  exact ⟨y',hy'E,z',hz'E,hy'U.1,hz'V.1,hy'U.2,hz'V.2⟩

/-- The ordinary induced product topology on a dense endpoint-free set is
exactly the topology from its lexicographic linear ordering. -/
theorem subset_orderTopology (E : Set K) (hd : Dense E) (hE : ∀ x∈E,NonEndpoint x) :
    OrderTopology (LexSubset E) := by
  constructor
  apply le_antisymm
  · apply le_generateFrom
    rintro U ⟨a,rfl|rfl⟩
    · exact isOpen_lex.preimage (continuous_const.prodMk (lexSubset_val_cont E))
    · exact isOpen_lex.preimage ((lexSubset_val_cont E).prodMk continuous_const)
  · rw [TopologicalSpace.le_def]
    intro U hU
    obtain ⟨W',hW',rfl⟩ := isOpen_induced_iff.mp hU
    obtain ⟨W,hW,rfl⟩ := isOpen_induced_iff.mp hW'
    let _ : TopologicalSpace (LexSubset E) := Preorder.topology (LexSubset E)
    have : OrderTopology (LexSubset E) := ⟨rfl⟩
    change IsOpen ((fun x : LexSubset E => ofLex x.val) ⁻¹' W : Set (LexSubset E))
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    obtain ⟨V,⟨z,m,rfl⟩,hxm,hsub⟩ :=
      (PiNat.isTopologicalBasis_cylinders (fun _ => Bit)).exists_subset_of_mem_open hx hW
    have he : PiNat.cylinder (ofLex x.val) m=PiNat.cylinder z m := PiNat.mem_cylinder_iff_eq.mp hxm
    obtain ⟨y,hy,z',hz',hym,hzm,hyl,hzl⟩ := cylinder_sides hd (hE (ofLex x.val) x.property) m
    let y' : LexSubset E := ⟨toLex y,hy⟩
    let z'' : LexSubset E := ⟨toLex z',hz'⟩
    have hm : x∈Ioo y' z'' := ⟨hyl,hzl⟩
    apply mem_of_superset (isOpen_Ioo.mem_nhds hm)
    intro t ht
    apply hsub
    rw [← he]
    exact cylinder_convex hym hzm ht.1 ht.2

#print axioms image_homogeneous
#print axioms image_card
#print axioms subset_orderTopology

end HomogeneousEntanglement
