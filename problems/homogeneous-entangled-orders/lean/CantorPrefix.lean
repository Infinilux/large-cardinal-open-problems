import Mathlib.Topology.MetricSpace.PiNat
import Mathlib.Topology.Instances.ZMod
import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Order.PiLex
import Mathlib.SetTheory.Cardinal.Aleph
import Mathlib.SetTheory.Cardinal.Continuum
import Mathlib.Tactic

noncomputable section
open Set Filter Function Topology TopologicalSpace
open scoped BigOperators Cardinal Ordinal Pointwise

namespace HomogeneousEntanglement

abbrev Bit := ZMod 2
abbrev K := ℕ → Bit
abbrev Par := List Bit → Bit
abbrev Tup (n : ℕ) := Fin n → K

-- The alphabet order 0<1 is the usual order on the two residues.
instance bitOrder : LinearOrder Bit := inferInstanceAs (LinearOrder (Fin 2))

theorem bit_cases (b : Bit) : b = 0 ∨ b = 1 := by
  have h := ZMod.val_lt b
  have h' : b.val=0 ∨ b.val=1 := by omega
  rcases h' with h'|h'
  · exact Or.inl (ZMod.val_injective _ (by simpa using h'))
  · exact Or.inr (ZMod.val_injective _ (by change b.val=1; exact h'))

theorem bit_add_self (b : Bit) : b+b=0 := by
  rcases bit_cases b with rfl|rfl <;> decide

theorem bit_ne_iff (x y : Bit) : x ≠ y ↔ (x=0 ∧ y=1) ∨ (x=1 ∧ y=0) := by
  rcases bit_cases x with rfl|rfl <;> rcases bit_cases y with rfl|rfl <;> decide

theorem bit_lt_iff (x y : Bit) : x < y ↔ x=0 ∧ y=1 := by
  rcases bit_cases x with rfl|rfl <;> rcases bit_cases y with rfl|rfl <;> decide

theorem add_self_K (x : K) : x+x=0 := by
  ext n
  exact bit_add_self _

def lexLT (x y : K) : Prop := toLex x < toLex y

theorem lexLT_iff {x y : K} : lexLT x y ↔
    ∃ k, (∀ j < k, x j = y j) ∧ x k = 0 ∧ y k = 1 := by
  change Pi.Lex (· < ·) (· < ·) x y ↔ _
  simp only [Pi.Lex, bit_lt_iff]

theorem isOpen_lex : IsOpen {z : K × K | lexLT z.1 z.2} := by
  have he : {z : K × K | lexLT z.1 z.2} =
    ⋃ k : ℕ, ((⋂ j : Fin k, {z : K × K | z.1 j = z.2 j}) ∩
      {z : K × K | z.1 k = 0} ∩ {z : K × K | z.2 k = 1}) := by
    ext z
    simp only [mem_ofPred_eq, lexLT_iff, mem_iUnion, mem_inter_iff, mem_iInter]
    constructor
    · rintro ⟨k,h,ha,hb⟩
      exact ⟨k, ⟨fun j => h j j.isLt, ha⟩, hb⟩
    · rintro ⟨k, ⟨h,ha⟩,hb⟩
      exact ⟨k, fun j hj => h ⟨j,hj⟩,ha,hb⟩
  rw [he]
  refine isOpen_iUnion fun k => (isOpen_iInter_of_finite ?_).inter (?_ : IsOpen {z : K × K | z.1 k = 0}) |>.inter ?_
  · intro j
    exact (isOpen_discrete (s := {p : Bit × Bit | p.1 = p.2})).preimage
      (((show Continuous (fun x : K => x j) from continuous_apply (j : ℕ)).comp continuous_fst).prodMk ((show Continuous (fun x : K => x j) from continuous_apply (j : ℕ)).comp continuous_snd))
  · exact (isOpen_discrete (s := ({0} : Set Bit))).preimage ((show Continuous (fun x : K => x k) from continuous_apply k).comp continuous_fst)
  · exact (isOpen_discrete (s := ({1} : Set Bit))).preimage ((show Continuous (fun x : K => x k) from continuous_apply k).comp continuous_snd)

/-- Simultaneous finite prefix condition, using the genuine product topology. -/
def box {n : ℕ} (x : Tup n) (m : ℕ) : Set (Tup n) :=
  {y | ∀ i j, j < m → y i j = x i j}

theorem box_open {n} (x : Tup n) (m : ℕ) : IsOpen (box x m) := by
  have : box x m = ⋂ i : Fin n, (fun y : Tup n => y i) ⁻¹' PiNat.cylinder (x i) m := by
    ext y
    simp [box, PiNat.mem_cylinder_iff]
  rw [this]
  exact isOpen_iInter_of_finite fun i =>
    (PiNat.isOpen_cylinder _ _ _).preimage (continuous_apply i)

theorem self_box {n} (x : Tup n) (m : ℕ) : x ∈ box x m := by
  intro i j _
  rfl

theorem box_mono {n} (x : Tup n) {m k : ℕ} (h : m ≤ k) : box x k ⊆ box x m := by
  intro y hy i j hj
  exact hy i j (hj.trans_le h)

theorem exists_box {n} {U : Set (Tup n)} (hU : IsOpen U) {x : Tup n} (hx : x ∈ U) :
    ∃ m, box x m ⊆ U := by
  obtain ⟨I,v,hv,hsub⟩ := isOpen_pi_iff.mp hU x hx
  have hex (i : I) : ∃ m, PiNat.cylinder (x i) m ⊆ v i := by
    obtain ⟨W,⟨z,m,rfl⟩,hmem,hsub⟩ :=
      (PiNat.isTopologicalBasis_cylinders (fun _ => Bit)).exists_subset_of_mem_open
        (hv i i.property).2 (hv i i.property).1
    exact ⟨m, (PiNat.mem_cylinder_iff_eq.mp hmem).symm ▸ hsub⟩
  choose m hm using hex
  let M := I.attach.sup m
  refine ⟨M, fun y hy => hsub ?_⟩
  intro i hi
  exact hm ⟨i,hi⟩ (fun j hj => hy i j (hj.trans_le (Finset.le_sup (f := m) (Finset.mem_attach _ _))))

/-- A bit at each finite input word determines an automorphism of the binary prefix tree. -/
def treeMap (s : Par) (x : K) : K := fun n => x n + s (PiNat.res x n)

instance : ContinuousAdd Bit where
  continuous_add := continuous_of_discreteTopology

instance : ContinuousMul Bit where
  continuous_mul := continuous_of_discreteTopology

theorem treeMap_continuous : Continuous (fun z : Par × K => treeMap z.1 z.2) := by
  apply continuous_pi (fun n => ?_)
  change Continuous (fun z : Par × K => z.2 n + z.1 (PiNat.res z.2 n))
  apply Continuous.add ((show Continuous (fun x : K => x n) from continuous_apply n).comp continuous_snd)
  -- The evaluation index is locally constant.
  apply continuous_def.mpr
  intro U hU
  apply isOpen_prod_iff.mpr
  intro s x hx
  refine ⟨(fun s' : Par => s' (PiNat.res x n)) ⁻¹' U, PiNat.cylinder x n,
    hU.preimage (show Continuous (fun s' : Par => s' (PiNat.res x n)) from continuous_apply _), PiNat.isOpen_cylinder _ _ _, hx,
    PiNat.self_mem_cylinder _ _, ?_⟩
  intro z hz
  change z.1 (PiNat.res z.2 n) ∈ U
  rw [PiNat.res_eq_res.mpr (PiNat.mem_cylinder_iff.mp hz.2)]
  exact hz.1

theorem treeMap_injective (s : Par) : Injective (treeMap s) := by
  intro x y h
  by_contra hxy
  let k := PiNat.firstDiff x y
  have he : PiNat.res x k = PiNat.res y k :=
    PiNat.res_eq_res.mpr (fun _ hj => PiNat.apply_eq_of_lt_firstDiff hj)
  have hh := congrFun h k
  change x k + s (PiNat.res x k) = y k + s (PiNat.res y k) at hh
  rw [he] at hh
  exact PiNat.apply_firstDiff_ne hxy (add_right_cancel hh)

def inverseWord (s : Par) (y : K) : ℕ → List Bit
  | 0 => []
  | n+1 => (y n + s (inverseWord s y n)) :: inverseWord s y n

def inverseTree (s : Par) (y : K) : K :=
  fun n => y n + s (inverseWord s y n)

theorem inverseWord_eq (s : Par) (y : K) (n : ℕ) :
    PiNat.res (inverseTree s y) n = inverseWord s y n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [PiNat.res_succ, inverseWord, ih]
    rfl

theorem treeMap_surjective (s : Par) : Surjective (treeMap s) := by
  intro y
  refine ⟨inverseTree s y, funext fun n => ?_⟩
  simp only [treeMap, inverseTree, inverseWord_eq, add_assoc, bit_add_self, add_zero]

def treeHomeo (s : Par) : K ≃ₜ K :=
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (treeMap s) ⟨treeMap_injective s, treeMap_surjective s⟩)
    (treeMap_continuous.comp (continuous_const.prodMk continuous_id))

@[simp] theorem treeHomeo_apply (s : Par) (x : K) : treeHomeo s x = treeMap s x := rfl

/-- The first differing coordinate of a pair is unchanged by treeMap. -/
theorem treeMap_first_sign {s : Par} {x y : K} {k : ℕ}
    (hpre : ∀ j<k,x j=y j) (hx : x k+s (PiNat.res x k)=0)
    (hy : y k+s (PiNat.res x k)=1) :
    lexLT (treeMap s x) (treeMap s y) := by
  apply lexLT_iff.mpr
  refine ⟨k,fun j hj => ?_,hx,?_⟩
  · change x j+s (PiNat.res x j)=y j+s (PiNat.res y j)
    rw [hpre _ hj, PiNat.res_eq_res.mpr (fun _ ht => hpre _ (ht.trans hj))]
  · change y k+s (PiNat.res y k)=1
    rw [← PiNat.res_eq_res.mpr (fun _ hj => hpre _ hj)]
    exact hy

#print axioms treeHomeo
#print axioms treeMap_first_sign

end HomogeneousEntanglement
