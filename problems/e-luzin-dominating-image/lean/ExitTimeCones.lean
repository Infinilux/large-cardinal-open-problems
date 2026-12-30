import CantorFatSets

/-! Each large closed nowhere dense set has an exit-time map on its
open complement. Every arbitrarily large exit-time region accumulates
onto the whole closed set. -/
namespace ELuzin
open Set Finset Function Filter MeasureTheory
open scoped ENNReal Topology BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable

def exitTime (n : ℕ) (x : Cantor) : ℕ :=
  if hx : x∈tiny n then Nat.find (cyl_basis (tiny_open n) hx) else 0

lemma exit_spec {n : ℕ} {x : Cantor} (hx : x∈tiny n) :
    cyl x (exitTime n x)⊆tiny n := by
  rw [exitTime,dite_eq_left hx]
  exact Nat.find_spec (cyl_basis (tiny_open n) hx)

lemma exit_le_of_subset {n m : ℕ} {x : Cantor} (h : cyl x m⊆tiny n) :
    exitTime n x≤m := by
  have hx := h (self_mem_cyl x m)
  rw [exitTime,dite_eq_left hx]
  exact Nat.find_min' (cyl_basis (tiny_open n) hx) h

lemma exit_stable {n : ℕ} {x y : Cantor} (hx : x∈tiny n)
    (hy : y∈cyl x (exitTime n x)) :
    y∈tiny n ∧ exitTime n y=exitTime n x := by
  have hy' := exit_spec hx hy
  have he := cyl_eq_of_mem hy
  have hle : exitTime n y≤exitTime n x := exit_le_of_subset (he ▸ exit_spec hx)
  have hym : y∈cyl x (exitTime n y) := cyl_antitone x hle hy
  have hxle : exitTime n x≤exitTime n y :=
    exit_le_of_subset ((cyl_eq_of_mem hym) ▸ exit_spec hy')
  exact ⟨hy',le_antisymm hle hxle⟩

def V (n m : ℕ) : Set Cantor := {x | x∈tiny n ∧ m≤exitTime n x}

lemma V_open (n m : ℕ) : IsOpen (V n m) := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  have h := (cyl_open x (exitTime n x)).mem_nhds (self_mem_cyl _ _)
  apply mem_of_superset h
  intro y hy
  obtain ⟨hy',he⟩ := exit_stable hx.1 hy
  exact ⟨hy',he.symm ▸ hx.2⟩

lemma fat_subset_closure_V (n m : ℕ) : fat n⊆closure (V n m) := by
  intro x hx
  rw [mem_closure_iff]
  intro U hU hxU
  obtain ⟨k,hk⟩ := cyl_basis hU hxU
  let q := max k m
  obtain ⟨y,hy,hyU⟩ := (dense_iff_inter_open.1 (tiny_dense n))
    (cyl x q) (cyl_open _ _) ⟨x,self_mem_cyl _ _⟩
  have hlarge : q<exitTime n y := by
    by_contra! hle
    have hy' := cyl_antitone x hle hy
    have he := cyl_eq_of_mem hy'
    have hxy : x∈cyl y (exitTime n y) := he.symm ▸ self_mem_cyl _ _
    exact hx (exit_spec hyU hxy)
  exact ⟨y,hk (cyl_antitone x (le_max_left _ _) hy),hyU,(le_max_right _ _).trans hlarge.le⟩

lemma V_nonempty (n m : ℕ) : (V n m).Nonempty := by
  obtain ⟨x,hx⟩ := fat_nonempty n
  have hc := fat_subset_closure_V n m hx
  exact (Set.nonempty_iff_ne_empty.2 (fun h => by rw [h,closure_empty] at hc; exact hc))

def goodDomain : Set Grid := {x | ∀ n, x n∈tiny n}

def cone (g : ℕ→ℕ) : Set Grid := Set.univ.pi (fun n => V n (g n))

lemma cone_nonempty (g : ℕ→ℕ) : (cone g).Nonempty := by
  exact Set.pi_nonempty_iff.2 (fun n => let ⟨x,hx⟩ := V_nonempty n (g n); ⟨x,fun _ => hx⟩)

lemma cone_gdelta (g : ℕ→ℕ) : IsGδ (cone g) := by
  have he : cone g=⋂ n : ℕ,(fun x : Grid => x n) ⁻¹' V n (g n) := by
    ext x; simp [cone]
  rw [he]
  exact IsGδ.iInter fun n => ((V_open n (g n)).preimage (continuous_apply n)).isGδ

lemma cone_sub_good (g : ℕ→ℕ) : cone g⊆goodDomain := fun _ hx n => (hx n (mem_univ n)).1

def domMap (x : Grid) : ℕ→ℕ := fun n => exitTime n (x n)

lemma cone_dominates {g : ℕ→ℕ} {x : Grid} (hx : x∈cone g) :
    ∀ n,g n≤domMap x n := fun n => (hx n (mem_univ n)).2

lemma exit_continuous (n : ℕ) : Continuous (fun x : tiny n => exitTime n x.val) := by
  rw [continuous_iff_continuousAt]
  intro x
  apply tendsto_const_nhds.congr'
  have h := ((cyl_open x.val (exitTime n x.val)).preimage continuous_subtype_val).mem_nhds
    (show x.val∈cyl x.val (exitTime n x.val) from self_mem_cyl _ _)
  filter_upwards [h] with y hy
  exact (exit_stable x.property hy).2.symm

lemma domMap_continuous : Continuous (fun x : goodDomain => domMap x.val) := by
  apply continuous_pi
  intro n
  exact (exit_continuous n).comp (((continuous_apply n).comp continuous_subtype_val).subtype_mk
    (fun (x : goodDomain) => x.property n))

lemma exit_measurable (n : ℕ) : Measurable (exitTime n) := by
  classical
  apply measurable_to_countable'
  intro k
  let U := {x : Cantor | x∈tiny n ∧ exitTime n x=k}
  have hu : IsOpen U := by
    rw [isOpen_iff_mem_nhds]
    intro x hx
    apply mem_of_superset ((cyl_open x (exitTime n x)).mem_nhds (self_mem_cyl _ _))
    intro y hy
    exact ⟨(exit_stable hx.1 hy).1,(exit_stable hx.1 hy).2.trans hx.2⟩
  have he : (exitTime n) ⁻¹' {k} = U∪(if k=0 then fat n else ∅) := by
    ext x
    change exitTime n x=k ↔ _
    by_cases hx : x∈tiny n
    · by_cases hk : k=0 <;> simp [U,hx,hk,fat]
    · by_cases hk : k=0
      · simp [U,exitTime,hx,hk,fat]
      · simp [U,exitTime,hx,hk,Ne.symm hk]
  rw [he]
  exact hu.measurableSet.union (by
    split_ifs
    · exact (fat_closed n).measurableSet
    · exact MeasurableSet.empty)

lemma domMap_measurable : Measurable domMap :=
  Measurable.of_eval (fun n => (exit_measurable n).comp (measurable_pi_apply n))

#print axioms fat_subset_closure_V
#print axioms domMap_continuous
#print axioms domMap_measurable
end
end ELuzin
