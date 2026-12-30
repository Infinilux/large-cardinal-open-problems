import KiharaNgDensity
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Analysis.PSeries

namespace KiharaNg
open Set Classical
open scoped ENNReal BigOperators

noncomputable def Mass (w : ℕ→ℝ≥0∞) (A : Set ℕ) : ℝ≥0∞ := ∑' x : A, w x

theorem mass_mono (w : ℕ→ℝ≥0∞) {A B : Set ℕ} (h : A⊆B) : Mass w A ≤ Mass w B :=
  tsum_mono_subtype w h

theorem mass_finset (w : ℕ→ℝ≥0∞) (A : Finset ℕ) : Mass w (A : Set ℕ) = ∑ x∈A, w x :=
  Finset.tsum_subtype A w

theorem mass_finite (w : ℕ→ℝ≥0∞) (hw : ∀ n, w n < ⊤) {A : Set ℕ} (hA : A.Finite) : Mass w A < ⊤ := by
  rw [← hA.coe_toFinset,mass_finset]
  exact ENNReal.sum_lt_top.mpr (fun n _ => hw n)

theorem mass_univ (w : ℕ→ℝ≥0∞) : Mass w univ = ∑' n, w n := tsum_univ w

theorem mass_union_le (w : ℕ→ℝ≥0∞) (A B : Set ℕ) : Mass w (A∪B) ≤ Mass w A + Mass w B :=
  tsum_union_le w A B

noncomputable def summableIdeal (w : ℕ→ℝ≥0∞) (hw : ∀ n, w n < ⊤) (hdiv : ∑' n, w n = ⊤) : IdealOn ℕ where
  small := fun A => Mass w A < ⊤
  finite := mass_finite w hw
  mono := fun h hB => (mass_mono w h).trans_lt hB
  union := fun hA hB => (mass_union_le w _ _).trans_lt (ENNReal.add_lt_top.mpr ⟨hA,hB⟩)
  proper := by rw [mass_univ,hdiv]; exact lt_irrefl _

theorem mass_tail_top {w : ℕ→ℝ≥0∞} (hw : ∀ n, w n < ⊤) (hdiv : ∑' n, w n = ⊤)
    (L : ℕ) : Mass w {n | L≤n} = ⊤ := by
  by_contra h
  have hA := mass_finite w hw (Set.finite_lt_nat L)
  have hB : Mass w {n | L≤n} < ⊤ := lt_top_iff_ne_top.mpr h
  have heq : ({n | n<L}∪{n | L≤n}:Set ℕ) = univ := by ext n; simp; omega
  have h' := (mass_union_le w {n | n<L} {n | L≤n}).trans_lt (ENNReal.add_lt_top.mpr ⟨hA,hB⟩)
  rw [heq,mass_univ,hdiv] at h'
  exact lt_irrefl _ h'

theorem mass_pushforward (w : ℕ→ℝ≥0∞) (g : ℕ→ℕ) (A : Set ℕ) :
    Mass (fun n => Mass w (g ⁻¹' {n})) A = Mass w (g ⁻¹' A) := by
  classical
  let f : (g ⁻¹' A) → A := fun x => ⟨g x,x.property⟩
  have he (n : A) : (∑' x : f ⁻¹' {n}, w x.val.val) = Mass w (g ⁻¹' {n.val}) := by
    let e : (f ⁻¹' {n}) ≃ (g ⁻¹' {n.val}) := {
      toFun := fun x => ⟨x.val.val, congrArg Subtype.val (show f x.val = n from x.property)⟩
      invFun := fun x => ⟨⟨x.val,by have h : g x.val=n.val := x.property; simp [h,n.property]⟩,by
        change f _ = n
        apply Subtype.ext
        exact x.property⟩
      left_inv := fun x => by ext; rfl
      right_inv := fun x => by ext; rfl }
    exact tsum_comp_eq_tsum_of_equiv e (fun x => w x.val)
  change (∑' n : A, Mass w (g ⁻¹' {n.val})) = ∑' x : g ⁻¹' A, w x.val
  simp_rw [← he]
  exact tsum_fiberwise (fun (x : g ⁻¹' A) => w x.val) f

theorem mass_preimages_top (w : ℕ→ℝ≥0∞) (g : ℕ→ℕ) (hdiv : ∑' n, w n = ⊤) :
    ∑' n, Mass w (g ⁻¹' {n}) = ⊤ := by
  rw [← mass_univ, mass_pushforward, preimage_univ,mass_univ,hdiv]

/-- For any positive modulus, a divergent tail contains a divergent
    residue class, and hence a finite block of mass at least one. -/
theorem exists_mass_block {w : ℕ→ℝ≥0∞} (hw : ∀ n, w n < ⊤) (hdiv : ∑' n, w n = ⊤)
    (k L : ℕ) (hk : 0<k) : ∃ (F : Finset ℕ) (R r : ℕ), L < R ∧
      (∀ x∈F, L≤x ∧ x<R ∧ x%k=r) ∧ (1 : ℝ≥0∞) ≤ ∑ x∈F, w x := by
  classical
  let S : Fin k → Set ℕ := fun r => {x | L≤x ∧ x%k=r.val}
  have hcover : (⋃ r, S r) = {x | L≤x} := by
    ext x
    constructor
    · rintro hx
      obtain ⟨r,hr⟩ := mem_iUnion.mp hx
      exact hr.1
    · intro hx
      exact mem_iUnion.mpr ⟨⟨x%k,Nat.mod_lt _ hk⟩,hx,rfl⟩
  have hmass := tsum_iUnion_le_sum w S
  change Mass w (⋃ r, S r) ≤ ∑ r, Mass w (S r) at hmass
  rw [hcover,mass_tail_top hw hdiv L] at hmass
  have hex : ∃ r, Mass w (S r) = ⊤ := by
    by_contra! h
    have hsum : ∑ r : Fin k, Mass w (S r) < ⊤ := ENNReal.sum_lt_top.mpr (fun r _ => lt_top_iff_ne_top.mpr (h r))
    exact (not_le_of_gt hsum) hmass
  obtain ⟨r,hr⟩ := hex
  unfold Mass at hr
  rw [tsum_eq_iSup_sum] at hr
  obtain ⟨s,hs⟩ : ∃ s : Finset (S r), (1:ℝ≥0∞)<∑ i∈s, w i := by
    by_contra! h
    have := iSup_le h
    rw [hr] at this
    exact (not_le_of_gt ENNReal.one_lt_top) this
  let F : Finset ℕ := s.map ⟨Subtype.val,Subtype.val_injective⟩
  obtain ⟨R,hR⟩ := F.exists_nat_subset_range
  refine ⟨F,max R (L+1),r.val,by omega,?_,?_⟩
  · intro x hx
    obtain ⟨y,hy,hxy⟩ := Finset.mem_map.mp hx
    have hxy' : y.val=x := hxy
    subst x
    have hxR := Finset.mem_range.mp (hR hx)
    exact ⟨y.property.1,hxR.trans_le (le_max_left _ _),y.property.2⟩
  · dsimp [F]
    rw [Finset.sum_map]
    exact hs.le

end KiharaNg
