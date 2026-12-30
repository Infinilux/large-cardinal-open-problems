import WAPGlobalCert
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max

open Set Function
open scoped Classical BigOperators
namespace HiddenClique
noncomputable section

/-- All cliques of size at least three in a given finite label set. -/
def cliques (D : Finset ℕ) : Finset (Finset ℕ) := D.powerset.filter (fun R => 3≤R.card ∧ Clique H R)

theorem mem_cliques {D R : Finset ℕ} : R∈cliques D ↔ R⊆D ∧ 3≤R.card ∧ Clique H R := by simp [cliques]

/-- Uniform weak homogeneity of the visible reduct in its exact
finite-labelled form. A bound is provided on the witness size. -/
def UniformWeak : Prop := ∃ bound : ℕ → ℕ, ∀ A : Finset ℕ, ∃ B : Finset ℕ,
    A⊆B ∧ B.card≤bound A.card ∧
    ∀ f : Equiv.Perm ℕ, VisiblePres H H f B →
      ∃ g : Equiv.Perm ℕ, VisiblePres H H g Set.univ ∧ ∀ x∈A, g x=f x

/-- Uniform witness: attach one certificate per clique of A. The size
bound n+n*2^n is sufficient. -/
theorem uniform_weak : UniformWeak := by
  refine ⟨fun n => n+n*(2^n),?_⟩
  intro A
  let C := cliques A
  have hc (R : ↥C) : ∃ z : Fin R.val.card ↪ ℕ,
      Cert H (enumeration R.val) z (decide (H.P (range (enumeration R.val)))) := by
    have hR := mem_cliques.mp R.property
    exact H_certifies _ hR.2.1 (by rw [enumeration_range]; exact hR.2.2)
  choose z hz using hc
  let marker (R : ↥C) : Finset ℕ := Finset.univ.image (z R)
  let W : Finset ℕ := Finset.univ.biUnion marker
  let B := A∪W
  have hmark (R : ↥C) : (marker R).card≤A.card := by
    rw [Finset.card_image_of_injective _ (z R).injective,Finset.card_univ,Fintype.card_fin]
    exact Finset.card_le_card (mem_cliques.mp R.property).1
  have hW : W.card ≤ A.card*(2^A.card) := by
    have h := Finset.card_biUnion_le_card_mul (Finset.univ : Finset ↥C) marker A.card (fun R _ => hmark R)
    have hC : C.card≤2^A.card := by rw [←Finset.card_powerset]; exact Finset.card_filter_le _ _
    simp only [Finset.card_univ,Fintype.card_coe] at h
    exact h.trans (by rw [mul_comm A.card]; exact Nat.mul_le_mul_right _ hC)
  refine ⟨B,Finset.subset_union_left,(Finset.card_union_le _ _).trans (Nat.add_le_add_left hW _),?_⟩
  intro f hf
  have hAB : (↑A : Set ℕ)⊆B := Finset.subset_union_left
  have hp : Pres H H f A := by
    refine ⟨⟨fun x hx y hy => hf.G x (hAB hx) y (hAB hy),fun x hx y hy => hf.S x (hAB hx) y (hAB hy),
      fun x hx y hy => hf.T x (hAB hx) y (hAB hy),fun x hx => hf.U x (hAB hx)⟩,?_⟩
    intro R hR
    have hfin := A.finite_toSet.subset hR
    by_cases hg : 3≤R.ncard ∧ Clique H R
    · let k : ↥C := ⟨hfin.toFinset,mem_cliques.mpr ⟨by
          intro x hx; exact hR (hfin.mem_toFinset.mp hx),by simpa [Set.ncard_eq_toFinset_card R hfin] using hg.1,by
          rw [hfin.coe_toFinset]; exact hg.2⟩⟩
      have hkr : range (enumeration k.val)=R := (enumeration_range k.val).trans hfin.coe_toFinset
      have hsub : range (enumeration k.val) ∪ range (z k) ⊆ (↑B : Set ℕ) := by
        intro x hx
        rcases hx with hx|⟨i,rfl⟩
        · rw [hkr] at hx; exact hAB (hR hx)
        · apply Finset.mem_union_right
          exact Finset.mem_biUnion.mpr ⟨k,Finset.mem_univ _,Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩
      have hcert := (hz k).map f hf hsub
      have hval := H_valid.rule _ _ _ hcert
      have hfr : range ((enumeration k.val).trans f.toEmbedding)=f '' R := by rw [←hkr]; ext x; simp [range_comp]
      rw [hfr,hkr,decide_eq_true_eq] at hval
      exact hval.symm
    · apply iff_of_false
      · intro h; exact hg (H_valid.support _ h).2
      · intro h
        obtain ⟨_,hcard,hcl⟩ := H_valid.support _ h
        apply hg
        rw [Set.ncard_image_of_injective _ f.injective] at hcard
        exact ⟨hcard,fun x hx y hy hne => (hf.G x (hAB (hR hx)) y (hAB (hR hy))).mpr
          (hcl (f x) (mem_image_of_mem _ hx) (f y) (mem_image_of_mem _ hy) (fun he => hne (f.injective he)))⟩
  obtain ⟨g,hg,he⟩ := PartialIso.homogeneous A f hp
  exact ⟨g,hg.toVisiblePres,he⟩

/-- A finite triangle with no certificate witnesses to start from. -/
def triangle : Condition := by
  let D : Finset ℕ := {0,1,2}
  let d : Data ℕ := ⟨fun x y => x∈D ∧ y∈D ∧ x≠y,fun _ _ => False,fun _ _ => False,fun _ => False,fun _ => False⟩
  exact ⟨D,d,⟨fun h => ⟨h.1,h.2.1⟩,fun h => h.elim,fun h => h.elim,fun h => h.elim,fun h => h.elim⟩,
    ⟨fun {_ _} h => ⟨h.2.1,h.1,h.2.2.symm⟩,fun _ h => h.2.2 rfl,fun _ h => h.elim,fun _ _ _ h =>
      (h.cycle ⟨0,by have := h.size; omega⟩).elim⟩⟩

theorem H_triangle : ∃ A : Finset ℕ, 3≤A.card ∧ Clique H A := by
  obtain ⟨e,he⟩ := H_universal triangle
  let A := (Condition.perm triangle e).dom
  have hcard : A.card=3 := by change (({0,1,2} : Finset ℕ).image e).card=3; rw [Finset.card_image_of_injective _ e.injective]; decide
  refine ⟨A,by omega,?_⟩
  intro x hx y hy hne
  apply (he.G x hx y hy).mpr
  change e.symm x∈({0,1,2} : Finset ℕ) ∧ e.symm y∈({0,1,2} : Finset ℕ) ∧ e.symm x≠e.symm y
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hy
  simpa using (show a∈({0,1,2} : Finset ℕ) ∧ b∈({0,1,2} : Finset ℕ) ∧ a≠b from ⟨ha,hb,fun h => hne (congrArg e h)⟩)

/-- Failure of cofinal homogeneity in the source sense. -/
def NotCofinal : Prop := ∃ A : Finset ℕ, ∀ B : Finset ℕ, A⊆B → ∃ f : Equiv.Perm ℕ,
    VisiblePres H H f B ∧ ¬∃ g : Equiv.Perm ℕ, VisiblePres H H g Set.univ ∧ ∀ x∈B, g x=f x

/-- A largest clique in B cannot already carry a certificate in B,
since the certificate would give a larger clique. -/
theorem largest_uncertified {B R : Finset ℕ} (_hR : R∈cliques B)
    (hmax : ∀ X∈cliques B, X.card≤R.card) :
    ∀ {n} (r z : Fin n ↪ ℕ) b, Cert (restrict H B) r z b → range r≠(↑R : Set ℕ) := by
  intro n r z b hc he
  let X := Finset.univ.image r ∪ Finset.univ.image z
  have hX : (↑X : Set ℕ)=range r∪range z := by ext x; simp [X]
  have hsub : X⊆B := by have h := hc.subset_of_supported (restrict_supported H B); rw [←hX] at h; exact h
  have hcl : Clique H X := by rw [hX]; exact hc.clique.transfer (restrict_agree H B) (hc.subset_of_supported (restrict_supported H B))
  have hdis : Disjoint (Finset.univ.image r) (Finset.univ.image z) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    exact Set.disjoint_left.mp hc.separate (by simpa using hx) (by simpa using hy)
  have hcard : X.card=n+n := by rw [Finset.card_union_of_disjoint hdis,Finset.card_image_of_injective _ r.injective,Finset.card_image_of_injective _ z.injective]; simp
  have hRcard : R.card=n := by
    have h := Set.ncard_range_of_injective r.injective
    rw [he] at h
    simpa using h
  have hmem : X∈cliques B := mem_cliques.mpr ⟨hsub,by rw [hcard]; have := hc.size; omega,hcl⟩
  have hn := hmax X hmem
  rw [hcard,hRcard] at hn
  have := hc.size
  omega

/-- The visible reduct is not cofinally homogeneous: flip a largest
clique's uncertified bit and realize the resulting legal diagram. -/
theorem not_cofinal : NotCofinal := by
  obtain ⟨A,hA,hAcl⟩ := H_triangle
  refine ⟨A,?_⟩
  intro B hAB
  have hA' : A∈cliques B := mem_cliques.mpr ⟨hAB,hA,hAcl⟩
  obtain ⟨R,hR,hmax⟩ := Finset.exists_max_image (cliques B) Finset.card ⟨A,hA'⟩
  have hR' := mem_cliques.mp hR
  let d := restrict H B
  have hD : Supported d B := restrict_supported _ _
  have hd : Valid d := valid_restrict H_valid B
  have hcl : Clique d R := hR'.2.2.transfer (restrict_agree H B).symm hR'.1
  have hcard : 3≤(↑R : Set ℕ).ncard := by simpa using hR'.2.1
  let d' := flipBit d (↑R : Set ℕ)
  have hs : Supported d' B := ⟨hD.G,hD.S,hD.T,hD.U,by
    intro X hx
    by_cases he : X=(↑R : Set ℕ)
    · exact he.symm ▸ hR'.1
    · exact hD.P (by simpa [d',flipBit,he] using hx)⟩
  have hv : Valid d' := valid_flip hd R.finite_toSet hcard hcl (largest_uncertified hR hmax)
  let q : Condition := ⟨B,d',hs,hv⟩
  obtain ⟨f,hf⟩ := H_universal q
  have he : Agree H (permute d' f) (f '' ↑B) := by
    rw [Condition.perm_dom] at hf
    exact hf
  have hp := pres_of_agree_perm f (↑B : Set ℕ) he
  refine ⟨f,?_ ,?_⟩
  · exact ⟨fun x hx y hy => ((restrict_agree H B).G x hx y hy).symm.trans (hp.G x hx y hy),
      fun x hx y hy => ((restrict_agree H B).S x hx y hy).symm.trans (hp.S x hx y hy),
      fun x hx y hy => ((restrict_agree H B).T x hx y hy).symm.trans (hp.T x hx y hy),
      fun x hx => ((restrict_agree H B).U x hx).symm.trans (hp.U x hx)⟩
  · rintro ⟨g,hg,hgf⟩
    have hgp := visible_auto_hidden g hg
    have heq : g '' (↑R : Set ℕ)=f '' ↑R := Set.image_congr (fun x hx => hgf x (hR'.1 hx))
    have hP := hgp.P (↑R : Set ℕ) (Set.subset_univ _)
    rw [heq] at hP
    have hP' := hp.P (↑R : Set ℕ) hR'.1
    change (if (↑R : Set ℕ)=↑R then ¬d.P ↑R else d.P ↑R) ↔ H.P (f '' ↑R) at hP'
    rw [ite_eq_left rfl] at hP'
    have he := (restrict_agree H B).P (↑R : Set ℕ) hR'.1
    tauto

#print axioms uniform_weak
#print axioms not_cofinal
end
end HiddenClique
