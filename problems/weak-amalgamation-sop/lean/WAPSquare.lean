import WAPFourGlue

open FirstOrder FirstOrder.Language Set Function
open scoped FirstOrder Classical
namespace HiddenClique
noncomputable section

/-- Agreement of induced structures is preserved under composition. -/
theorem Pres.comp {A B C : Type} {d : Data A} {e : Data B} {h : Data C} {f : A→B} {g : B→C}
    {D : Set A} {E : Set B} (h₁ : Pres d e f D) (h₂ : Pres e h g E) (hf : f '' D⊆E) : Pres d h (g ∘ f) D := by
  refine ⟨⟨?_,?_,?_,?_⟩,?_⟩
  · intro x hx y hy; exact (h₁.G x hx y hy).trans (h₂.G _ (hf (mem_image_of_mem _ hx)) _ (hf (mem_image_of_mem _ hy)))
  · intro x hx y hy; exact (h₁.S x hx y hy).trans (h₂.S _ (hf (mem_image_of_mem _ hx)) _ (hf (mem_image_of_mem _ hy)))
  · intro x hx y hy; exact (h₁.T x hx y hy).trans (h₂.T _ (hf (mem_image_of_mem _ hx)) _ (hf (mem_image_of_mem _ hy)))
  · intro x hx; exact (h₁.U x hx).trans (h₂.U _ (hf (mem_image_of_mem _ hx)))
  · intro Q hQ; rw [Set.image_comp]; exact (h₁.P Q hQ).trans (h₂.P _ ((Set.image_mono hQ).trans hf))

theorem pres_agree {A : Type} {d e : Data A} {D : Set A} (h : Agree d e D) : Pres d e id D := by
  exact ⟨⟨h.G,h.S,h.T,h.U⟩,fun Q hQ => by simpa only [Set.image_id] using h.P Q hQ⟩

theorem Pres.congr {A B : Type} {d : Data A} {e : Data B} {f g : A→B} {D : Set A}
    (h : Pres d e f D) (he : ∀ x∈D, f x=g x) : Pres d e g D := by
  refine ⟨⟨?_,?_,?_,?_⟩,?_⟩
  · intro x hx y hy; simpa only [he x hx,he y hy] using h.G x hx y hy
  · intro x hx y hy; simpa only [he x hx,he y hy] using h.S x hx y hy
  · intro x hx y hy; simpa only [he x hx,he y hy] using h.T x hx y hy
  · intro x hx; simpa only [he x hx] using h.U x hx
  · intro Q hQ; rw [←Set.image_congr (fun x hx => he x (hQ hx))]; exact h.P Q hQ

theorem permute_full_pres (d : Data ℕ) (f : Equiv.Perm ℕ) : Pres d (permute d f) f Set.univ := by
  exact ⟨perm_pres d f,fun Q _ => by simp [permute,←Set.image_comp]⟩

/-- A permutation of labels matching two arbitrary finite tuples is
possible precisely when the equality patterns agree. -/
theorem tuple_perm {n : ℕ} (a b : Fin n→ℕ) (h : ∀ i j, a i=a j ↔ b i=b j) :
    ∃ f : Equiv.Perm ℕ, ∀ i, f (a i)=b i := by
  let _ : Finite ↥(range a) := Set.finite_range a
  let j (x : ↥(range a)) := x.property.choose
  have hj (x : ↥(range a)) : a (j x)=x.val := x.property.choose_spec
  let k (x : ↥(range a)) := b (j x)
  have hk : Function.Injective k := by
    intro x y he
    exact Subtype.ext ((hj x).symm.trans (((h _ _).mpr he).trans (hj y)))
  obtain ⟨f,hf⟩ := Equiv.Perm.exists_extending_pair Subtype.val k Subtype.val_injective hk
  exact ⟨f,fun i => (hf ⟨a i,mem_range_self i⟩).trans ((h _ i).mp (hj ⟨a i,mem_range_self i⟩))⟩

theorem pairTuple_left {n : ℕ} (a b : Fin n→ℕ) (i : Fin n) : pairTuple a b (finSumFinEquiv (.inl i))=a i := by simp only [pairTuple,Function.comp_apply,Equiv.symm_apply_apply,Sum.elim_inl]
theorem pairTuple_right {n : ℕ} (a b : Fin n→ℕ) (i : Fin n) : pairTuple a b (finSumFinEquiv (.inr i))=b i := by simp only [pairTuple,Function.comp_apply,Equiv.symm_apply_apply,Sum.elim_inr]

/-- The reversed endpoint pair has the same equality pattern; labels of
the fixed root are unchanged, even when tuple entries repeat. -/
theorem closing_permutation {n : ℕ} {a : ℕ→Fin n→ℕ} (h : HomogeneousSeq a) :
    ∃ f : Equiv.Perm ℕ, (∀ i, f (a 0 i)=a 3 i) ∧ ∀ i, f (a 1 i)=a 0 i := by
  have hc (p q : Fin n) : a 0 p=a 1 q ↔ a 3 p=a 0 q := by
    constructor
    · intro he
      obtain ⟨hp,hq⟩ := h.cross_fixed (show 0 < 1 by omega) he
      exact (hp 3).trans (hq 0).symm
    · intro he
      obtain ⟨hq,hp⟩ := h.cross_fixed (show 0 < 3 by omega) he.symm
      exact (hp 0).trans (hq 1).symm
  have heq (i j : Fin (n+n)) : pairTuple (a 0) (a 1) i=pairTuple (a 0) (a 1) j ↔
      pairTuple (a 3) (a 0) i=pairTuple (a 3) (a 0) j := by
    obtain ⟨i,rfl⟩ := finSumFinEquiv.surjective i
    obtain ⟨j,rfl⟩ := finSumFinEquiv.surjective j
    rcases i with i|i <;> rcases j with j|j
    · simpa only [pairTuple_left] using tuple_eq_iff (h.single 0 3) i j
    · simpa only [pairTuple_left,pairTuple_right] using hc i j
    · simpa only [pairTuple_left,pairTuple_right,eq_comm] using hc j i
    · simpa only [pairTuple_right] using tuple_eq_iff (h.single 1 0) i j
  obtain ⟨f,hf⟩ := tuple_perm _ _ heq
  exact ⟨f,fun i => by simpa only [pairTuple_left] using hf (finSumFinEquiv (.inl i)),
    fun i => by simpa only [pairTuple_right] using hf (finSumFinEquiv (.inr i))⟩

/-- A permutation agreeing on one tuple is an induced partial
isomorphism there, since the single tuple diagrams coincide. -/
theorem homogeneous_single_pres {n : ℕ} {a : ℕ→Fin n→ℕ} (h : HomogeneousSeq a) (i j : ℕ) (f : Equiv.Perm ℕ)
    (hf : ∀ k, f (a i k)=a j k) : Pres H H f (range (a i)) := by
  obtain ⟨g,hg,hp⟩ := tuple_pres _ _ (h.single i j)
  exact hp.congr (by rintro _ ⟨k,rfl⟩; exact (hg k).trans (hf k).symm)

theorem map_tuple_range {n : ℕ} {a b : Fin n→ℕ} (f : Equiv.Perm ℕ) (hf : ∀ i, f (a i)=b i) : f '' range a=range b := by
  rw [←range_comp f a,show (f : ℕ→ℕ) ∘ a=b from funext hf]

/-- Distinct tuple supports of a homogeneous sequence intersect only in
the fixed root. -/
theorem supports_inter_root {n : ℕ} {a : ℕ→Fin n→ℕ} (h : HomogeneousSeq a) {i j : ℕ} (hne : i≠j) :
    range (a i) ∩ range (a j) ⊆ root a := by
  intro x hx
  by_contra hn
  exact Set.disjoint_left.mp (petals_disjoint h hne) ⟨hx.1,hn⟩ ⟨hx.2,hn⟩

/-- The edge support is precisely the union of its endpoint supports. -/
theorem edge_eq_support {n : ℕ} (a : ℕ→Fin n→ℕ) (i : I4) :
    edgeSet (root a) (fun j : I4 => petal a j.val) i=range (a i.val) ∪ range (a (nxt i).val) := by
  ext x
  simp only [edgeSet,Set.mem_union]
  have h1 := Set.ext_iff.mp (root_petal a i.val) x
  have h2 := Set.ext_iff.mp (root_petal a (nxt i).val) x
  simp only [Set.mem_union] at h1 h2
  tauto

/-- A square's last edge meets each other edge in at most one endpoint
support, using the common-root property. -/
theorem closing_overlap {n : ℕ} {a : ℕ→Fin n→ℕ} (h : HomogeneousSeq a) (i : I4) (hi : i≠3) :
    (edgeSet (root a) (fun j : I4 => petal a j.val) 3 ∩ edgeSet (root a) (fun j : I4 => petal a j.val) i) ⊆ range (a 0) ∨
    (edgeSet (root a) (fun j : I4 => petal a j.val) 3 ∩ edgeSet (root a) (fun j : I4 => petal a j.val) i) ⊆ range (a 3) := by
  fin_cases i
  · left
    simp only [edge_eq_support]
    change (range (a 3)∪range (a 0))∩(range (a 0)∪range (a 1))⊆range (a 0)
    rintro x ⟨h1,h2⟩
    rcases h1 with h1|h1; rcases h2 with h2|h2
    · exact h2
    · exact root_subset a 0 (supports_inter_root h (by decide : (3:ℕ)≠1) ⟨h1,h2⟩)
    · exact h1
  · left
    simp only [edge_eq_support]
    change (range (a 3)∪range (a 0))∩(range (a 1)∪range (a 2))⊆range (a 0)
    rintro x ⟨h1,h2⟩
    rcases h1 with h1|h1; rcases h2 with h2|h2
    · exact root_subset a 0 (supports_inter_root h (by decide : (3:ℕ)≠1) ⟨h1,h2⟩)
    · exact root_subset a 0 (supports_inter_root h (by decide : (3:ℕ)≠2) ⟨h1,h2⟩)
    · exact h1
  · right
    simp only [edge_eq_support]
    change (range (a 3)∪range (a 0))∩(range (a 2)∪range (a 3))⊆range (a 3)
    rintro x ⟨h1,h2⟩
    rcases h1 with h1|h1; exact h1
    rcases h2 with h2|h2
    · exact root_subset a 3 (supports_inter_root h (by decide : (0:ℕ)≠2) ⟨h1,h2⟩)
    · exact h2
  · exact (hi rfl).elim

/-- The strict-chain square construction. The first three edge diagrams
are original increasing pairs; the closing diagram is a copy of the
first increasing pair, with its coordinates reversed around the square.
All four glue legally and embed into the actual countable generic. -/
theorem no_H_chain {n : ℕ} (φ : V.Formula (Fin n ⊕ Fin n))
    (htrans : ∀ x y z : Fin n→ℕ, φ.Realize (Sum.elim x y) → φ.Realize (Sum.elim y z) → φ.Realize (Sum.elim x z))
    (hirr : ∀ x : Fin n→ℕ, ¬φ.Realize (Sum.elim x x)) :
    ¬∃ a : ℕ→Fin n→ℕ, ∀ i j, i < j → φ.Realize (Sum.elim (a i) (a j)) := by
  rintro ⟨a,ha⟩
  obtain ⟨seq,hseq,c,hc⟩ := pair_ramsey (fun i j => pairCode (a i) (a j))
  let b := a ∘ seq
  have hb : ∀ i j, i < j → φ.Realize (Sum.elim (b i) (b j)) := fun i j hij => ha _ _ (hseq hij)
  have hu : HomogeneousSeq b := ⟨fun i j k l hij hkl => (hc i j hij).trans (hc k l hkl).symm⟩
  let R := root b
  let P (i : I4) := petal b i.val
  let E := edgeSet R P
  have hE (i : I4) : E i=range (b i.val)∪range (b (nxt i).val) := edge_eq_support b i
  have hdR (i : I4) : Disjoint R (P i) := Set.disjoint_left.mpr (fun _ hx hy => hy.2 hx)
  have hdP : Pairwise (Function.onFun Disjoint P) := fun i j hne => petals_disjoint hu (fun h => hne (Fin.ext h))
  obtain ⟨f,hf0,hf1⟩ := closing_permutation hu
  have he0 : E 0=range (b 0)∪range (b 1) := hE 0
  have he3 : E 3=range (b 3)∪range (b 0) := hE 3
  have hmap0 := map_tuple_range f hf0
  have hmap1 := map_tuple_range f hf1
  have hmap : f '' E 0=E 3 := by rw [he0,he3,Set.image_union,hmap0,hmap1]
  let d3 := permute (restrict H (E 0)) f
  let d (i : I4) : Data ℕ := if i=3 then d3 else restrict H (E i)
  have hd3 : Valid d3 := valid_permute (valid_restrict H_valid _) f
  have hd3s : Supported d3 (E 3) := by have hh := permute_supported (restrict_supported H (E 0)) f; rw [hmap] at hh; exact hh
  have hd3a0 : Agree d3 H (range (b 3)) := by
    have hp := agree_perm_of_pres f _ (homogeneous_single_pres hu 0 3 f hf0)
    have hr := agree_permute ((restrict_agree H (E 0)).mono (by rw [he0];exact subset_union_left : range (b 0)⊆E 0)) f
    rw [hmap0] at hp hr
    exact hr.trans hp.symm
  have hd3a1 : Agree d3 H (range (b 0)) := by
    have hp := agree_perm_of_pres f _ (homogeneous_single_pres hu 1 0 f hf1)
    have hr := agree_permute ((restrict_agree H (E 0)).mono (by rw [he0];exact subset_union_right : range (b 1)⊆E 0)) f
    rw [hmap1] at hp hr
    exact hr.trans hp.symm
  have hs (i : I4) : Supported (d i) (E i) := by
    by_cases hi : i=3
    · subst i; simpa [d] using hd3s
    · simpa [d,hi] using restrict_supported H (E i)
  have hv (i : I4) : Valid (d i) := by
    by_cases hi : i=3
    · subst i; simpa [d] using hd3
    · simpa [d,hi] using valid_restrict H_valid (E i)
  have hother (i : I4) (hi : i≠3) : Agree (d i) H (E i) := by simpa [d,hi] using restrict_agree H (E i)
  have hclose (i : I4) (hi : i≠3) : Agree (d 3) H (E 3∩E i) := by
    rcases closing_overlap hu i hi with hh|hh
    · simpa [d] using hd3a1.mono hh
    · simpa [d] using hd3a0.mono hh
  have hag (i j : I4) : Agree (d i) (d j) (E i∩E j) := by
    by_cases hi : i=3 <;> by_cases hj : j=3
    · subst i; subst j; exact agree_refl _ _
    · subst i; exact (hclose j hj).trans ((hother j hj).symm.mono inter_subset_right)
    · subst j; rw [inter_comm]; exact ((hclose i hi).trans ((hother i hi).symm.mono inter_subset_right)).symm
    · exact ((hother i hi).mono inter_subset_left).trans ((hother j hj).symm.mono inter_subset_right)
  have hval := four_valid R P hdR hdP hs hv hag
  have hsup := four_supported R P hs
  have hfin : (allLabels R P).Finite := (Set.finite_range (b 0)).subset (root_subset b 0) |>.union
    (Set.finite_iUnion (fun i : I4 => (Set.finite_range (b i.val)).subset Set.sdiff_subset))
  let D := hfin.toFinset
  let cond : Condition := ⟨D,unionFour d,by rw [hfin.coe_toFinset]; exact hsup,hval⟩
  obtain ⟨g,hg⟩ := H_universal cond
  have hg' : Agree H (permute (unionFour d) g) (g '' allLabels R P) := by
    rw [Condition.perm_dom] at hg
    have he : (↑cond.dom : Set ℕ)=allLabels R P := hfin.coe_toFinset
    rw [he] at hg
    exact hg
  have hG := pres_of_agree_perm g (allLabels R P) hg'
  let v (i : I4) : Fin n→ℕ := g ∘ b i.val
  have hrel (i : I4) : φ.Realize (Sum.elim (v i) (v (nxt i))) := by
    by_cases hi : i=3
    · subst i
      have hp1 := (pres_agree (restrict_agree H (E 0)).symm).comp (permute_full_pres (restrict H (E 0)) f) (Set.subset_univ _)
      have hs1 : (f ∘ id) '' E 0⊆E 3 := hmap.le
      have hp2 := hp1.comp (pres_agree ((four_agree R P hs hag 3).symm)) hs1
      have hs2 : (id ∘ (f ∘ id)) '' E 0⊆allLabels R P := hmap.subset.trans (edge_subset_all R P 3)
      have hp3 := hp2.comp hG hs2
      let D0 := Finset.univ.image (b 0) ∪ Finset.univ.image (b 1)
      have hD0 : (↑D0 : Set ℕ)=E 0 := by rw [he0]; ext x; simp [D0]
      have hpres : Pres H H (f.trans g) D0 := by rw [hD0]; exact hp3
      obtain ⟨u,hu',huEq⟩ := PartialIso.homogeneous D0 (f.trans g) hpres
      let aut := nativeEquiv H H u hu'.toVisiblePres
      have hA : (aut : ℕ→ℕ) ∘ Sum.elim (b 0) (b 1)=Sum.elim (v 3) (v (nxt 3)) := by
        funext k
        rcases k with k|k
        · change u (b 0 k)=g (b 3 k)
          rw [huEq _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨k,Finset.mem_univ _,rfl⟩))]
          exact congrArg g (hf0 k)
        · change u (b 1 k)=g (b 0 k)
          rw [huEq _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨k,Finset.mem_univ _,rfl⟩))]
          exact congrArg g (hf1 k)
      rw [←hA]; exact (StrongHomClass.realize_formula aut φ).mpr (hb 0 1 (by omega))
    · have hp := (pres_agree ((hother i hi).symm.trans (four_agree R P hs hag i).symm)).comp hG (by
          rw [Set.image_id]; exact edge_subset_all R P i)
      let D0 := Finset.univ.image (b i.val) ∪ Finset.univ.image (b (nxt i).val)
      have hD0 : (↑D0 : Set ℕ)=E i := by rw [hE]; ext x; simp [D0]
      have hpres : Pres H H g D0 := by rw [hD0]; exact hp
      obtain ⟨u,hu',huEq⟩ := PartialIso.homogeneous D0 g hpres
      let aut := nativeEquiv H H u hu'.toVisiblePres
      have hA : (aut : ℕ→ℕ) ∘ Sum.elim (b i.val) (b (nxt i).val)=Sum.elim (v i) (v (nxt i)) := by
        funext k
        rcases k with k|k
        · exact huEq _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨k,Finset.mem_univ _,rfl⟩))
        · exact huEq _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨k,Finset.mem_univ _,rfl⟩))
      have hik : i.val < (nxt i).val := by fin_cases i <;> simp_all [nxt]
      rw [←hA]; exact (StrongHomClass.realize_formula aut φ).mpr (hb _ _ hik)
  have h01 : φ.Realize (Sum.elim (v 0) (v 1)) := hrel 0
  have h12 : φ.Realize (Sum.elim (v 1) (v 2)) := hrel 1
  have h23 : φ.Realize (Sum.elim (v 2) (v 3)) := hrel 2
  have h30 : φ.Realize (Sum.elim (v 3) (v 0)) := hrel 3
  exact hirr _ (htrans _ _ _ (htrans _ _ _ (htrans _ _ _ h01 h12) h23) h30)

#print axioms no_H_chain
end
end HiddenClique
