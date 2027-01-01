/-
整题补齐 §1 首句的空标签删除：
`adjacent-math/upper-clique-transversal/paper/SimultaneousIntervalXP.md`。

空标签顶点孤立，{v} 是极大团，故属于每个极小横截；删去它们后
upper 数等于空标签顶点数加剩余子图（标签全非空）的 upper 数。
-/
import SweepMain
import Mathlib.Tactic

open Classical

namespace UpperCliqueTransversal

variable {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
variable (l r : V → ℝ) (L : V → Finset (Fin d))

/-- 空标签顶点集。 -/
def emptySet : Finset V := Finset.univ.filter (fun v => L v = ∅)

theorem mem_emptySet {v : V} : v ∈ emptySet L ↔ L v = ∅ := by
  simp [emptySet]

/-- 横截 + 每点有私有极大团 ⇒ 极小横截。 -/
theorem minimal_of_private {S : Finset V} (hS : IsTransversal l r L S)
    (hpriv : ∀ v ∈ S, ∃ K : Finset V,
      IsMaximalClique l r L K ∧ K ∩ S = {v}) :
    IsMinimalTransversal l r L S := by
  refine ⟨hS, ?_⟩
  intro T hTS hTtrans
  obtain ⟨v, hvS, hvT⟩ : ∃ v ∈ S, v ∉ T := by
    by_contra h
    push Not at h
    exact absurd (Finset.Subset.antisymm h hTS.subset)
      (Ne.symm (Finset.ssubset_iff_subset_ne.mp hTS).2)
  obtain ⟨K, hK, hKS⟩ := hpriv v hvS
  obtain ⟨x, hx⟩ := hTtrans K hK
  obtain ⟨hxK, hxT⟩ := Finset.mem_inter.mp hx
  have hmem : x ∈ K ∩ S :=
    Finset.mem_inter.mpr ⟨hxK, hTS.subset hxT⟩
  rw [hKS] at hmem
  exact hvT (Finset.mem_singleton.mp hmem ▸ hxT)

/-- 空标签顶点的单点集是极大团。 -/
theorem singleton_maximalClique_of_empty {v : V} (hv : L v = ∅) :
    IsMaximalClique l r L {v} := by
  constructor
  · intro a ha b hb hab
    simp at ha hb
    exact absurd (ha.trans hb.symm) hab
  · intro K' hK' hsub
    intro u hu
    by_cases huv : u = v
    · simp [huv]
    · exfalso
      have hvK : v ∈ K' := hsub (Finset.mem_singleton_self v)
      obtain ⟨x, hx⟩ := (hK' v hvK u hu (Ne.symm huv)).2.2
      rw [hv] at hx
      simp at hx

/-- 空标签顶点属于每个极小横截。 -/
theorem empty_mem_minimal {S : Finset V}
    (hS : IsMinimalTransversal l r L S) {v : V} (hv : L v = ∅) :
    v ∈ S := by
  obtain ⟨x, hx⟩ := hS.1 {v} (singleton_maximalClique_of_empty l r L hv)
  obtain ⟨hx1, hx2⟩ := Finset.mem_inter.mp hx
  rwa [Finset.mem_singleton.mp hx1] at hx2

/-- 非空标签子图上的邻接与原图一致。 -/
theorem adj_subtype {x y : {v // (L v).Nonempty}} :
    Adj (l ∘ Subtype.val) (r ∘ Subtype.val) (L ∘ Subtype.val) x y ↔
      Adj l r L x.1 y.1 := by
  unfold Adj
  simp only [Function.comp_apply]
  constructor
  · rintro ⟨hxy, h1, h2⟩
    exact ⟨fun h => hxy (Subtype.ext h), h1, h2⟩
  · rintro ⟨hxy, h1, h2⟩
    exact ⟨fun h => hxy (by rw [h]), h1, h2⟩

theorem isClique_image_subtype {K' : Finset {v // (L v).Nonempty}}
    (hK' : IsClique (l ∘ Subtype.val) (r ∘ Subtype.val)
      (L ∘ Subtype.val) K') :
    IsClique l r L (K'.image (Function.Embedding.subtype _)) := by
  intro a ha b hb hab
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
  exact (adj_subtype l r L).mp (hK' x hx y hy
    (fun h => hab (by rw [h])))

theorem isClique_subtype {K : Finset V} (hK : IsClique l r L K) :
    IsClique (l ∘ Subtype.val) (r ∘ Subtype.val) (L ∘ Subtype.val)
      (K.subtype (fun v => (L v).Nonempty)) := by
  intro x hx y hy hxy
  rw [Finset.mem_subtype] at hx hy
  exact (adj_subtype l r L).mpr (hK x.1 hx y.1 hy
    (fun h => hxy (Subtype.ext h)))

/-- 子图非空极大团的像在原图极大。 -/
theorem maximalClique_image_subtype
    {K' : Finset {v // (L v).Nonempty}} (hne : K'.Nonempty)
    (hK' : IsMaximalClique (l ∘ Subtype.val) (r ∘ Subtype.val)
      (L ∘ Subtype.val) K') :
    IsMaximalClique l r L (K'.image (Function.Embedding.subtype _)) := by
  refine ⟨isClique_image_subtype l r L hK'.1, ?_⟩
  intro K'' hK'' hsub
  -- K'' 的成员标签全非空
  have hlabels : ∀ u ∈ K'', (L u).Nonempty := by
    intro u hu
    obtain ⟨x₀, hx₀⟩ := hne
    by_cases huu : u = x₀.1
    · exact huu ▸ x₀.2
    · have hx₀K : x₀.1 ∈ K'' :=
        hsub (Finset.mem_image.mpr ⟨x₀, hx₀, rfl⟩)
      obtain ⟨x, hx⟩ := (hK'' x₀.1 hx₀K u hu (Ne.symm huu)).2.2
      exact ⟨x, (Finset.mem_inter.mp hx).2⟩
  have hsub' : K' ⊆ K''.subtype (fun v => (L v).Nonempty) := by
    intro x hx
    rw [Finset.mem_subtype]
    exact hsub (Finset.mem_image.mpr ⟨x, hx, rfl⟩)
  have hle := hK'.2 _ (isClique_subtype l r L hK'') hsub'
  intro u hu
  exact Finset.mem_image.mpr
    ⟨⟨u, hlabels u hu⟩, hle (Finset.mem_subtype.mpr hu), rfl⟩

/-- 原图极大团若成员标签全非空，其子型在子图极大。 -/
theorem maximalClique_subtype {K : Finset V}
    (hK : IsMaximalClique l r L K)
    (hlabels : ∀ u ∈ K, (L u).Nonempty) :
    IsMaximalClique (l ∘ Subtype.val) (r ∘ Subtype.val)
      (L ∘ Subtype.val) (K.subtype (fun v => (L v).Nonempty)) := by
  refine ⟨isClique_subtype l r L hK.1, ?_⟩
  intro K' hK' hsub
  have hKsub : K ⊆ K'.image (Function.Embedding.subtype _) := by
    intro u hu
    exact Finset.mem_image.mpr
      ⟨⟨u, hlabels u hu⟩, hsub (Finset.mem_subtype.mpr hu), rfl⟩
  have hle : K'.image (Function.Embedding.subtype _) ⊆ K :=
    hK.2 _ (isClique_image_subtype l r L hK') hKsub
  intro x hx
  rw [Finset.mem_subtype]
  exact hle (Finset.mem_image.mpr ⟨x, hx, rfl⟩)


/-- 极小横截限制到非空标签子图仍极小（子图非空时）。 -/
theorem minimalTransversal_subtype [Nonempty {v // (L v).Nonempty}]
    {S : Finset V} (hS : IsMinimalTransversal l r L S) :
    IsMinimalTransversal (l ∘ Subtype.val) (r ∘ Subtype.val)
      (L ∘ Subtype.val) (S.subtype (fun v => (L v).Nonempty)) := by
  apply minimal_of_private
  · intro K' hK'
    have hKmax := maximalClique_image_subtype l r L
      (maximalClique_nonempty _ _ _ hK') hK'
    obtain ⟨v, hv⟩ := hS.1 _ hKmax
    obtain ⟨hvK, hvS⟩ := Finset.mem_inter.mp hv
    obtain ⟨x, hxK, rfl⟩ := Finset.mem_image.mp hvK
    exact ⟨x, Finset.mem_inter.mpr
      ⟨hxK, Finset.mem_subtype.mpr hvS⟩⟩
  · intro x hx
    rw [Finset.mem_subtype] at hx
    obtain ⟨K, hKmax, hKS⟩ := exists_private_clique l r L hS hx
    have hlabels : ∀ u ∈ K, (L u).Nonempty := by
      intro u hu
      by_cases huu : u = x.1
      · exact huu ▸ x.2
      · have hxK : x.1 ∈ K := by
          have hmem : x.1 ∈ K ∩ S := by
            rw [hKS]; exact Finset.mem_singleton_self x.1
          exact (Finset.mem_inter.mp hmem).1
        obtain ⟨y, hy⟩ := (hKmax.1 x.1 hxK u hu (Ne.symm huu)).2.2
        exact ⟨y, (Finset.mem_inter.mp hy).2⟩
    refine ⟨K.subtype (fun v => (L v).Nonempty),
      maximalClique_subtype l r L hKmax hlabels, ?_⟩
    ext y
    simp only [Finset.mem_inter, Finset.mem_subtype, Finset.mem_singleton]
    constructor
    · rintro ⟨hyK, hyS⟩
      have hmem : y.1 ∈ K ∩ S := Finset.mem_inter.mpr ⟨hyK, hyS⟩
      rw [hKS] at hmem
      exact Subtype.ext (Finset.mem_singleton.mp hmem)
    · rintro rfl
      have hmem : y.1 ∈ K ∩ S := by
        rw [hKS]; exact Finset.mem_singleton_self y.1
      exact ⟨(Finset.mem_inter.mp hmem).1, hx⟩

/-- 子图极小横截加上空标签顶点是原图极小横截。 -/
theorem minimalTransversal_of_subtype
    {T : Finset {v // (L v).Nonempty}}
    (hT : IsMinimalTransversal (l ∘ Subtype.val) (r ∘ Subtype.val)
      (L ∘ Subtype.val) T) :
    IsMinimalTransversal l r L
      (T.image (Function.Embedding.subtype _) ∪ emptySet L) := by
  apply minimal_of_private
  · intro K hKmax
    by_cases hlabels : ∀ u ∈ K, (L u).Nonempty
    · have hK' := maximalClique_subtype l r L hKmax hlabels
      obtain ⟨x, hx⟩ := hT.1 _ hK'
      obtain ⟨hxK, hxT⟩ := Finset.mem_inter.mp hx
      rw [Finset.mem_subtype] at hxK
      exact ⟨x.1, Finset.mem_inter.mpr ⟨hxK, Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨x, hxT, rfl⟩)⟩⟩
    · push Not at hlabels
      obtain ⟨u, huK, hu⟩ := hlabels
      exact ⟨u, Finset.mem_inter.mpr ⟨huK, Finset.mem_union_right _
        ((mem_emptySet L).mpr hu)⟩⟩
  · intro v hv
    rcases Finset.mem_union.mp hv with hv | hv
    · obtain ⟨x, hxT, rfl⟩ := Finset.mem_image.mp hv
      obtain ⟨K', hK'max, hK'T⟩ :=
        exists_private_clique _ _ _ hT hxT
      have hK'ne : K'.Nonempty := by
        have hmem : x ∈ K' ∩ T := by
          rw [hK'T]; exact Finset.mem_singleton_self x
        exact ⟨x, (Finset.mem_inter.mp hmem).1⟩
      refine ⟨K'.image (Function.Embedding.subtype _),
        maximalClique_image_subtype l r L hK'ne hK'max, ?_⟩
      ext u
      simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_singleton]
      constructor
      · rintro ⟨huK, huS⟩
        obtain ⟨y, hyK, rfl⟩ := Finset.mem_image.mp huK
        rcases huS with huS | huS
        · obtain ⟨z, hzT, hz⟩ := Finset.mem_image.mp huS
          have hyz : y = z := Subtype.ext hz.symm
          subst hyz
          have hmem : y ∈ K' ∩ T := Finset.mem_inter.mpr ⟨hyK, hzT⟩
          rw [hK'T] at hmem
          exact congrArg Subtype.val (Finset.mem_singleton.mp hmem)
        · exfalso
          rw [mem_emptySet] at huS
          exact absurd huS (Finset.nonempty_iff_ne_empty.mp y.2)
      · rintro rfl
        have hmem : x ∈ K' ∩ T := by
          rw [hK'T]; exact Finset.mem_singleton_self x
        exact ⟨Finset.mem_image.mpr
          ⟨x, (Finset.mem_inter.mp hmem).1, rfl⟩,
          Or.inl (Finset.mem_image.mpr ⟨x, hxT, rfl⟩)⟩
    · rw [mem_emptySet] at hv
      refine ⟨{v}, singleton_maximalClique_of_empty l r L hv, ?_⟩
      ext u
      simp only [Finset.mem_inter, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl, -⟩; rfl
      · rintro rfl
        exact ⟨rfl, Finset.mem_union_right _
          ((mem_emptySet L).mpr hv)⟩

/-- upper 数分解：空标签顶点数 + 非空标签子图的 upper 数。 -/
theorem upperNumber_eq_empty_add [Nonempty V] :
    upperNumber l r L = (emptySet L).card +
      (if h : Nonempty {v // (L v).Nonempty}
        then @upperNumber {v // (L v).Nonempty} _ _ d
          (l ∘ Subtype.val) (r ∘ Subtype.val) (L ∘ Subtype.val) h
        else 0) := by
  by_cases hW : Nonempty {v // (L v).Nonempty}
  · haveI := hW
    rw [dif_pos hW]
    obtain ⟨S, hS, hScard⟩ := exists_optimal l r L
    obtain ⟨T, hT, hTcard⟩ := exists_optimal (V := {v // (L v).Nonempty}) (l ∘ Subtype.val)
      (r ∘ Subtype.val) (L ∘ Subtype.val)
    have hcardS : S.card =
        (S.subtype (fun v => (L v).Nonempty)).card + (emptySet L).card := by
      have hdecomp : S =
          (S.subtype (fun v => (L v).Nonempty)).image
            (Function.Embedding.subtype _) ∪ emptySet L := by
        ext v
        simp only [Finset.mem_union, Finset.mem_image, Finset.mem_subtype,
          Function.Embedding.subtype_apply, mem_emptySet]
        constructor
        · intro hvS
          by_cases hv : (L v).Nonempty
          · exact Or.inl ⟨⟨v, hv⟩, hvS, rfl⟩
          · exact Or.inr (Finset.not_nonempty_iff_eq_empty.mp hv)
        · rintro (⟨x, hxS, rfl⟩ | hv)
          · exact hxS
          · exact empty_mem_minimal l r L hS hv
      have hdisj : Disjoint
          ((S.subtype (fun v => (L v).Nonempty)).image
            (Function.Embedding.subtype _)) (emptySet L) := by
        rw [Finset.disjoint_left]
        intro v hv hvE
        obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hv
        rw [mem_emptySet] at hvE
        exact absurd hvE (Finset.nonempty_iff_ne_empty.mp x.2)
      nth_rewrite 1 [hdecomp]
      rw [Finset.card_union_of_disjoint hdisj,
        Finset.card_image_of_injective _ (Function.Embedding.injective _)]
    have hcardT : (T.image (Function.Embedding.subtype _) ∪
        emptySet L).card = T.card + (emptySet L).card := by
      have hdisj : Disjoint (T.image (Function.Embedding.subtype _))
          (emptySet L) := by
        rw [Finset.disjoint_left]
        intro v hv hvE
        obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hv
        rw [mem_emptySet] at hvE
        exact absurd hvE (Finset.nonempty_iff_ne_empty.mp x.2)
      rw [Finset.card_union_of_disjoint hdisj,
        Finset.card_image_of_injective _ (Function.Embedding.injective _)]
    have hle1 : upperNumber l r L ≤ (emptySet L).card +
        upperNumber (V := {v // (L v).Nonempty}) (l ∘ Subtype.val) (r ∘ Subtype.val)
          (L ∘ Subtype.val) := by
      rw [← hScard, hcardS]
      have := card_le_upperNumber (V := {v // (L v).Nonempty}) (l ∘ Subtype.val) (r ∘ Subtype.val)
        (L ∘ Subtype.val) (minimalTransversal_subtype l r L hS)
      omega
    have hle2 : (emptySet L).card +
        upperNumber (V := {v // (L v).Nonempty}) (l ∘ Subtype.val) (r ∘ Subtype.val)
          (L ∘ Subtype.val) ≤ upperNumber l r L := by
      rw [← hTcard]
      have := card_le_upperNumber l r L
        (minimalTransversal_of_subtype l r L hT)
      rw [hcardT] at this
      omega
    omega
  · rw [dif_neg hW]
    obtain ⟨S, hS, hScard⟩ := exists_optimal l r L
    have hall : ∀ v, L v = ∅ := by
      intro v
      by_contra hv
      exact hW ⟨⟨v, Finset.nonempty_iff_ne_empty.mpr hv⟩⟩
    have hE : emptySet L = Finset.univ := by
      ext v
      simp [mem_emptySet, hall v]
    have hSall : S = Finset.univ := by
      apply Finset.eq_univ_of_forall
      intro v
      exact empty_mem_minimal l r L hS (hall v)
    rw [← hScard, hSall, hE]
    simp

end UpperCliqueTransversal
