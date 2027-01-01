/-
覆盖范围：原文 §3 中 Parikh 像的半线性闭包一步。坐标约定
0=a、1=b、2=c、3=d、4=#。证明：Fin 5 → ℕ 中半线性集与 # 坐标等于 1
的约束求交后，投影到 (c 的个数, a 的个数) ∈ ℕ × ℕ，所得集合按
SemilinearFiberBound.lean 中 TranslucentWordAutomata.Semilinear 的定义
仍半线性。不含自动机本身、Parikh 像半线性的来源、纤维界与指数矛盾
（后两者已在 SemilinearFiberBound.lean）。
-/
import SemilinearFiberBound

namespace Tw

open Finset

/-- ℕ^n 中线性集：基点加有限个生成元的 ℕ 线性组合。 -/
def LinearSetN {n : ℕ} (b : Fin n → ℕ) (P : Finset (Fin n → ℕ)) :
    Set (Fin n → ℕ) :=
  {p | ∃ f : (Fin n → ℕ) → ℕ, (∀ g, g ∉ P → f g = 0) ∧
    p = b + ∑ g ∈ P, f g • g}

/-- ℕ^n 中半线性集：有限个线性集之并。 -/
def SemilinearN {n : ℕ} (S : Set (Fin n → ℕ)) : Prop :=
  ∃ s : Finset ((Fin n → ℕ) × Finset (Fin n → ℕ)),
    S = {p | ∃ d ∈ s, p ∈ LinearSetN d.1 d.2}

/-- 线性组合的逐坐标公式。 -/
private lemma tw_sum_apply {n : ℕ} {P : Finset (Fin n → ℕ)}
    {f : (Fin n → ℕ) → ℕ} (i : Fin n) :
    (∑ g ∈ P, f g • g) i = ∑ g ∈ P, f g * g i := by
  induction P using Finset.induction with
  | empty => simp
  | insert a P ha ih =>
    simp [Finset.sum_insert ha, Pi.add_apply, Pi.smul_apply, nsmul_eq_mul, ih]

private lemma tw_coord {n : ℕ} {b : Fin n → ℕ} {P : Finset (Fin n → ℕ)}
    {f : (Fin n → ℕ) → ℕ} (i : Fin n) :
    (b + ∑ g ∈ P, f g • g) i = b i + ∑ g ∈ P, f g * g i := by
  simp [Pi.add_apply, tw_sum_apply]

/-- ℕ × ℕ 中线性组合的第一坐标。 -/
private lemma tw_fst {Q : Finset (ℕ × ℕ)} {φ : ℕ × ℕ → ℕ} :
    (∑ q ∈ Q, φ q • q).1 = ∑ q ∈ Q, φ q * q.1 := by
  induction Q using Finset.induction with
  | empty => simp
  | insert a Q ha ih => simp [Finset.sum_insert ha, ih, nsmul_eq_mul]

/-- ℕ × ℕ 中线性组合的第二坐标。 -/
private lemma tw_snd {Q : Finset (ℕ × ℕ)} {φ : ℕ × ℕ → ℕ} :
    (∑ q ∈ Q, φ q • q).2 = ∑ q ∈ Q, φ q * q.2 := by
  induction Q using Finset.induction with
  | empty => simp
  | insert a Q ha ih => simp [Finset.sum_insert ha, ih, nsmul_eq_mul]

theorem tw_semilinear_proj_hash {S : Set (Fin 5 → ℕ)} (hS : SemilinearN S) :
    TranslucentWordAutomata.Semilinear
      {(k, N) | ∃ p ∈ S, p 4 = 1 ∧ p 2 = k ∧ p 0 = N} := by
  obtain ⟨s, rfl⟩ := hS
  refine ⟨s.biUnion fun d => ((d.2.filter fun g => ¬ g 4 = 0).powerset.filter
      fun T => (d.1 + ∑ g ∈ T, g) 4 = 1).image fun T =>
      (((d.1 + ∑ g ∈ T, g) 2, (d.1 + ∑ g ∈ T, g) 0),
        (d.2.filter fun g => g 4 = 0).image fun g => (g 2, g 0)), ?_⟩
  ext ⟨k, N⟩
  constructor
  · -- 正向：# 坐标为 1 迫使 P₁ 上系数 ∈ {0,1}，偏移只有有限多种。
    rintro ⟨p, ⟨d, hd, f, _hf, rfl⟩, hp4, rfl, rfl⟩
    set P0 := d.2.filter (fun g => g 4 = 0) with hP0
    set P1 := d.2.filter (fun g => ¬ g 4 = 0) with hP1
    have hsplit : ∀ i, (∑ g ∈ P0, f g * g i) + ∑ g ∈ P1, f g * g i
        = ∑ g ∈ d.2, f g * g i :=
      fun i => Finset.sum_filter_add_sum_filter_not d.2 _ _
    have hcoord : ∀ i, (d.1 + ∑ g ∈ d.2, f g • g) i
        = d.1 i + ∑ g ∈ d.2, f g * g i := fun i => tw_coord i
    have hP0zero : ∑ g ∈ P0, f g * g 4 = 0 := by
      apply Finset.sum_eq_zero
      intro g hg
      simp [(Finset.mem_filter.mp hg).2]
    have hsum1 : ∑ g ∈ P1, f g * g 4 ≤ 1 := by
      have h := hcoord 4
      rw [hp4] at h
      have hs := hsplit 4
      omega
    have hle : ∀ g ∈ P1, f g ≤ 1 := by
      intro g hg
      have hg4 : 0 < g 4 :=
        Nat.pos_of_ne_zero (Finset.mem_filter.mp hg).2
      have h1 : f g ≤ f g * g 4 := Nat.le_mul_of_pos_right _ hg4
      have h2 : f g * g 4 ≤ ∑ x ∈ P1, f x * x 4 :=
        Finset.single_le_sum (f := fun x => f x * x 4) (fun x _ => Nat.zero_le _) hg
      omega
    set T := P1.filter (fun g => f g = 1) with hTdef
    have hTsub : T ⊆ P1 := Finset.filter_subset _ _
    have hTsum : ∀ i, ∑ g ∈ P1, f g * g i = ∑ g ∈ T, g i := by
      intro i
      have hT' : ∑ g ∈ T, g i
          = ∑ g ∈ P1, if f g = 1 then g i else 0 :=
        Finset.sum_filter _ _
      rw [hT']
      apply Finset.sum_congr rfl
      intro g hg
      by_cases h : f g = 1
      · simp [h]
      · have h0 : f g = 0 := by have := hle g hg; omega
        simp [h0]
    have ho : ∀ i, (d.1 + ∑ g ∈ T, g) i = d.1 i + ∑ g ∈ T, g i := by
      intro i
      have hsum : (∑ g ∈ T, g) i = ∑ g ∈ T, g i := by
        have h := tw_sum_apply (P := T) (f := fun _ => 1) i
        simpa [one_nsmul] using h
      simp [Pi.add_apply, hsum]
    have ho4 : (d.1 + ∑ g ∈ T, g) 4 = 1 := by
      rw [ho 4, ← hTsum 4]
      have h := hcoord 4
      rw [hp4] at h
      have hs := hsplit 4
      omega
    -- 投影生成元的系数：同一投影的 P₀ 生成元系数求和。
    have hφsum : ∀ (j : Fin 5) (e : ℕ × ℕ → ℕ),
        (∀ g : Fin 5 → ℕ, e (g 2, g 0) = g j) →
        ∑ q ∈ P0.image (fun g => (g 2, g 0)),
            (∑ g ∈ P0.filter (fun g => (g 2, g 0) = q), f g) * e q
          = ∑ g ∈ P0, f g * g j := by
      intro j e he
      calc ∑ q ∈ P0.image (fun g => (g 2, g 0)),
              (∑ g ∈ P0.filter (fun g => (g 2, g 0) = q), f g) * e q
          = ∑ q ∈ P0.image (fun g => (g 2, g 0)),
              ∑ g ∈ P0.filter (fun g => (g 2, g 0) = q), f g * g j := by
            apply Finset.sum_congr rfl
            intro q _
            rw [Finset.sum_mul]
            apply Finset.sum_congr rfl
            intro g hg
            rw [← congrArg e (Finset.mem_filter.mp hg).2, he]
        _ = ∑ g ∈ P0, f g * g j :=
            Finset.sum_fiberwise_of_maps_to
              (fun g hg => Finset.mem_image.mpr ⟨g, hg, rfl⟩) _
    refine ⟨(((d.1 + ∑ g ∈ T, g) 2, (d.1 + ∑ g ∈ T, g) 0),
        P0.image fun g => (g 2, g 0)), ?_,
      fun q => ∑ g ∈ P0.filter (fun g => (g 2, g 0) = q), f g, ?_, ?_⟩
    · exact Finset.mem_biUnion.mpr ⟨d, hd, Finset.mem_image.mpr ⟨T,
        Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hTsub, ho4⟩, rfl⟩⟩
    · intro q hq
      have hempty : P0.filter (fun g => (g 2, g 0) = q) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro g hg
        exact hq (Finset.mem_image.mpr
          ⟨g, (Finset.mem_filter.mp hg).1, (Finset.mem_filter.mp hg).2⟩)
      simp [hempty]
    · apply Prod.ext
      · simp only [Prod.fst_add, tw_fst]
        have h1 := hφsum 2 Prod.fst (fun g => rfl)
        have h2 := hcoord 2
        have h3 := hsplit 2
        have h4 := hTsum 2
        have h5 := ho 2
        omega
      · simp only [Prod.snd_add, tw_snd]
        have h1 := hφsum 0 Prod.snd (fun g => rfl)
        have h2 := hcoord 0
        have h3 := hsplit 0
        have h4 := hTsum 0
        have h5 := ho 0
        omega
  · -- 反向：每个投影生成元在 P₀ 中选一个代表元承载其系数。
    rintro ⟨e, he, φ, _hφ, heq⟩
    obtain ⟨d, hd, he⟩ := Finset.mem_biUnion.mp he
    obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨hTpow, ho4⟩ := Finset.mem_filter.mp hT
    set P0 := d.2.filter (fun g => g 4 = 0) with hP0
    set P1 := d.2.filter (fun g => ¬ g 4 = 0) with hP1
    have hTsub : T ⊆ P1 := Finset.mem_powerset.mp hTpow
    have hk : k = (d.1 + ∑ g ∈ T, g) 2
        + ∑ q ∈ P0.image (fun g => (g 2, g 0)), φ q * q.1 := by
      have h := congrArg Prod.fst heq
      simpa [tw_fst] using h
    have hN : N = (d.1 + ∑ g ∈ T, g) 0
        + ∑ q ∈ P0.image (fun g => (g 2, g 0)), φ q * q.2 := by
      have h := congrArg Prod.snd heq
      simpa [tw_snd] using h
    have ho : ∀ i, (d.1 + ∑ g ∈ T, g) i = d.1 i + ∑ g ∈ T, g i := by
      intro i
      have hsum : (∑ g ∈ T, g) i = ∑ g ∈ T, g i := by
        have h := tw_sum_apply (P := T) (f := fun _ => 1) i
        simpa [one_nsmul] using h
      simp [Pi.add_apply, hsum]
    have hdisj : ∀ g : Fin 5 → ℕ, g ∈ P0 → g ∉ P1 ∧ g ∉ T := by
      intro g hg
      have hg4 : g 4 = 0 := (Finset.mem_filter.mp hg).2
      constructor
      · intro hg1
        exact (Finset.mem_filter.mp hg1).2 hg4
      · intro hgT
        exact (Finset.mem_filter.mp (hTsub hgT)).2 hg4
    classical
    set r : ℕ × ℕ → (Fin 5 → ℕ) := fun q =>
      if h : ∃ g ∈ P0, (g 2, g 0) = q then Classical.choose h else 0 with hrdef
    have hr : ∀ q ∈ P0.image (fun g => (g 2, g 0)),
        r q ∈ P0 ∧ ((r q) 2, (r q) 0) = q := by
      intro q hq
      obtain ⟨g, hg, hgq⟩ := Finset.mem_image.mp hq
      have hex : ∃ g ∈ P0, (g 2, g 0) = q := ⟨g, hg, hgq⟩
      rw [hrdef]
      simp only [dite_eq_left hex]
      exact Classical.choose_spec hex
    set f : (Fin 5 → ℕ) → ℕ := fun g =>
      (if g ∈ T then 1 else 0)
        + (if g ∈ P0 ∧ r (g 2, g 0) = g then φ (g 2, g 0) else 0) with hfdef
    have hsplit : ∀ i, (∑ g ∈ P0, f g * g i) + ∑ g ∈ P1, f g * g i
        = ∑ g ∈ d.2, f g * g i :=
      fun i => Finset.sum_filter_add_sum_filter_not d.2 _ _
    have hP1sum : ∀ i, ∑ g ∈ P1, f g * g i = ∑ g ∈ T, g i := by
      intro i
      have hT' : ∑ g ∈ T, g i = ∑ g ∈ P1, if g ∈ T then g i else 0 := by
        have hTeq : T = P1.filter (· ∈ T) := by
          ext g
          simp only [Finset.mem_filter]
          exact ⟨fun h => ⟨hTsub h, h⟩, fun h => h.2⟩
        have h := Finset.sum_filter (s := P1) (p := (· ∈ T)) (f := fun g => g i)
        rwa [← hTeq] at h
      rw [hT']
      apply Finset.sum_congr rfl
      intro g hg
      have hg0 : g ∉ P0 := by
        intro hg0
        exact (hdisj g hg0).1 hg
      show f g * g i = if g ∈ T then g i else 0
      rw [hfdef]
      by_cases hgT : g ∈ T <;> simp [hgT, hg0]
    have hP0sum : ∀ (j : Fin 5) (e : ℕ × ℕ → ℕ),
        (∀ g : Fin 5 → ℕ, e (g 2, g 0) = g j) →
        ∑ g ∈ P0, f g * g j
          = ∑ q ∈ P0.image (fun g => (g 2, g 0)), φ q * e q := by
      intro j e he
      calc ∑ g ∈ P0, f g * g j
          = ∑ q ∈ P0.image (fun g => (g 2, g 0)),
              ∑ g ∈ P0.filter (fun g => (g 2, g 0) = q), f g * g j :=
            (Finset.sum_fiberwise_of_maps_to
              (fun g hg => Finset.mem_image.mpr ⟨g, hg, rfl⟩) _).symm
        _ = ∑ q ∈ P0.image (fun g => (g 2, g 0)), φ q * e q := by
            apply Finset.sum_congr rfl
            intro q hq
            obtain ⟨hrP0, hrq⟩ := hr q hq
            rw [Finset.sum_eq_single (r q)]
            · have hrT : r q ∉ T := (hdisj _ hrP0).2
              have hfr : f (r q) = φ q := by
                rw [hfdef]
                simp [hrT, hrP0, hrq]
              have hrj : (r q) j = e q := by rw [← he (r q), hrq]
              rw [hfr, hrj]
            · intro g hg hgne
              have hgP0 : g ∈ P0 := (Finset.mem_filter.mp hg).1
              have hgq : (g 2, g 0) = q := (Finset.mem_filter.mp hg).2
              have hgT : g ∉ T := (hdisj g hgP0).2
              have hcond : ¬ (g ∈ P0 ∧ r (g 2, g 0) = g) := by
                rintro ⟨-, h⟩
                rw [hgq] at h
                exact hgne h.symm
              show f g * g j = 0
              rw [hfdef]
              simp [hgT, hcond]
            · intro hnotin
              exact absurd (Finset.mem_filter.mpr ⟨hrP0, hrq⟩) hnotin
    have hP0zero : ∑ g ∈ P0, f g * g 4 = 0 := by
      apply Finset.sum_eq_zero
      intro g hg
      simp [(Finset.mem_filter.mp hg).2]
    refine ⟨d.1 + ∑ g ∈ d.2, f g • g, ⟨d, hd, f, ?_, rfl⟩, ?_, ?_, ?_⟩
    · intro g hg
      have hgT : g ∉ T := fun h => hg (Finset.mem_filter.mp (hTsub h)).1
      have hg0 : g ∉ P0 := fun h => hg (Finset.mem_filter.mp h).1
      rw [hfdef]
      simp [hgT, hg0]
    · rw [tw_coord]
      have h1 := ho 4
      have h2 := hsplit 4
      have h3 := hP1sum 4
      omega
    · rw [tw_coord]
      have h1 := ho 2
      have h2 := hsplit 2
      have h3 := hP1sum 2
      have h4 := hP0sum 2 Prod.fst (fun g => rfl)
      omega
    · rw [tw_coord]
      have h1 := ho 0
      have h2 := hsplit 0
      have h3 := hP1sum 0
      have h4 := hP0sum 0 Prod.snd (fun g => rfl)
      omega

end Tw
