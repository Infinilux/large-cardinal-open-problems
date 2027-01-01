module
public import DefectTwoClassification
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

@[expose] public section

open Finset SimpleGraph
namespace DominatedColoring

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- 支配着色的函数表示：每个实际使用的颜色类有公共开邻点。 -/
def dc_col (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ c : G.Coloring (Fin k), ∀ x, ∃ w, ∀ y, c y = c x → G.Adj w y

/-- 与已有支配分划表示完全等价。 -/
theorem dc_col_partition (G : SimpleGraph V) (k : ℕ) :
    dc_col G k ↔ ∃ P, IsDominatedPartition G P ∧ P.card ≤ k := by
  classical
  constructor
  · rintro ⟨c,hc⟩
    let C (i : Fin k) := univ.filter fun x : V => c x = i
    let I : Finset (Fin k) := univ.image c
    let P := I.image C
    have hC {x i} : x ∈ C i ↔ c x = i := by simp [C]
    refine ⟨P,⟨?_,?_,?_⟩,(card_image_le.trans (card_le_univ I)).trans_eq (Fintype.card_fin _)⟩
    · intro S hS
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hS
      obtain ⟨x,-,rfl⟩ := mem_image.mp hi
      obtain ⟨w,hw⟩ := hc x
      exact ⟨⟨x,hC.mpr rfl⟩,fun y hy z hz _ he => c.valid he ((hC.mp hy).trans (hC.mp hz).symm),
        w,fun y hy => hw y (hC.mp hy)⟩
    · intro S hS T hT hST
      obtain ⟨i,-,rfl⟩ := mem_image.mp hS
      obtain ⟨j,-,rfl⟩ := mem_image.mp hT
      exact disjoint_left.mpr fun x hx hy => hST (congrArg C ((hC.mp hx).symm.trans (hC.mp hy)))
    · ext x
      simp only [mem_univ,iff_true]
      apply mem_biUnion.mpr
      refine ⟨C (c x),mem_image.mpr ⟨c x,mem_image.mpr ⟨x,mem_univ _,rfl⟩,rfl⟩,?_⟩
      exact hC.mpr rfl
  · rintro ⟨P,hP,hk⟩
    have hB (x : V) : ∃ S : P, x ∈ S.val := by
      have hx : x ∈ P.biUnion id := hP.2.2.symm ▸ mem_univ x
      obtain ⟨S,hS,hx⟩ := mem_biUnion.mp hx
      exact ⟨⟨S,hS⟩,hx⟩
    let B (x : V) := Classical.choose (hB x)
    have hBx (x) : x ∈ (B x).val := Classical.choose_spec (hB x)
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := P) (β := Fin k)
      (by simpa using hk)
    refine ⟨Coloring.mk (fun x => e (B x)) ?_,?_⟩
    · intro x y hxy he
      have hb := e.injective he
      exact (hP.1 (B x).val (B x).property).2.1 x (hBx x) y
        (hb ▸ hBx y) (G.ne_of_adj hxy) hxy
    · intro x
      obtain ⟨w,hw⟩ := (hP.1 (B x).val (B x).property).2.2
      exact ⟨w,fun y he => hw y (e.injective he ▸ hBx y)⟩

theorem dc_col_chiDom (G : SimpleGraph V) (hne : ∃ P, IsDominatedPartition G P) (k : ℕ) :
    dc_col G k ↔ chiDom G ≤ k := by
  rw [dc_col_partition]
  constructor
  · rintro ⟨P,hP,hk⟩
    exact (Nat.sInf_le (s := {n | ∃ P, IsDominatedPartition G P ∧ P.card = n}) ⟨P,hP,rfl⟩).trans hk
  · intro hk
    obtain ⟨P,hP⟩ := hne
    obtain ⟨Q,hQ,hc⟩ := Nat.sInf_mem (s := {n | ∃ P, IsDominatedPartition G P ∧ P.card = n})
      ⟨P.card,P,hP,rfl⟩
    exact ⟨Q,hQ,hc.trans_le hk⟩

variable {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
  [DecidableEq X] [DecidableEq Y] [DecidableEq Z]

/-- 原构造的四类顶点：待覆盖点、集合、原图顶点、新中心。 -/
abbrev dc_V (X Y Z : Type*) := X ⊕ (Y ⊕ (Z ⊕ Unit))
def dc_x (x : X) : dc_V X Y Z := .inl x
def dc_y (y : Y) : dc_V X Y Z := .inr (.inl y)
def dc_z (z : Z) : dc_V X Y Z := .inr (.inr (.inl z))
def dc_u : dc_V X Y Z := .inr (.inr (.inr ()))

def dc_adj (A : X → Y → Prop) (H : SimpleGraph Z) : dc_V X Y Z → dc_V X Y Z → Prop
  | .inl x, .inr (.inl y) => A x y
  | .inr (.inl y), .inl x => A x y
  | .inr (.inl _), .inr (.inr _) => True
  | .inr (.inr _), .inr (.inl _) => True
  | .inr (.inr (.inl z)), .inr (.inr (.inl w)) => H.Adj z w
  | _,_ => False

def dc_G (A : X → Y → Prop) (H : SimpleGraph Z) : SimpleGraph (dc_V X Y Z) where
  Adj := dc_adj A H
  symm := ⟨by
    intro v w h
    rcases v with x|y|z|u <;> rcases w with x'|y'|z'|u' <;>
      simp_all [dc_adj,adj_comm]⟩
  loopless := ⟨by rintro (x|y|z|u) <;> simp [dc_adj]⟩

omit [Fintype X] [Fintype Y] [Fintype Z] [DecidableEq X] [DecidableEq Y] [DecidableEq Z] in
theorem dc_connected (A : X → Y → Prop) (H : SimpleGraph Z)
    [Nonempty Y] (hA : ∀ x, ∃ y, A x y) : (dc_G A H).Connected := by
  rw [connected_iff_exists_forall_reachable]
  obtain ⟨y₀⟩ := ‹Nonempty Y›
  refine ⟨dc_u,?_⟩
  rintro (x|y|z|u)
  · obtain ⟨y,hy⟩ := hA x
    exact (show (dc_G A H).Adj dc_u (dc_y y) from trivial).reachable.trans
      (show (dc_G A H).Adj (dc_y y) (dc_x x) from hy).reachable
  · exact (show (dc_G A H).Adj dc_u (dc_y y) from trivial).reachable
  · exact (show (dc_G A H).Adj dc_u (dc_y y₀) from trivial).reachable.trans
      (show (dc_G A H).Adj (dc_y y₀) (dc_z z) from trivial).reachable
  · cases u
    exact Reachable.refl _

/-- 集合覆盖数。 -/
def dc_covers (A : X → Y → Prop) (T : Finset Y) : Prop := ∀ x, ∃ y ∈ T, A x y
noncomputable def dc_tau (A : X → Y → Prop) : ℕ := sInf {n | ∃ T, dc_covers A T ∧ T.card = n}

omit [Fintype X] [DecidableEq X] [DecidableEq Y] in
theorem dc_tau_le (A : X → Y → Prop) (hA : ∀ x, ∃ y, A x y) (k : ℕ) :
    dc_tau A ≤ k ↔ ∃ T, dc_covers A T ∧ T.card ≤ k := by
  have hu : dc_covers A univ := fun x => (hA x).imp fun y hy => ⟨mem_univ _,hy⟩
  constructor
  · intro hk
    obtain ⟨T,hT,hc⟩ := Nat.sInf_mem (s := {n | ∃ T, dc_covers A T ∧ T.card = n})
      ⟨univ.card,univ,hu,rfl⟩
    exact ⟨T,hT,hc.trans_le hk⟩
  · rintro ⟨T,hT,hc⟩
    exact (Nat.sInf_le (s := {n | ∃ T, dc_covers A T ∧ T.card = n}) ⟨T,hT,rfl⟩).trans hc

/-- 普通着色的原图色盘，以及集合顶点独占的新颜色。 -/
def dc_pal {k : ℕ} (f : X → Fin k) (c : Z → Fin k) (i₀ : Fin k) : dc_V X Y Z → Fin (k+1)
  | .inl x => (f x).castSucc
  | .inr (.inl _) => Fin.last k
  | .inr (.inr (.inl z)) => (c z).castSucc
  | .inr (.inr (.inr _)) => i₀.castSucc

omit [Fintype X] [Fintype Y] [Fintype Z] [DecidableEq X] [DecidableEq Y] [DecidableEq Z] in
theorem dc_pal_valid (A : X → Y → Prop) (H : SimpleGraph Z) {k : ℕ}
    (f : X → Fin k) (c : H.Coloring (Fin k)) (i₀ : Fin k) :
    ∀ {v w}, (dc_G A H).Adj v w → dc_pal (Y := Y) f c i₀ v ≠ dc_pal f c i₀ w := by
  have hl (i : Fin k) : Fin.last k ≠ i.castSucc := (Fin.castSucc_ne_last i).symm
  rintro (x|y|z|u) (x'|y'|z'|u') h <;>
    simp [dc_G,dc_adj,dc_pal,Fin.castSucc_ne_last,hl] at h ⊢
  exact c.valid h

omit [Fintype X] [Fintype Y] [Fintype Z] [DecidableEq X] [DecidableEq Y] [DecidableEq Z] in
theorem dc_pal_dom (A : X → Y → Prop) (H : SimpleGraph Z) {k : ℕ}
    (f : X → Fin k) (c : H.Coloring (Fin k)) (i₀ : Fin k)
    (hf : ∀ i, ∃ y, ∀ x, f x = i → A x y) : dc_col (dc_G A H) (k+1) := by
  refine ⟨Coloring.mk (dc_pal f c i₀) (dc_pal_valid A H f c i₀),?_⟩
  have he (i : Fin k) :
      ∃ w, ∀ v, dc_pal (Y := Y) f c i₀ v = i.castSucc → (dc_G A H).Adj w v := by
    obtain ⟨y,hy⟩ := hf i
    refine ⟨dc_y y,?_⟩
    have hl (j : Fin k) : Fin.last k ≠ j.castSucc := (Fin.castSucc_ne_last j).symm
    rintro (x|y'|z|u) h <;> simp [dc_pal,dc_G,dc_adj,dc_y,hl] at h ⊢
    exact hy x h
  change ∀ v, ∃ w, ∀ v', dc_pal (Y := Y) f c i₀ v' = dc_pal f c i₀ v → (dc_G A H).Adj w v'
  rintro (x|y|z|u)
  · exact he (f x)
  · refine ⟨dc_u,?_⟩
    rintro (x|y'|z|u) h <;> simp [dc_pal,dc_G,dc_adj,dc_u,Fin.castSucc_ne_last] at h ⊢
  · exact he (c z)
  · exact he i₀


omit [Fintype X] [Fintype Y] [Fintype Z] [DecidableEq X] [DecidableEq Y] [DecidableEq Z] in
/-- 任取一个集合点，其颜色在原图中不能使用。 -/
theorem dc_restrict (A : X → Y → Prop) (H : SimpleGraph Z) {k : ℕ}
    (c : (dc_G A H).Coloring (Fin (k+1))) (y : Y) : H.Colorable k := by
  let T := univ.erase (c (dc_y y))
  have hz (z : Z) : c (dc_z z) ∈ T := by
    simp only [T,mem_erase,mem_univ,and_true]
    exact c.valid (show (dc_G A H).Adj (dc_z z) (dc_y y) from trivial)
  let C : H.Coloring T := Coloring.mk (fun z => ⟨c (dc_z z),hz z⟩) (fun {v w} h he =>
    c.valid (show (dc_G A H).Adj (dc_z v) (dc_z w) from h) (congrArg Subtype.val he))
  have hc : Fintype.card T = k := by simp [T]
  exact hc ▸ C.colorable

omit [Fintype X] [Fintype Y] [Fintype Z] [DecidableEq X] [DecidableEq Y] [DecidableEq Z] in
theorem dc_ordinary (A : X → Y → Prop) (H : SimpleGraph Z)
    [Nonempty Y] [Nonempty Z] (k : ℕ) :
    (dc_G A H).Colorable (k+1) ↔ H.Colorable k := by
  constructor
  · rintro ⟨c⟩
    obtain ⟨y⟩ := ‹Nonempty Y›
    exact dc_restrict A H c y
  · rintro ⟨c⟩
    obtain ⟨z⟩ := ‹Nonempty Z›
    exact ⟨Coloring.mk (dc_pal (fun _ => c z) c (c z))
      (dc_pal_valid A H _ c _)⟩

omit [Fintype Y] [Fintype Z] [DecidableEq X] [DecidableEq Z] in
/-- 支配着色精确等价于同时可给原图着色并覆盖待覆盖点。 -/
theorem dc_dominated (A : X → Y → Prop) (H : SimpleGraph Z)
    [Nonempty Y] [Nonempty Z] (k : ℕ) :
    dc_col (dc_G A H) (k+1) ↔ H.Colorable k ∧
      ∃ T, dc_covers A T ∧ T.card ≤ k := by
  classical
  obtain ⟨y₀⟩ := ‹Nonempty Y›
  obtain ⟨z₀⟩ := ‹Nonempty Z›
  constructor
  · rintro ⟨c,hc⟩
    refine ⟨dc_restrict A H c y₀,?_⟩
    -- 集合顶点的颜色类不能含任何待覆盖点：二者不会有公共邻点。
    have hxne (x : X) : c (dc_x x) ≠ c (dc_y y₀) := by
      intro he
      obtain ⟨w,hw⟩ := hc (dc_x x)
      have h₁ := hw (dc_x x) rfl
      have h₂ := hw (dc_y y₀) he.symm
      rcases w with x'|y'|z'|u <;> simp [dc_G,dc_adj,dc_x,dc_y] at h₁ h₂
    -- 每个其余颜色类内的待覆盖点由同一个集合覆盖。
    have hcov (i : Fin (k+1)) : ∃ y, ∀ x, c (dc_x x) = i → A x y := by
      by_cases h : ∃ x, c (dc_x x) = i
      · obtain ⟨x,hx⟩ := h
        obtain ⟨w,hw⟩ := hc (dc_x x)
        have h₁ := hw (dc_x x) rfl
        rcases w with x'|y'|z'|u <;> simp [dc_G,dc_adj,dc_x] at h₁
        exact ⟨y',fun x' hx' => hw (dc_x x') (hx'.trans hx.symm)⟩
      · exact ⟨y₀,fun x hx => (h ⟨x,hx⟩).elim⟩
    choose q hq using hcov
    let I : Finset (Fin (k+1)) := univ.erase (c (dc_y y₀))
    refine ⟨I.image q,?_,card_image_le.trans (by simp [I,card_erase_of_mem])⟩
    intro x
    exact ⟨q (c (dc_x x)),mem_image.mpr ⟨c (dc_x x),by simp [I,hxne x],rfl⟩,hq _ x rfl⟩
  · rintro ⟨⟨c⟩,T,hT,hk⟩
    -- 将覆盖集合注入原图色盘，不够的颜色用空待覆盖类填充。
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := T) (β := Fin k) (by simpa using hk)
    choose q hq hA using hT
    let f (x : X) := e ⟨q x,hq x⟩
    refine dc_pal_dom A H f c (c z₀) ?_
    intro i
    by_cases h : ∃ x, f x = i
    · obtain ⟨x,hx⟩ := h
      refine ⟨q x,fun x' hx' => ?_⟩
      have he : q x' = q x := congrArg Subtype.val (e.injective (hx'.trans hx.symm))
      rw [← he]
      exact hA x'
    · exact ⟨y₀,fun x hx => (h ⟨x,hx⟩).elim⟩

/-- 两个最优值的精确比较，包含原构造的连通性。 -/
theorem dc_comparison (A : X → Y → Prop) (H : SimpleGraph Z)
    [Nonempty Y] [Nonempty Z] (hA : ∀ x, ∃ y, A x y) :
    (dc_G A H).Connected ∧
    (dc_G A H).chromaticNumber = H.chromaticNumber + 1 ∧
    chiDom (dc_G A H) = max (dc_tau A) H.chromaticNumber.toNat + 1 ∧
    chiDom (dc_G A H) - (dc_G A H).chromaticNumber.toNat =
      dc_tau A - H.chromaticNumber.toNat := by
  let n := H.chromaticNumber.toNat
  let t := max (dc_tau A) n
  have hH : H.Colorable n := H.colorable_chromaticNumber_of_fintype
  have hH' : H.chromaticNumber = (n : ℕ∞) :=
    (ENat.natCast_toNat (H.chromaticNumber_ne_top_iff_exists.mpr ⟨_,hH⟩)).symm
  have hχ : (dc_G A H).chromaticNumber = H.chromaticNumber + 1 := by
    rw [hH',chromaticNumber_eq_iff_colorable_not_colorable]
    refine ⟨(dc_ordinary A H n).mpr hH,?_⟩
    intro h
    cases hn : n with
    | zero =>
      rw [hn] at h
      exact h.isEmpty.false dc_u
    | succ k =>
      rw [hn] at h
      have he := ENat.toNat_le_of_le_natCast ((dc_ordinary A H k).mp h).chromaticNumber_le
      change n ≤ k at he
      omega
  have hd : dc_col (dc_G A H) (t+1) :=
    (dc_dominated A H t).mpr ⟨hH.mono (le_max_right _ _),
      (dc_tau_le A hA t).mp (le_max_left _ _)⟩
  obtain ⟨P,hP,-⟩ := (dc_col_partition _ _).mp hd
  have hne : ∃ P, IsDominatedPartition (dc_G A H) P := ⟨P,hP⟩
  have hle := (dc_col_chiDom _ hne _).mp hd
  have hmin := (dc_col_chiDom _ hne _).mpr (le_refl _)
  have hpos : 0 < chiDom (dc_G A H) := by
    obtain ⟨c,-⟩ := hmin
    exact Nat.zero_lt_of_lt (c dc_u).isLt
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
  rw [hk] at hmin
  obtain ⟨hcolor,hcover⟩ := (dc_dominated A H k).mp hmin
  have hτ := (dc_tau_le A hA k).mpr hcover
  have hn : n ≤ k := ENat.toNat_le_of_le_natCast hcolor.chromaticNumber_le
  have hl : t ≤ k := max_le hτ hn
  have he : chiDom (dc_G A H) = t+1 := by omega
  have hχn : (dc_G A H).chromaticNumber.toNat = n+1 := by
    rw [hχ,hH',← Nat.cast_one,← Nat.cast_add,ENat.toNat_natCast]
  refine ⟨dc_connected A H hA,hχ,he,?_⟩
  rw [he,hχn]
  change max (dc_tau A) n + 1 - (n+1) = dc_tau A - n
  omega

end DominatedColoring
