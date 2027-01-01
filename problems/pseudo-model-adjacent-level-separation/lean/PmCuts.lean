import PmOrder

/-!
# 伪模型相邻层分离：切完成 A

原文 §2 后半：A 为 D 的切（下闭、无最大元），|A|=2^θ，
D 嵌入 A 且在任意两切之间有 D 的点。
|A|≥2^θ 用显式 D：每个 S⊆ι 给出函数 f_S（β∈S 取 p 否则 0）
的下集切，S 由最小差异坐标处的检验点区分。
-/

open Cardinal

/-- 切：D 的下闭无最大元子集。 -/
def PmA (θ : Cardinal) (ι V : Type) [LinearOrder ι] [WellFoundedLT ι]
    [LinearOrder V] [Zero V] : Type :=
  {a : Set (PmD θ ι V) //
    (∀ x ∈ a, ∀ y < x, y ∈ a) ∧ ∀ x ∈ a, ∃ y ∈ a, x < y}

namespace PmA

variable {θ : Cardinal} {ι V : Type} [LinearOrder ι] [WellFoundedLT ι]
  [LinearOrder V] [Zero V]

instance : LE (PmA θ ι V) := ⟨fun a b => a.1 ⊆ b.1⟩
instance : LT (PmA θ ι V) := ⟨fun a b => a.1 ⊂ b.1⟩

noncomputable instance : LinearOrder (PmA θ ι V) where
  le a b := a.1 ⊆ b.1
  lt a b := a.1 ⊂ b.1
  le_refl _ := Set.Subset.rfl
  le_trans _ _ _ := Set.Subset.trans
  le_antisymm a b h1 h2 := Subtype.ext (Set.Subset.antisymm h1 h2)
  le_total a b := by
    by_contra h
    push_neg at h
    obtain ⟨x, hxa, hxb⟩ := Set.not_subset.mp h.1
    obtain ⟨y, hyb, hya⟩ := Set.not_subset.mp h.2
    rcases lt_trichotomy x y with hxy | rfl | hxy
    · exact hxb (b.2.1 y hyb x hxy)
    · exact hxb hyb
    · exact hya (a.2.1 x hxa y hxy)
  lt_iff_le_not_ge a b := by
    constructor
    · intro h
      exact ⟨h.subset, fun hge => absurd (Set.Subset.antisymm h.subset hge) h.ne⟩
    · intro ⟨h1, h2⟩
      exact ⟨h1, fun heq => h2 heq.ge⟩
  toDecidableLE := Classical.decRel _
  toDecidableEq := Classical.decEq _
  toDecidableLT := Classical.decRel _
  min_def a b := by
    by_cases h : a ≤ b <;> simp [h, min_eq_left, min_eq_right, le_total]
  max_def a b := by
    by_cases h : a ≤ b <;> simp [h, max_eq_left, max_eq_right, le_total]

theorem le_iff {a b : PmA θ ι V} : a ≤ b ↔ a.1 ⊆ b.1 := Iff.rfl
theorem lt_iff {a b : PmA θ ι V} : a < b ↔ a.1 ⊂ b.1 := Iff.rfl

/-- 空切。 -/
def bot : PmA θ ι V := ⟨∅, by simp⟩

/-- 全切（D 无最大元由稠密无端点给出，这里用插值结论的假设形式传入）。 -/
def top (hdense : PmDense (· < · : PmD θ ι V → PmD θ ι V → Prop)) : PmA θ ι V :=
  ⟨Set.univ, fun x _ y _ => trivial, fun x _ => by
    obtain ⟨y, hy⟩ := hdense.2.2.2.2.2 x
    exact ⟨y, trivial, hy⟩⟩

theorem bot_le (a : PmA θ ι V) : bot ≤ a := Set.empty_subset _

theorem bot_lt_iff {a : PmA θ ι V} : bot < a ↔ a ≠ bot := by
  constructor
  · intro h rfl
    exact lt_irrefl _ h
  · intro h
    have hne : a.1.Nonempty := by
      by_contra hne
      rw [Set.not_nonempty_iff_eq_empty] at hne
      exact h (Subtype.ext hne)
    exact ⟨Set.empty_subset _, fun heq => by
      obtain ⟨x, hx⟩ := hne
      exact heq hx⟩

/-- d 的主切 {x | x < d}。 -/
def hat (hdense : PmDense (· < · : PmD θ ι V → PmD θ ι V → Prop))
    (d : PmD θ ι V) : PmA θ ι V :=
  ⟨{x | x < d}, fun x hx y hy => hy.trans hx, fun x hx => by
    obtain ⟨y, hy1, hy2⟩ := hdense.2.2.2.1 x d hx
    exact ⟨y, hy2, hy1⟩⟩

theorem mem_hat {hdense : PmDense (· < · : PmD θ ι V → PmD θ ι V → Prop)}
    {x d : PmD θ ι V} : x ∈ (hat hdense d).1 ↔ x < d := Iff.rfl

theorem hat_strictMono (hdense : PmDense (· < · : PmD θ ι V → PmD θ ι V → Prop)) :
    StrictMono (hat hdense) := by
  intro d e hde
  refine ⟨fun x hx => hx.trans hde, fun heq => ?_⟩
  have : d ∈ (hat hdense e).1 := hde
  exact lt_irrefl d (heq this)

/-- 原文 §2：任意两切之间有 D 的主切。 -/
theorem exists_hat_between (hdense : PmDense (· < · : PmD θ ι V → PmD θ ι V → Prop))
    {a b : PmA θ ι V} (hab : a < b) :
    ∃ d, a < hat hdense d ∧ hat hdense d < b := by
  obtain ⟨t, htb, hta⟩ := Set.exists_of_ssubset hab
  obtain ⟨u, hub, htu⟩ := b.2.2 t htb
  obtain ⟨d, htd, hdu⟩ := hdense.2.2.2.1 t u htu
  refine ⟨d, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro x hxa
    have hxt : x < t := by
      rcases lt_trichotomy x t with h | rfl | h
      · exact h
      · exact absurd hxa hta
      · exact absurd (a.2.1 x hxa t h) hta
    exact hxt.trans htd
  · intro heq
    have : t ∈ (hat hdense d).1 := htd
    exact hta (heq this)
  · intro x hx
    exact b.2.1 u hub x (hx.trans hdu)
  · intro heq
    exact absurd (heq hub) (not_lt.mpr hdu.le)

end PmA

section CutCard

variable {θ : Cardinal} {ι V : Type} [LinearOrder ι] [WellFoundedLT ι]
  [LinearOrder V] [Zero V]
variable (hθ : θ.IsRegular)
variable (hbound : ∀ U : Set ι, #U < θ → ∃ α, ∀ β ∈ U, β < α)
variable (hseg : ∀ α : ι, #{β : ι // β < α} < θ)
variable (hnotop : ∀ α : ι, ∃ β, α < β)
variable (hvp : ∃ v p : V, 0 < v ∧ v < p)

/-- 函数 f:ι→V 的下集切 {x∈D | x 字典序小于 f}。 -/
noncomputable def pm_cutOf (hθ : θ.IsRegular)
    (hbound : ∀ U : Set ι, #U < θ → ∃ α, ∀ β ∈ U, β < α)
    (hnotop : ∀ α : ι, ∃ β, α < β) (hvp : ∃ v p : V, 0 < v ∧ v < p)
    (f : ι → V) : PmA θ ι V := by
  choose v p hv hvp' using hvp
  have hp0 : (0 : V) < p := hv.trans hvp'
  refine ⟨{x | ∃ β, (∀ γ < β, PmD.val x γ = f γ) ∧ PmD.val x β < f β}, ?_⟩
  constructor
  · rintro x ⟨β, hβ1, hβ2⟩ y hyx
    obtain ⟨δ, hδ1, hδ2⟩ := PmD.lt_iff.mp hyx
    rcases lt_trichotomy δ β with hδβ | hδβ | hδβ
    · exact ⟨δ, fun γ hγ => (hδ1 γ hγ).trans (hβ1 γ (hγ.trans hδβ)),
        by rw [hβ1 δ hδβ] at hδ2; exact hδ2⟩
    · rw [hδβ] at hδ1 hδ2
      exact ⟨β, fun γ hγ => (hδ1 γ hγ).trans (hβ1 γ hγ), hδ2.trans hβ2⟩
    · exact ⟨β, fun γ hγ => (hδ1 γ (hγ.trans hδβ)).trans (hβ1 γ hγ),
        by rwa [hδ1 β hδβ]⟩
  · rintro x ⟨β, hβ1, hβ2⟩
    obtain ⟨α, hα⟩ := hbound (Function.support (PmD.val x)) (PmD.support_card x)
    obtain ⟨γ, hγ⟩ := hnotop (max α β)
    have hγα : α < γ := (le_max_left α β).trans_lt hγ
    have hγβ : β < γ := (le_max_right α β).trans_lt hγ
    have hγsupp : γ ∉ Function.support (PmD.val x) :=
      fun h => absurd (hα γ h) (not_lt.mpr hγα.le)
    have hxγ : PmD.val x γ = 0 := PmD.val_eq_zero_of_notMem hγsupp
    set y := PmD.mk (Function.update (PmD.val x) γ p) (by
      have hsing : #({γ} : Set ι) = 1 := by simp
      apply lt_of_le_of_lt _ (hsing ▸ add_lt_of_lt hθ.aleph0_le
        (PmD.support_card x) (one_lt_aleph0.trans_le hθ.aleph0_le))
      apply (mk_le_mk_of_subset _).trans (mk_union_le _ _)
      intro i hi
      by_cases hiγ : i = γ
      · exact Or.inr (by simp [hiγ])
      · apply Or.inl
        simp only [Function.support, ne_eq, Set.mem_setOf_eq] at hi ⊢
        rwa [Function.update_of_ne hiγ] at hi) with hy
    refine ⟨y, ⟨β, fun δ hδ => ?_, ?_⟩, ?_⟩
    · rw [hy, PmD.val_mk, Function.update_of_ne (ne_of_lt (hδ.trans hγβ))]
      exact hβ1 δ hδ
    · rw [hy, PmD.val_mk, Function.update_of_ne (ne_of_lt hγβ)]
      exact hβ2
    · refine PmD.lt_iff.mpr ⟨γ, fun δ hδ => ?_, ?_⟩
      · rw [hy, PmD.val_mk, Function.update_of_ne (ne_of_lt hδ)]
      · rw [hy, PmD.val_mk, Function.update_self, hxγ]
        exact hp0

theorem mem_pm_cutOf {f : ι → V} {x : PmD θ ι V} :
    x ∈ (pm_cutOf hθ hbound hnotop hvp0 f).1 ↔
      ∃ β, (∀ γ < β, PmD.val x γ = f γ) ∧ PmD.val x β < f β := Iff.rfl

include hθ hbound hseg hnotop hvp in
/-- #A = 2^θ。 -/
theorem pmA_card (hι : #ι = θ) (hD : #(PmD θ ι V) = θ) : #(PmA θ ι V) = 2 ^ θ := by
  classical
  have hvp0 := hvp
  obtain ⟨v, p, hv, hvp'⟩ := hvp
  apply le_antisymm
  · calc #(PmA θ ι V) ≤ #(Set (PmD θ ι V)) :=
        mk_le_of_injective Subtype.val_injective
      _ = 2 ^ θ := by rw [mk_set, hD]
  · -- S ↦ f_S 的切，单射
    have hinj : Function.Injective
        (fun S : Set ι => pm_cutOf hθ hbound hnotop hvp0
          (fun β => if β ∈ S then p else 0)) := by
      intro S T hST
      by_contra hne
      -- 最小差异坐标
      have hdiff : ∃ β, (β ∈ S ∧ β ∉ T) ∨ (β ∈ T ∧ β ∉ S) := by
        by_contra h
        push_neg at h
        apply hne
        ext β
        constructor
        · intro hβ
          exact (h β).1 hβ
        · intro hβ
          exact (h β).2 hβ
      obtain ⟨β, hβ, hβmin⟩ := wellFounded_lt.has_min
        {β | (β ∈ S ∧ β ∉ T) ∨ (β ∈ T ∧ β ∉ S)} hdiff
      have hagree : ∀ γ < β, (γ ∈ S ↔ γ ∈ T) := by
        intro γ hγ
        constructor <;> intro hγ'
        · by_contra hγT
          exact (hβmin γ (Or.inl ⟨hγ', hγT⟩)) hγ
        · by_contra hγS
          exact (hβmin γ (Or.inr ⟨hγ', hγS⟩)) hγ
      -- 检验点：β 前与 f_S=f_T 一致，β 处取 v，其后 0
      set xf : ι → V := by
        classical
        exact Function.update
          (fun γ => if γ < β then (if γ ∈ S then p else 0) else 0) β v with hxf
      have hsupp : #(Function.support xf) < θ := by
        have hsing : #({β} : Set ι) = 1 := by simp
        calc #(Function.support xf)
            ≤ #(({γ | γ < β} ∪ {β}) : Set ι) := mk_le_mk_of_subset (by
              intro i hi
              by_cases hiβ : i = β
              · exact Or.inr (by simp [hiβ])
              · apply Or.inl
                simp only [Function.support, ne_eq, Set.mem_setOf_eq] at hi
                rw [hxf, Function.update_of_ne hiβ] at hi
                by_cases hiβ' : i < β
                · exact hiβ'
                · rw [if_neg hiβ'] at hi
                  exact absurd rfl hi)
          _ ≤ #({γ | γ < β} : Set ι) + #({β} : Set ι) := mk_union_le _ _
          _ < θ := by
              rw [hsing]
              exact add_lt_of_lt hθ.aleph0_le (hseg β)
                (one_lt_aleph0.trans_le hθ.aleph0_le)
      set x := PmD.mk xf hsupp with hx
      have hxval : ∀ γ, PmD.val x γ = xf γ := fun γ => rfl
      have hxβ : PmD.val x β = v := by rw [hxval, hxf, Function.update_self]
      have hxlt : ∀ γ < β, PmD.val x γ = (if γ ∈ S then p else 0) := by
        intro γ hγ
        rw [hxval, hxf, Function.update_of_ne (ne_of_lt hγ), if_pos hγ]
      rcases hβ with ⟨hβS, hβT⟩ | ⟨hβT, hβS⟩
      · have hmemS : x ∈ (pm_cutOf hθ hbound hnotop hvp0
            (fun β => if β ∈ S then p else 0)).1 :=
          ⟨β, hxlt, by dsimp only; rw [hxβ, if_pos hβS]; exact hvp'⟩
        dsimp only at hST
        rw [hST] at hmemS
        obtain ⟨δ, hδ1, hδ2⟩ := hmemS
        dsimp only at hδ2
        rcases lt_trichotomy δ β with hδβ | rfl | hδβ
        · have hδT : δ ∈ T := by
            by_contra hδT
            have hδS : δ ∉ S := fun h => hδT ((hagree δ hδβ).mp h)
            simp only [hxlt δ hδβ, if_neg hδS, if_neg hδT] at hδ2
            exact lt_irrefl _ hδ2
          have hδS : δ ∈ S := (hagree δ hδβ).mpr hδT
          simp only [hxlt δ hδβ, if_pos hδS, if_pos hδT] at hδ2
          exact lt_irrefl _ hδ2
        · simp only [hxβ, if_neg hβT] at hδ2
          exact absurd hδ2 (not_lt.mpr hv.le)
        · have := hδ1 β hδβ
          simp only [hxβ, if_neg hβT] at this
          exact absurd this (ne_of_gt hv)
      · have hmemT : x ∈ (pm_cutOf hθ hbound hnotop hvp0
            (fun β => if β ∈ T then p else 0)).1 := by
          refine ⟨β, fun γ hγ => ?_, by dsimp only; rw [hxβ, if_pos hβT]; exact hvp'⟩
          dsimp only
          rw [hxlt γ hγ]
          by_cases hγS : γ ∈ S
          · rw [if_pos hγS, if_pos ((hagree γ hγ).mp hγS)]
          · rw [if_neg hγS, if_neg (fun h => hγS ((hagree γ hγ).mpr h))]
        dsimp only at hST
        rw [← hST] at hmemT
        obtain ⟨δ, hδ1, hδ2⟩ := hmemT
        dsimp only at hδ2
        rcases lt_trichotomy δ β with hδβ | rfl | hδβ
        · have hδS : δ ∈ S := by
            by_contra hδS
            simp only [hxlt δ hδβ, if_neg hδS] at hδ2
            exact lt_irrefl _ hδ2
          simp only [hxlt δ hδβ, if_pos hδS] at hδ2
          exact lt_irrefl _ hδ2
        · simp only [hxβ, if_neg hβS] at hδ2
          exact absurd hδ2 (not_lt.mpr hv.le)
        · have := hδ1 β hδβ
          simp only [hxβ, if_neg hβS] at this
          exact absurd this (ne_of_gt hv)
    calc (2 : Cardinal) ^ θ = #(Set ι) := by rw [mk_set, hι]
      _ ≤ #(PmA θ ι V) := mk_le_of_injective hinj

end CutCard
