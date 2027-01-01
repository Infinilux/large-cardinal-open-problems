import PmTheory

/-!
# 伪模型相邻层分离：θ-伪模型与无 θ⁺-伪模型

原文 §4、§5。θ-伪模型：目标为 D 本身，forth 系统为保序部分重命名，
扩展时对 <θ 个新常元逐个用 D 的插值性质选像。
无 θ⁺-伪模型：锚定全部 D 主切常元后，每个切 a 的像 m_a 被锚点夹住，
a↦m_a 单射，与 |A|=2^θ>θ≥|M| 矛盾。
-/

open Cardinal

variable {θ : Cardinal} {ι V : Type} [LinearOrder ι] [WellFoundedLT ι]
  [LinearOrder V] [Zero V]

/-- 目标结构 D 本身。 -/
def pm_structD (hθpos : (0 : Cardinal) < θ) : PmStruct (Option (PmD θ ι V)) where
  kind := (pm_kind : Option (PmD θ ι V) → Bool)
  M := PmD θ ι V
  rel := fun s _ => match s with
    | none => (· < ·)
    | some _ => fun _ _ => False
  const := fun s _ => match s with
    | none => PmD.zero hθpos
    | some x => x

/-- 重命名把 < 送到 <。 -/
theorem pm_rename_none {A : Type} {S : PmStruct (Option A)}
    (hS : S.kind = (pm_kind : Option A → Bool)) (f : PmRename S A) :
    ∃ s, f.toFun none = s ∧ S.kind s = true := ⟨_, rfl, by
  rw [f.kind_pres none]; rfl⟩

/-- 目标为 Option B、种类为 pm_kind 时，重命名把常元送到常元。 -/
theorem pm_rename_some {A B : Type} {S : PmStruct (Option B)}
    (hS : S.kind = (pm_kind : Option B → Bool)) (f : PmRename S A) (a : A) :
    ∃ x, f.toFun (some a) = some x := by
  have h := f.kind_pres (some a)
  rw [hS] at h
  cases hfa : f.toFun (some a) with
  | none => simp [pm_kind, hfa] at h
  | some x => exact ⟨x, rfl⟩

theorem pm_rename_none_eq {A B : Type} {S : PmStruct (Option B)}
    (hS : S.kind = (pm_kind : Option B → Bool)) (f : PmRename S A) :
    f.toFun none = none := by
  have h := f.kind_pres none
  rw [hS] at h
  cases hfa : f.toFun none with
  | none => rfl
  | some x => simp [pm_kind, hfa] at h

section ChooseInterp

variable (hθ : θ.IsRegular)
variable (hbound : ∀ U : Set ι, #U < θ → ∃ α, ∀ β ∈ U, β < α)
variable (hsup : ∀ S : Set V, S.Nonempty → #S < θ → ∃ a, IsLUB S a)
variable (hinf : ∀ S : Set V, S.Nonempty → #S < θ → ∃ a, IsGLB S a)
variable (htop : ∀ a : V, ∃ b, a < b) (hneg : ∃ n : V, n < 0)

include hθ hbound hsup hinf htop hneg in
/-- 插值点的选择函数（假设不满足时取哑值）。 -/
noncomputable def pm_choose_interp (L0 R0 : Set (PmD θ ι V)) : PmD θ ι V :=
  Classical.choose (show ∃ d, #L0 < θ → #R0 < θ →
      (∀ l ∈ L0, ∀ r ∈ R0, l < r) → (∀ l ∈ L0, l < d) ∧ (∀ r ∈ R0, d < r) from by
    by_cases h : #L0 < θ ∧ #R0 < θ ∧ ∀ l ∈ L0, ∀ r ∈ R0, l < r
    · obtain ⟨d, hd1, hd2⟩ := pmD_interp hθ hbound hsup hinf htop hneg h.1 h.2.1 h.2.2
      exact ⟨d, fun _ _ _ => ⟨hd1, hd2⟩⟩
    · exact ⟨PmD.zero hθ.pos, fun h1 h2 h3 => absurd ⟨h1, h2, h3⟩ h⟩)

include hθ hbound hsup hinf htop hneg in
theorem pm_choose_interp_spec (L0 R0 : Set (PmD θ ι V)) :
    #L0 < θ → #R0 < θ → (∀ l ∈ L0, ∀ r ∈ R0, l < r) →
    (∀ l ∈ L0, l < pm_choose_interp hθ hbound hsup hinf htop hneg L0 R0) ∧
    (∀ r ∈ R0, pm_choose_interp hθ hbound hsup hinf htop hneg L0 R0 < r) := by
  have hex : ∃ d, #L0 < θ → #R0 < θ →
      (∀ l ∈ L0, ∀ r ∈ R0, l < r) → (∀ l ∈ L0, l < d) ∧ (∀ r ∈ R0, d < r) := by
    by_cases h : #L0 < θ ∧ #R0 < θ ∧ ∀ l ∈ L0, ∀ r ∈ R0, l < r
    · obtain ⟨d, hd1, hd2⟩ := pmD_interp hθ hbound hsup hinf htop hneg h.1 h.2.1 h.2.2
      exact ⟨d, fun _ _ _ => ⟨hd1, hd2⟩⟩
    · exact ⟨PmD.zero hθ.pos, fun h1 h2 h3 => absurd ⟨h1, h2, h3⟩ h⟩
  exact Classical.choose_spec hex

end ChooseInterp

section Assign

variable (hθ : θ.IsRegular)
variable (hbound : ∀ U : Set ι, #U < θ → ∃ α, ∀ β ∈ U, β < α)
variable (hsup : ∀ S : Set V, S.Nonempty → #S < θ → ∃ a, IsLUB S a)
variable (hinf : ∀ S : Set V, S.Nonempty → #S < θ → ∃ a, IsGLB S a)
variable (htop : ∀ a : V, ∃ b, a < b) (hneg : ∃ n : V, n < 0)
variable {A : Type} [LinearOrder A] {dom C : Set A} {valf : A → PmD θ ι V}
variable {κ : Cardinal} (e : C ≃ κ.ord.ToType)

/-- 对新常元 C 逐个插值选像（按 κ 枚举超限递归）。 -/
noncomputable def pm_assign (hθ : θ.IsRegular)
    (hbound : ∀ U : Set ι, #U < θ → ∃ α, ∀ β ∈ U, β < α)
    (hsup : ∀ S : Set V, S.Nonempty → #S < θ → ∃ a, IsLUB S a)
    (hinf : ∀ S : Set V, S.Nonempty → #S < θ → ∃ a, IsGLB S a)
    (htop : ∀ a : V, ∃ b, a < b) (hneg : ∃ n : V, n < 0)
    (dom : Set A) (valf : A → PmD θ ι V) (e : C ≃ κ.ord.ToType) :
    κ.ord.ToType → PmD θ ι V :=
  WellFounded.fix (C := fun _ => PmD θ ι V) wellFounded_lt fun β rec =>
    pm_choose_interp hθ hbound hsup hinf htop hneg
      ({y | ∃ a, a ∈ dom ∧ a < (e.symm β).1 ∧ y = valf a} ∪
        {y | ∃ γ, ∃ h : γ < β, (e.symm γ).1 < (e.symm β).1 ∧ y = rec γ h})
      ({y | ∃ a, a ∈ dom ∧ (e.symm β).1 < a ∧ y = valf a} ∪
        {y | ∃ γ, ∃ h : γ < β, (e.symm β).1 < (e.symm γ).1 ∧ y = rec γ h})

include hθ hbound hsup hinf htop hneg dom C valf in
theorem pm_assign_eq (β : κ.ord.ToType) :
    pm_assign (dom := dom) (valf := valf) hθ hbound hsup hinf htop hneg e β =
      pm_choose_interp hθ hbound hsup hinf htop hneg
        ({y | ∃ a, a ∈ dom ∧ a < (e.symm β).1 ∧ y = valf a} ∪
          {y | ∃ γ, γ < β ∧ (e.symm γ).1 < (e.symm β).1 ∧
            y = pm_assign (dom := dom) (valf := valf) hθ hbound hsup hinf htop hneg e γ})
        ({y | ∃ a, a ∈ dom ∧ (e.symm β).1 < a ∧ y = valf a} ∪
          {y | ∃ γ, γ < β ∧ (e.symm β).1 < (e.symm γ).1 ∧
            y = pm_assign (dom := dom) (valf := valf) hθ hbound hsup hinf htop hneg e γ}) := by
  unfold pm_assign
  rw [WellFounded.fix_eq]
  congr 1 <;> ext y <;>
    simp only [Set.mem_union, Set.mem_setOf_eq, exists_prop, and_assoc]

include hθ hbound hsup hinf htop hneg in
/-- 选像保持保序性：与旧像、新像之间都按 A 的序。 -/
theorem pm_assign_spec (hdom : #dom < θ) (hC : #C < θ) (hκ : κ = #C)
    (hvalf : ∀ a ∈ dom, ∀ b ∈ dom, a < b → valf a < valf b) (β : κ.ord.ToType) :
    (∀ a ∈ dom, a < (e.symm β).1 →
      valf a < pm_assign (dom := dom) (valf := valf) hθ hbound hsup hinf htop hneg e β) ∧
    (∀ a ∈ dom, (e.symm β).1 < a →
      pm_assign (dom := dom) (valf := valf) hθ hbound hsup hinf htop hneg e β < valf a) ∧
    (∀ γ < β, (e.symm γ).1 < (e.symm β).1 →
      pm_assign (dom := dom) (valf := valf) hθ hbound hsup hinf htop hneg e γ <
        pm_assign (dom := dom) (valf := valf) hθ hbound hsup hinf htop hneg e β) ∧
    (∀ γ < β, (e.symm β).1 < (e.symm γ).1 →
      pm_assign (dom := dom) (valf := valf) hθ hbound hsup hinf htop hneg e β <
        pm_assign (dom := dom) (valf := valf) hθ hbound hsup hinf htop hneg e γ) := by
  induction β using WellFoundedLT.induction with
  | ind β IH =>
    set v := pm_assign (dom := dom) (valf := valf) hθ hbound hsup hinf htop hneg e with hv
    set L0 := {y | ∃ a, a ∈ dom ∧ a < (e.symm β).1 ∧ y = valf a} ∪
      {y | ∃ γ, γ < β ∧ (e.symm γ).1 < (e.symm β).1 ∧ y = v γ} with hL0
    set R0 := {y | ∃ a, a ∈ dom ∧ (e.symm β).1 < a ∧ y = valf a} ∪
      {y | ∃ γ, γ < β ∧ (e.symm β).1 < (e.symm γ).1 ∧ y = v γ} with hR0
    have hκθ : κ < θ := hκ ▸ hC
    have hcard : ∀ S0 : Set (PmD θ ι V),
        S0 = {y | ∃ a, a ∈ dom ∧ a < (e.symm β).1 ∧ y = valf a} ∨
        S0 = {y | ∃ a, a ∈ dom ∧ (e.symm β).1 < a ∧ y = valf a} → #S0 < θ := by
      intro S0 hS0
      have hsub : S0 ⊆ valf '' dom := by
        rcases hS0 with rfl | rfl <;> rintro _ ⟨a, ha, -, rfl⟩ <;> exact ⟨a, ha, rfl⟩
      exact ((mk_le_mk_of_subset hsub).trans mk_image_le).trans_lt hdom
    have hcard2 : ∀ S0 : Set (PmD θ ι V),
        (∃ P : κ.ord.ToType → Prop, S0 = {y | ∃ γ, γ < β ∧ P γ ∧ y = v γ}) →
        #S0 < θ := by
      rintro S0 ⟨P, rfl⟩
      have hsub : {y | ∃ γ, γ < β ∧ P γ ∧ y = v γ} ⊆
          v '' Set.univ := by
        rintro _ ⟨γ, -, -, rfl⟩
        exact ⟨γ, trivial, rfl⟩
      calc #{y | ∃ γ, γ < β ∧ P γ ∧ y = v γ}
          ≤ #(v '' Set.univ) := mk_le_mk_of_subset hsub
        _ ≤ #(κ.ord.ToType) := mk_image_le.trans_eq (by simp)
        _ = κ := mk_ord_toType κ
        _ < θ := hκθ
    have hL0card : #L0 < θ := by
      rw [hL0]
      exact ((mk_union_le _ _).trans_lt (add_lt_of_lt hθ.aleph0_le
        (hcard _ (Or.inl rfl)) (hcard2 _ ⟨_, rfl⟩)))
    have hR0card : #R0 < θ := by
      rw [hR0]
      exact ((mk_union_le _ _).trans_lt (add_lt_of_lt hθ.aleph0_le
        (hcard _ (Or.inr rfl)) (hcard2 _ ⟨_, rfl⟩)))
    have hLR : ∀ l ∈ L0, ∀ r ∈ R0, l < r := by
      intro l hl r hr
      rcases hl with ⟨a, ha, ha2, rfl⟩ | ⟨γ, hγβ, hγ, rfl⟩ <;>
        rcases hr with ⟨a', ha', ha2', rfl⟩ | ⟨δ, hδβ, hδ, rfl⟩
      · exact hvalf a ha a' ha' (ha2.trans ha2')
      · exact (IH δ hδβ).1 a ha (ha2.trans hδ)
      · exact (IH γ hγβ).2.1 a' ha' (hγ.trans ha2')
      · rcases lt_trichotomy γ δ with hγδ | rfl | hγδ
        · exact (IH δ hδβ).2.2.1 γ hγδ (hγ.trans hδ)
        · exact absurd (hγ.trans hδ) (lt_irrefl _)
        · exact (IH γ hγβ).2.2.2 δ hγδ (hγ.trans hδ)
    have hspec := pm_choose_interp_spec hθ hbound hsup hinf htop hneg L0 R0
      hL0card hR0card hLR
    have hvβ : v β = pm_choose_interp hθ hbound hsup hinf htop hneg L0 R0 :=
      pm_assign_eq hθ hbound hsup hinf htop hneg e β
    rw [hvβ]
    refine ⟨fun a ha hlt => hspec.1 _ (Or.inl ⟨a, ha, hlt, rfl⟩),
      fun a ha hlt => hspec.2 _ (Or.inl ⟨a, ha, hlt, rfl⟩),
      fun γ hγβ hlt => hspec.1 _ (Or.inr ⟨γ, hγβ, hlt, rfl⟩),
      fun γ hγβ hlt => hspec.2 _ (Or.inr ⟨γ, hγβ, hlt, rfl⟩)⟩

end Assign

section Pseudo

variable (hθ : θ.IsRegular)
variable (hbound : ∀ U : Set ι, #U < θ → ∃ α, ∀ β ∈ U, β < α)
variable (hsup : ∀ S : Set V, S.Nonempty → #S < θ → ∃ a, IsLUB S a)
variable (hinf : ∀ S : Set V, S.Nonempty → #S < θ → ∃ a, IsGLB S a)
variable (htop : ∀ a : V, ∃ b, a < b) (hneg : ∃ n : V, n < 0)
variable (hDcard : #(PmD θ ι V) = θ)

include hθ hbound hsup hinf htop hneg hDcard in
/-- 原文 §4：T 有 θ-伪模型（D 本身，保序重命名 forth 系统）。 -/
theorem pm_pseudo : PmPseudo θ θ (PmA θ ι V) := by
  set S := pm_structD (θ := θ) (ι := ι) (V := V) hθ.pos with hS
  have hkind : S.kind = pm_kind := rfl
  set F : Set (PmRename S (PmA θ ι V)) := {f | #f.source < θ ∧
    ∀ a b x y, some a ∈ f.source → some b ∈ f.source →
      f.toFun (some a) = some x → f.toFun (some b) = some y → a < b → x < y} with hF
  refine ⟨Option (PmD θ ι V), S, F, ?_, fun f hf => hf.1, ?_, ?_⟩
  · -- 空重命名
    refine ⟨{ source := ∅
              toFun := fun s => match s with
                | none => none
                | some _ => some (PmD.zero hθ.pos)
              inj := Set.injOn_empty _
              kind_pres := fun s => by cases s <;> rfl }, ⟨?_, ?_⟩, rfl⟩
    · simp [hθ.pos]
    · simp
  · -- forth 扩展
    intro f hf σ hσ
    -- 旧常元集 dom 与其像 valf
    set dom := {a | some a ∈ f.source} with hdom
    have hdomcard : #dom < θ := by
      have hle : #dom ≤ #f.source := by
        apply mk_le_of_injective (f := fun a : dom => (⟨some a.1, a.2⟩ : f.source))
        intro a b hab
        exact Subtype.ext (Option.some_injective _ (Subtype.ext_iff.mp hab))
      exact hle.trans_lt hf.1
    have hvalf_ex : ∀ a, ∃ x, some a ∈ f.source → f.toFun (some a) = some x := by
      intro a
      obtain ⟨x, hx⟩ := pm_rename_some hkind f a
      exact ⟨x, fun _ => hx⟩
    choose valf hvalf using hvalf_ex
    have hvalf_order : ∀ a ∈ dom, ∀ b ∈ dom, a < b → valf a < valf b := by
      intro a ha b hb hab
      exact hf.2 a b (valf a) (valf b) ha hb (hvalf a ha) (hvalf b hb) hab
    -- 新常元集 C
    set C := {a | some a ∈ σ ∧ some a ∉ f.source} with hC
    have hCcard : #C < θ := by
      have hle : #C ≤ #σ := by
        apply mk_le_of_injective (f := fun a : C => (⟨some a.1, a.2.1⟩ : σ))
        intro a b hab
        exact Subtype.ext (Option.some_injective _ (Subtype.ext_iff.mp hab))
      exact hle.trans_lt hσ
    -- 枚举 C
    obtain ⟨e⟩ : Nonempty (C ≃ (#C).ord.ToType) := by
      rw [← Cardinal.eq]
      simp
    set v := pm_assign (dom := dom) (valf := valf) hθ hbound hsup hinf htop hneg e with hv
    have hvspec := pm_assign_spec hθ hbound hsup hinf htop hneg e
      hdomcard hCcard rfl hvalf_order
    -- 新重命名 g
    set g : PmRename S (PmA θ ι V) :=
      { source := f.source ∪ σ
        toFun := by
          classical
          exact fun s => if s ∈ f.source then f.toFun s else
            match s with
            | none => none
            | some a => if h : a ∈ C then some (v (e ⟨a, h⟩))
              else some (PmD.zero hθ.pos)
        inj := by
          classical
          intro s hs t ht hst
          -- s,t 的像形式
          have hform : ∀ u ∈ f.source ∪ σ, ∃ w, (if u ∈ f.source then f.toFun u else
              match u with
              | none => none
              | some a => if h : a ∈ C then some (v (e ⟨a, h⟩))
                else some (PmD.zero hθ.pos)) =
              match u with | none => none | some _ => some w := by
            intro u hu
            cases u with
            | none =>
              by_cases hu' : (none : Option (PmA θ ι V)) ∈ f.source
              · simp only [hu', ↓reduceIte, pm_rename_none_eq hkind f]
                exact ⟨PmD.zero hθ.pos, trivial⟩
              · rw [if_neg hu']
                exact ⟨PmD.zero hθ.pos, rfl⟩
            | some a =>
              by_cases hu' : some a ∈ f.source
              · simp only [hu', ↓reduceIte]
                obtain ⟨x, hx⟩ := pm_rename_some hkind f a
                exact ⟨x, hx⟩
              · rw [if_neg hu']
                dsimp only
                by_cases haC : a ∈ C
                · rw [dif_pos haC]
                  exact ⟨v (e ⟨a, haC⟩), rfl⟩
                · rw [dif_neg haC]
                  exact ⟨PmD.zero hθ.pos, rfl⟩
          obtain ⟨ws, hws⟩ := hform s hs
          obtain ⟨wt, hwt⟩ := hform t ht
          dsimp only at hst
          rw [hws, hwt] at hst
          cases s with
          | none =>
            cases t with
            | none => rfl
            | some b => simp at hst
          | some a =>
            cases t with
            | none => simp at hst
            | some b =>
              simp only [Option.some.injEq] at hst
              -- ws, wt 分别是旧像或新像
              have hws' : (a ∈ dom ∧ ws = valf a) ∨
                  (∃ h : a ∈ C, ws = v (e ⟨a, h⟩)) := by
                by_cases ha : some a ∈ f.source
                · left
                  refine ⟨ha, ?_⟩
                  have : (if some a ∈ f.source then f.toFun (some a) else
                      match some a with
                      | none => none
                      | some a' => if h : a' ∈ C then some (v (e ⟨a', h⟩))
                        else some (PmD.zero hθ.pos)) = some ws := hws
                  rw [if_pos ha, hvalf a ha] at this
                  exact (Option.some_injective _ this).symm
                · right
                  have haC : a ∈ C := by
                    refine ⟨?_, ha⟩
                    rcases hs with hs | hs
                    · exact absurd hs ha
                    · exact hs
                  refine ⟨haC, ?_⟩
                  have : (if some a ∈ f.source then f.toFun (some a) else
                      match some a with
                      | none => none
                      | some a' => if h : a' ∈ C then some (v (e ⟨a', h⟩))
                        else some (PmD.zero hθ.pos)) = some ws := hws
                  dsimp only at this
                  rw [if_neg ha, dif_pos haC] at this
                  exact (Option.some_injective _ this).symm
              have hwt' : (b ∈ dom ∧ wt = valf b) ∨
                  (∃ h : b ∈ C, wt = v (e ⟨b, h⟩)) := by
                by_cases hb : some b ∈ f.source
                · left
                  refine ⟨hb, ?_⟩
                  have : (if some b ∈ f.source then f.toFun (some b) else
                      match some b with
                      | none => none
                      | some b' => if h : b' ∈ C then some (v (e ⟨b', h⟩))
                        else some (PmD.zero hθ.pos)) = some wt := hwt
                  rw [if_pos hb, hvalf b hb] at this
                  exact (Option.some_injective _ this).symm
                · right
                  have hbC : b ∈ C := by
                    refine ⟨?_, hb⟩
                    rcases ht with ht | ht
                    · exact absurd ht hb
                    · exact ht
                  refine ⟨hbC, ?_⟩
                  have : (if some b ∈ f.source then f.toFun (some b) else
                      match some b with
                      | none => none
                      | some b' => if h : b' ∈ C then some (v (e ⟨b', h⟩))
                        else some (PmD.zero hθ.pos)) = some wt := hwt
                  dsimp only at this
                  rw [if_neg hb, dif_pos hbC] at this
                  exact (Option.some_injective _ this).symm
              by_contra hne
              have hab : a ≠ b := fun h => hne (by rw [h])
              rcases hws' with ⟨hadom, rfl⟩ | ⟨haC, rfl⟩ <;>
                rcases hwt' with ⟨hbdom, rfl⟩ | ⟨hbC, rfl⟩
              · rcases lt_trichotomy a b with h | h | h
                · exact absurd hst (ne_of_lt (hvalf_order a hadom b hbdom h))
                · exact hab h
                · exact absurd hst (ne_of_gt (hvalf_order b hbdom a hadom h))
              · -- a 旧 b 新：valf a ≠ v (e ⟨b,_⟩)
                have hbC' : b ∈ C := hbC
                rcases lt_trichotomy a b with h | h | h
                · have hlt := (hvspec (e ⟨b, hbC'⟩)).1 a hadom (by
                    simpa using h)
                  exact absurd hst (ne_of_lt hlt)
                · exact hab h
                · have hlt := (hvspec (e ⟨b, hbC'⟩)).2.1 a hadom (by
                    simpa using h)
                  exact absurd hst (ne_of_gt hlt)
              · rcases lt_trichotomy a b with h | h | h
                · have hlt := (hvspec (e ⟨a, haC⟩)).2.1 b hbdom (by
                    simpa using h)
                  exact absurd hst (ne_of_lt hlt)
                · exact hab h
                · have hlt := (hvspec (e ⟨a, haC⟩)).1 b hbdom (by
                    simpa using h)
                  exact absurd hst (ne_of_gt hlt)
              · -- 皆新
                rcases lt_trichotomy a b with h | h | h
                · have hlt : v (e ⟨a, haC⟩) < v (e ⟨b, hbC⟩) := by
                    rcases lt_trichotomy (e ⟨a, haC⟩) (e ⟨b, hbC⟩) with hidx | hidx | hidx
                    · exact (hvspec (e ⟨b, hbC⟩)).2.2.1 _ hidx (by simpa using h)
                    · have : (⟨a, haC⟩ : C) = ⟨b, hbC⟩ := e.injective hidx
                      exact absurd (Subtype.ext_iff.mp this) hab
                    · exact (hvspec (e ⟨a, haC⟩)).2.2.2 _ hidx (by simpa using h)
                  exact absurd hst (ne_of_lt hlt)
                · exact hab h
                · have hlt : v (e ⟨b, hbC⟩) < v (e ⟨a, haC⟩) := by
                    rcases lt_trichotomy (e ⟨b, hbC⟩) (e ⟨a, haC⟩) with hidx | hidx | hidx
                    · exact (hvspec (e ⟨a, haC⟩)).2.2.1 _ hidx (by simpa using h)
                    · have : (⟨b, hbC⟩ : C) = ⟨a, haC⟩ := e.injective hidx
                      exact absurd (Subtype.ext_iff.mp this) (Ne.symm hab)
                    · exact (hvspec (e ⟨b, hbC⟩)).2.2.2 _ hidx (by simpa using h)
                  exact absurd hst (ne_of_gt hlt)
        kind_pres := by
          classical
          intro s
          show S.kind (if s ∈ f.source then f.toFun s else
            match s with
            | none => none
            | some a => if h : a ∈ C then some (v (e ⟨a, h⟩))
              else some (PmD.zero hθ.pos)) = pm_kind s
          by_cases hs : s ∈ f.source
          · rw [if_pos hs]
            exact f.kind_pres s
          · rw [if_neg hs]
            cases s with
            | none => rfl
            | some a =>
              by_cases haC : a ∈ C <;> simp [haC, hkind, pm_kind] } with hg
    refine ⟨g, ⟨?_, ?_⟩, Set.subset_union_left, ?_, Set.subset_union_right⟩
    · exact ((mk_union_le f.source σ).trans_lt
        (add_lt_of_lt hθ.aleph0_le hf.1 hσ))
    · -- g 保序
      intro a b x y ha hb hax hby hab
      have hform : ∀ (c : PmA θ ι V) (z : PmD θ ι V), some c ∈ g.source →
          g.toFun (some c) = some z →
          (c ∈ dom ∧ z = valf c) ∨ (∃ h : c ∈ C, z = v (e ⟨c, h⟩)) := by
        intro c z hc hcz
        by_cases hc' : some c ∈ f.source
        · left
          refine ⟨hc', ?_⟩
          have : g.toFun (some c) = f.toFun (some c) := if_pos hc'
          rw [this, hvalf c hc'] at hcz
          exact (Option.some_injective _ hcz).symm
        · right
          have hcC : c ∈ C := by
            refine ⟨?_, hc'⟩
            rcases hc with hc | hc
            · exact absurd hc hc'
            · exact hc
          refine ⟨hcC, ?_⟩
          have : g.toFun (some c) = some (v (e ⟨c, hcC⟩)) := by
            classical
            show (if some c ∈ f.source then f.toFun (some c) else _) = _
            rw [if_neg hc']
            dsimp only
            rw [dif_pos hcC]
          rw [this] at hcz
          exact (Option.some_injective _ hcz).symm
      rcases hform a x ha hax with ⟨hadom, rfl⟩ | ⟨haC, rfl⟩ <;>
        rcases hform b y hb hby with ⟨hbdom, rfl⟩ | ⟨hbC, rfl⟩
      · exact hvalf_order a hadom b hbdom hab
      · exact (hvspec (e ⟨b, hbC⟩)).1 a hadom (by simpa using hab)
      · exact (hvspec (e ⟨a, haC⟩)).2.1 b hbdom (by simpa using hab)
      · rcases lt_trichotomy (e ⟨a, haC⟩) (e ⟨b, hbC⟩) with hidx | hidx | hidx
        · exact (hvspec (e ⟨b, hbC⟩)).2.2.1 _ hidx (by simpa using hab)
        · have : (⟨a, haC⟩ : C) = ⟨b, hbC⟩ := e.injective hidx
          rw [Subtype.ext_iff] at this
          change a = b at this
          exact absurd hab (by rw [this]; exact lt_irrefl _)
        · exact (hvspec (e ⟨a, haC⟩)).2.2.2 _ hidx (by simpa using hab)
    · intro s hs
      classical
      show (if s ∈ f.source then f.toFun s else _) = f.toFun s
      rw [if_pos hs]
  · -- 满足
    intro f hf φ hφ
    have hdense : PmDense (· < · : PmD θ ι V → PmD θ ι V → Prop) :=
      pmD_dense hθ hbound hsup hinf htop hneg
    cases φ with
    | orderAx =>
      show PmDense (S.rel (f.toFun none) _)
      have hrel : ∀ (s : Option (PmD θ ι V)) (h : S.kind s = true), s = none →
          S.rel s h = (· < · : PmD θ ι V → PmD θ ι V → Prop) := by
        intro s h hs
        subst hs
        rfl
      rw [hrel _ (f.kind_pres none) (pm_rename_none_eq hkind f)]
      exact hdense
    | cardAx =>
      show #S.M ≤ θ
      exact hDcard.le
    | cmp a b hab =>
      have ha : some a ∈ f.source := hφ (by simp [pm_support])
      have hb : some b ∈ f.source := hφ (by simp [pm_support])
      obtain ⟨x, hx⟩ := pm_rename_some hkind f a
      obtain ⟨y, hy⟩ := pm_rename_some hkind f b
      have hxy : x < y := hf.2 a b x y ha hb hx hy hab
      show S.rel (f.toFun none) _ (S.const (f.toFun (some a)) _)
        (S.const (f.toFun (some b)) _)
      have hrel : ∀ (s : Option (PmD θ ι V)) (h : S.kind s = true), s = none →
          S.rel s h = (· < · : PmD θ ι V → PmD θ ι V → Prop) := by
        intro s h hs
        subst hs
        rfl
      rw [hrel _ (f.kind_pres none) (pm_rename_none_eq hkind f)]
      simp only [hx, hy]
      exact hxy

end Pseudo

section NoPseudo

variable (hθ : θ.IsRegular)
variable (hbound : ∀ U : Set ι, #U < θ → ∃ α, ∀ β ∈ U, β < α)
variable (hsup : ∀ S : Set V, S.Nonempty → #S < θ → ∃ a, IsLUB S a)
variable (hinf : ∀ S : Set V, S.Nonempty → #S < θ → ∃ a, IsGLB S a)
variable (htop : ∀ a : V, ∃ b, a < b) (hneg : ∃ n : V, n < 0)
variable (hDcard : #(PmD θ ι V) = θ) (hAcard : #(PmA θ ι V) = 2 ^ θ)

include hθ hbound hsup hinf htop hneg hDcard hAcard in
/-- 原文 §5：T 无 θ⁺-伪模型。 -/
theorem pm_no_pseudo : ¬ PmPseudo θ (Order.succ θ) (PmA θ ι V) := by
  rintro ⟨τ', S, F, ⟨f₀, hf₀, hf₀src⟩, hsrc, hforth, hsat⟩
  have hdense : PmDense (· < · : PmD θ ι V → PmD θ ι V → Prop) :=
    pmD_dense hθ hbound hsup hinf htop hneg
  -- 基数界句子由空重命名检验：|M|≤θ
  have hM : #S.M ≤ θ := hsat f₀ hf₀ .cardAx (by simp [pm_support, hf₀src])
  -- 锚定 {<}∪{c_{d̂}}
  set σ₀ : Set (Option (PmA θ ι V)) :=
    {none} ∪ some '' Set.range (PmA.hat hdense) with hσ₀
  have hσ₀card : #σ₀ < Order.succ θ := by
    apply Order.lt_succ_iff.mpr
    calc #σ₀ ≤ #({none} : Set (Option (PmA θ ι V))) +
          #(some '' Set.range (PmA.hat hdense)) := mk_union_le _ _
      _ ≤ 1 + θ := by
          apply add_le_add (by simp)
          calc #(some '' Set.range (PmA.hat hdense))
              ≤ #(Set.range (PmA.hat hdense)) := mk_image_le
            _ ≤ #(PmD θ ι V) := mk_range_le
            _ = θ := hDcard
      _ ≤ θ + θ := add_le_add (one_le_aleph0.trans hθ.aleph0_le) le_rfl
      _ = θ := add_eq_self hθ.aleph0_le
  obtain ⟨f, hfF, -, -, hfσ₀⟩ := hforth f₀ hf₀ σ₀ hσ₀card
  have hnone : none ∈ f.source := hfσ₀ (Or.inl rfl)
  have hhat : ∀ d, some (PmA.hat hdense d) ∈ f.source :=
    fun d => hfσ₀ (Or.inr ⟨PmA.hat hdense d, ⟨d, rfl⟩, rfl⟩)
  -- 序公理给出 R 为稠密线性序
  have hR : PmDense (S.rel (f.toFun none) (f.kind_pres none)) :=
    hsat f hfF .orderAx (by
      intro s hs
      simp only [pm_support, Set.mem_singleton_iff] at hs
      rw [hs]
      exact hnone)
  -- 每切 a 选扩展 f_a 与像 m_a
  have hex : ∀ a : PmA θ ι V, ∃ g ∈ F, f.source ⊆ g.source ∧
      (∀ s ∈ f.source, g.toFun s = f.toFun s) ∧ some a ∈ g.source := by
    intro a
    obtain ⟨g, hgF, h1, h2, h3⟩ := hforth f hfF {some a} (by
      simp only [mk_singleton]
      exact Order.lt_succ_iff.mpr (one_le_aleph0.trans hθ.aleph0_le))
    exact ⟨g, hgF, h1, h2, h3 rfl⟩
  choose fa hfaF hfa_sub hfa_agree hfa_mem using hex
  set m : PmA θ ι V → S.M := fun a =>
    S.const (fa a |>.toFun (some a)) ((fa a).kind_pres (some a)) with hm
  -- a<b ⇒ R (m a) (m b)，故 m 单射
  have hmono : ∀ a b : PmA θ ι V, a < b →
      S.rel (f.toFun none) (f.kind_pres none) (m a) (m b) := by
    intro a b hab
    obtain ⟨d, had, hdb⟩ := PmA.exists_hat_between hdense hab
    have h1 : S.rel (f.toFun none) (f.kind_pres none) (m a)
        (S.const (f.toFun (some (PmA.hat hdense d))) (f.kind_pres _)) := by
      have hsat1 := hsat (fa a) (hfaF a) (.cmp a (PmA.hat hdense d) had) (by
        intro s hs
        simp only [pm_support, Set.mem_insert_iff, Set.mem_singleton_iff] at hs
        rcases hs with rfl | rfl | rfl
        · exact hfa_sub a hnone
        · exact hfa_mem a
        · exact hfa_sub a (hhat d))
      have hsat1' : S.rel ((fa a).toFun none) ((fa a).kind_pres none)
          (S.const ((fa a).toFun (some a)) ((fa a).kind_pres (some a)))
          (S.const ((fa a).toFun (some (PmA.hat hdense d)))
            ((fa a).kind_pres _)) := hsat1
      simpa only [hfa_agree a none hnone, hfa_agree a _ (hhat d)] using hsat1'
    have h2 : S.rel (f.toFun none) (f.kind_pres none)
        (S.const (f.toFun (some (PmA.hat hdense d))) (f.kind_pres _)) (m b) := by
      have hsat2 := hsat (fa b) (hfaF b) (.cmp (PmA.hat hdense d) b hdb) (by
        intro s hs
        simp only [pm_support, Set.mem_insert_iff, Set.mem_singleton_iff] at hs
        rcases hs with rfl | rfl | rfl
        · exact hfa_sub b hnone
        · exact hfa_sub b (hhat d)
        · exact hfa_mem b)
      have hsat2' : S.rel ((fa b).toFun none) ((fa b).kind_pres none)
          (S.const ((fa b).toFun (some (PmA.hat hdense d)))
            ((fa b).kind_pres _))
          (S.const ((fa b).toFun (some b)) ((fa b).kind_pres (some b))) := hsat2
      simpa only [hfa_agree b none hnone, hfa_agree b _ (hhat d)] using hsat2'
    exact hR.2.1 _ _ _ h1 h2
  have hinj : Function.Injective m := by
    intro a b hab
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · have := hmono a b h
      rw [hab] at this
      exact hR.1 _ this
    · have := hmono b a h
      rw [hab] at this
      exact hR.1 _ this
  have : (2 : Cardinal) ^ θ ≤ θ := by
    calc (2 : Cardinal) ^ θ = #(PmA θ ι V) := hAcard.symm
      _ ≤ #S.M := mk_le_of_injective hinj
      _ ≤ θ := hM
  exact absurd this (not_le.mpr (cantor θ))

end NoPseudo

section AbstractMain

variable (hθ : θ.IsRegular) (hpow : ∀ κ < θ, θ ^ κ ≤ θ)
variable (hι : #ι = θ)
variable (hbound : ∀ U : Set ι, #U < θ → ∃ α, ∀ β ∈ U, β < α)
variable (hseg : ∀ α : ι, #{β : ι // β < α} < θ)
variable (hnotop : ∀ α : ι, ∃ β, α < β)
variable (hV : #V ≤ θ)
variable (hsup : ∀ S : Set V, S.Nonempty → #S < θ → ∃ a, IsLUB S a)
variable (hinf : ∀ S : Set V, S.Nonempty → #S < θ → ∃ a, IsGLB S a)
variable (htop : ∀ a : V, ∃ b, a < b) (hneg : ∃ n : V, n < 0)
variable (hvp : ∃ v p : V, 0 < v ∧ v < p)

include hθ hpow hι hbound hseg hnotop hV hsup hinf htop hneg hvp in
/-- 原文定理（抽象 ι,V 版）：|T|=2^θ、局部模型、θ-伪模型、无 θ⁺-伪模型。 -/
theorem pm_main_abstract :
    #(PmSentence (PmA θ ι V)) = 2 ^ θ ∧
    PmLocal θ (PmA θ ι V) ∧
    PmPseudo θ θ (PmA θ ι V) ∧
    ¬ PmPseudo θ (Order.succ θ) (PmA θ ι V) := by
  have hdense : PmDense (· < · : PmD θ ι V → PmD θ ι V → Prop) :=
    pmD_dense hθ hbound hsup hinf htop hneg
  have hDcard : #(PmD θ ι V) = θ :=
    pmD_card hθ hpow hι hbound hseg hV hvp
  have hAcard : #(PmA θ ι V) = 2 ^ θ :=
    pmA_card hθ hbound hseg hnotop hvp hι hDcard
  exact ⟨pm_sentence_card hθ hdense hAcard, pm_local hθ,
    pm_pseudo hθ hbound hsup hinf htop hneg hDcard,
    pm_no_pseudo hθ hbound hsup hinf htop hneg hDcard hAcard⟩

end AbstractMain
