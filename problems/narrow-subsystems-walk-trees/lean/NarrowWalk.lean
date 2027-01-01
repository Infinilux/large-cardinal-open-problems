/-
形式化范围：原文 §3–§5（walk 长度树 stationary 障碍、Theorem 3、
Corollary 4/5），与 NarrowFan.lean 的 Theorem 1 抽象版合为整题。
指标集取 κ = λ.ord.ToType（λ 正则不可数基数），即 λ 以下序数。
C-序列只用原文实际用到的三条：C_γ ⊆ γ、C_γ 在 γ 中共尾
（后继 γ 时 C_γ={γ-1}、极限 γ 时 club 均满足）、C_γ 在 γ 以下
对上确界封闭。原文条件 (3) 写成等价的界形式：存在 b<α 界住
C_γ∩α（α 极限时与 sup(C_γ∩α)<α 等价）。
未做：§4 末注记「ot(C_γ)≤μ 的 C-序列在 ZFC 中存在」——
Corollary 4 以给定满足 ot 界的 C-序列为前提陈述。
-/
import Mathlib.Order.RelClasses
import Mathlib.SetTheory.Cardinal.Cofinality.Club
import Mathlib.SetTheory.Cardinal.Cofinality.Ordinal
import Mathlib.SetTheory.Cardinal.Pigeonhole
import Mathlib.SetTheory.Cardinal.Regular
import Mathlib.Tactic

open Cardinal Ordinal Set

namespace Nsw

universe u

variable {lam ν μ θ : Cardinal.{u}}

/-- κ = λ 以下序数构成的良序类型。 -/
abbrev Kap (lam : Cardinal.{u}) := lam.ord.ToType


/-- C-序列：每层 C_γ ⊆ γ、在 γ 中共尾、在 γ 以下对上确界封闭。 -/
structure CSeq (lam : Cardinal.{u}) where
  C : Kap lam → Set (Kap lam)
  mem_lt : ∀ γ, ∀ δ ∈ C γ, δ < γ
  cofinal : ∀ γ ξ, ξ < γ → ∃ δ ∈ C γ, ξ ≤ δ
  closed : ∀ γ, ∀ s ⊆ C γ, s.Nonempty → ∀ b, IsLUB s b → b < γ → b ∈ C γ

variable {W : CSeq lam}

/-- walk 的一步：C_γ 中 ≥ξ 的最小元（ξ<γ 时存在且 <γ、≥ξ）。 -/
noncomputable def CSeq.next (W : CSeq lam) (γ ξ : Kap lam) : Kap lam := by
  classical
  exact if h : {δ ∈ W.C γ | ξ ≤ δ}.Nonempty then
    WellFounded.min wellFounded_lt _ h else ξ

theorem CSeq.next_spec (h : ξ < γ) :
    W.next γ ξ ∈ W.C γ ∧ ξ ≤ W.next γ ξ ∧
      ∀ δ ∈ W.C γ, ξ ≤ δ → W.next γ ξ ≤ δ := by
  obtain ⟨δ, hδ, hξδ⟩ := W.cofinal γ ξ h
  have hne : {δ ∈ W.C γ | ξ ≤ δ}.Nonempty := ⟨δ, hδ, hξδ⟩
  unfold CSeq.next
  rw [dif_pos hne]
  have hmem := WellFounded.min_mem wellFounded_lt _ hne
  refine ⟨hmem.1, hmem.2, fun δ hδ hξδ => ?_⟩
  exact le_of_not_gt (fun hlt =>
    WellFounded.not_lt_min wellFounded_lt {δ ∈ W.C γ | ξ ≤ δ} ⟨hδ, hξδ⟩ hlt)

theorem CSeq.next_lt (h : ξ < γ) : W.next γ ξ < γ :=
  W.mem_lt γ _ (W.next_spec h).1

/-- walk 长度 ℓ_γ(ξ)：ξ<γ 时一步到 next 后递归，步数有限。 -/
noncomputable def CSeq.len (W : CSeq lam) (γ ξ : Kap lam) : ℕ :=
  if h : ξ < γ then W.len (W.next γ ξ) ξ + 1 else 0
termination_by γ
decreasing_by exact W.next_lt h

theorem CSeq.len_step (h : ξ < γ) : W.len γ ξ = W.len (W.next γ ξ) ξ + 1 := by
  rw [CSeq.len, dif_pos h]

theorem CSeq.len_self : W.len γ γ = 0 := by
  rw [CSeq.len, dif_neg (lt_irrefl γ)]

theorem CSeq.len_pos (h : ξ < γ) : 0 < W.len γ ξ := by
  rw [W.len_step h]; omega

/-- 原文 Lemma 2（局部加法律）：条件 (3) 的界形式下，
γ≥α 时 ℓ_γ 在 α 以下尾段等于常数 ℓ_γ(α) 加 ℓ_α。 -/
theorem CSeq.len_add {α : Kap lam} (hα : ∃ η, η < α)
    (h3 : ∀ γ, α < γ → ∃ b, b < α ∧ ∀ δ ∈ W.C γ, δ < α → δ ≤ b) :
    ∀ γ, α ≤ γ → ∃ η, η < α ∧ ∀ ξ, η < ξ → ξ < α →
      W.len γ ξ = W.len γ α + W.len α ξ := by
  intro γ
  induction γ using WellFoundedLT.induction with
  | _ γ ih =>
    intro hαγ
    rcases hαγ.eq_or_lt with rfl | hαγ
    · obtain ⟨η, hη⟩ := hα
      exact ⟨η, hη, fun ξ _ _ => by simp [W.len_self]⟩
    · -- γ>α：walk 先到 δ=next γ α，再用归纳假设
      set δ := W.next γ α with hδ
      have hδlt : δ < γ := W.next_lt hαγ
      have hαδ : α ≤ δ := (W.next_spec hαγ).2.1
      obtain ⟨η₁, hη₁, htail⟩ := ih δ hδlt hαδ
      obtain ⟨b, hb, hbound⟩ := h3 γ hαγ
      refine ⟨max η₁ b, max_lt hη₁ hb, fun ξ hξ hξα => ?_⟩
      have hξγ : ξ < γ := hξα.trans hαγ
      -- ξ 高于 b 时 next γ ξ = δ：C_γ 在 [ξ,α) 无元
      have hnext : W.next γ ξ = δ := by
        apply le_antisymm
        · exact (W.next_spec hξγ).2.2 δ (W.next_spec hαγ).1 (hξα.le.trans hαδ)
        · have hmem := (W.next_spec hξγ).1
          have hle := (W.next_spec hξγ).2.1
          by_contra hlt
          push_neg at hlt
          -- next γ ξ < δ 蕴含 next γ ξ < α（否则与 δ 最小性矛盾），
          -- 再由界 b 矛盾
          have hltα : W.next γ ξ < α := by
            by_contra hc
            push_neg at hc
            exact absurd ((W.next_spec hαγ).2.2 _ hmem hc) (not_le.mpr hlt)
          have := hbound _ hmem hltα
          have hbξ : b < ξ := (le_max_right η₁ b).trans_lt hξ
          exact (not_le.mpr hbξ) (hle.trans this)
      rw [W.len_step hξγ, hnext, W.len_step hαγ, ← hδ,
        htail ξ ((le_max_left η₁ b).trans_lt hξ) hξα]
      omega

/-- 基数小于 cf(α) 的 α 以下集合在 α 以下有界。 -/
theorem bounded_of_card_lt_cof {α : Kap lam} {s : Set (Kap lam)}
    (hs : ∀ x ∈ s, x < α) (hcard : #s < Order.cof (Iio α)) :
    ∃ b, b < α ∧ ∀ x ∈ s, x ≤ b := by
  by_contra hcon
  push_neg at hcon
  -- 否则 s 在 Iio α 中共尾，cf(α) ≤ #s，矛盾
  set t : Set (Iio α) := {x | x.1 ∈ s} with ht
  have hcof : IsCofinal t := by
    intro a
    obtain ⟨x, hxs, hax⟩ := hcon a.1 a.2
    exact ⟨⟨x, hs x hxs⟩, hxs, show a ≤ ⟨x, hs x hxs⟩ from hax.le⟩
  have hle : #t ≤ #s :=
    Cardinal.mk_le_of_injective (f := fun x : t => (⟨x.1.1, x.2⟩ : s))
      (fun x y h => Subtype.ext (Subtype.ext
        (congrArg (fun z : s => z.1) h)))
  exact absurd (Order.cof_le hcof) (not_le.mpr (hcard.trans_le' hle))

/-- cf(α) 无限时 α 是极限：ξ<α 之上 α 以下还有元。 -/
theorem exists_between_of_cof {α : Kap lam} (hcof : ℵ₀ ≤ Order.cof (Iio α))
    {ξ : Kap lam} (hξ : ξ < α) : ∃ ζ, ξ < ζ ∧ ζ < α := by
  by_contra hcon
  push_neg at hcon
  have htop : IsTop (⟨ξ, hξ⟩ : Iio α) := by
    intro x
    by_contra hlt
    push_neg at hlt
    exact absurd (hcon x.1 hlt) (not_le.mpr x.2)
  have : Order.cof (Iio α) = 1 := Order.cof_eq_one_iff.mpr ⟨_, htop⟩
  rw [this] at hcof
  exact absurd hcof (by simp)

/-- cf(α) 无限时 α 以下非空。 -/
theorem exists_lt_of_cof {α : Kap lam} (hcof : ℵ₀ ≤ Order.cof (Iio α)) :
    ∃ η, η < α := by
  have : Nonempty (Iio α) := by
    rw [← Order.cof_ne_zero_iff]
    exact ne_of_gt (lt_of_lt_of_le Cardinal.aleph0_pos hcof)
  obtain ⟨⟨η, hη⟩⟩ := this
  exact ⟨η, hη⟩

/-- walk 长度树 L(C⃗) 的节点：层 α 上的函数 ℓ_γ↾α（α≤γ），
α 以上取 0 以使节点由层与层以下值决定。 -/
def LNode (W : CSeq lam) :=
  {p : Kap lam × (Kap lam → ℕ) //
    ∃ γ, p.1 ≤ γ ∧ p.2 = fun ξ => if ξ < p.1 then W.len γ ξ else 0}

namespace LNode

variable {W : CSeq lam}

def level (p : LNode W) : Kap lam := p.1.1

def val (p : LNode W) (ξ : Kap lam) : ℕ := p.1.2 ξ

/-- 节点的代表 γ（ℓ_γ 在层以下给出节点值）。 -/
noncomputable def rep (p : LNode W) : Kap lam := Classical.choose p.2

theorem rep_spec (p : LNode W) :
    p.level ≤ p.rep ∧ p.1.2 = fun ξ => if ξ < p.level then W.len p.rep ξ else 0 :=
  Classical.choose_spec p.2

theorem val_eq_len {p : LNode W} {ξ : Kap lam} (hξ : ξ < p.level) :
    p.val ξ = W.len p.rep ξ := by
  rw [val, p.rep_spec.2]
  simp [hξ]

/-- 由 γ 在层 α 造节点 ℓ_γ↾α。 -/
noncomputable def mk (W : CSeq lam) (α γ : Kap lam) (h : α ≤ γ) : LNode W :=
  ⟨(α, fun ξ => if ξ < α then W.len γ ξ else 0), γ, h, rfl⟩

@[simp] theorem level_mk (α γ : Kap lam) (h : α ≤ γ) :
    (mk W α γ h).level = α := rfl

theorem val_mk {α γ ξ : Kap lam} (h : α ≤ γ) (hξ : ξ < α) :
    (mk W α γ h).val ξ = W.len γ ξ := by
  simp [val, mk, hξ]

instance : PartialOrder (LNode W) where
  le p q := p.level ≤ q.level ∧ ∀ ξ < p.level, p.val ξ = q.val ξ
  le_refl p := ⟨le_refl _, fun _ _ => rfl⟩
  le_trans p q r hpq hqr :=
    ⟨hpq.1.trans hqr.1, fun ξ hξ => (hpq.2 ξ hξ).trans (hqr.2 ξ (hξ.trans_le hpq.1))⟩
  le_antisymm p q hpq hqp := by
    have hlev : p.level = q.level := le_antisymm hpq.1 hqp.1
    apply Subtype.ext
    apply Prod.ext hlev
    funext ξ
    by_cases hξ : ξ < p.level
    · exact hpq.2 ξ hξ
    · have h1 : p.val ξ = 0 := by
        rw [val, p.rep_spec.2]; simp [hξ]
      have h2 : q.val ξ = 0 := by
        rw [val, q.rep_spec.2]; simp [hlev ▸ hξ]
      show p.val ξ = q.val ξ
      rw [h1, h2]

theorem le_iff {p q : LNode W} :
    p ≤ q ↔ p.level ≤ q.level ∧ ∀ ξ < p.level, p.val ξ = q.val ξ := Iff.rfl

/-- 节点限制到更低层（同一代表 γ）。 -/
noncomputable def restrict (p : LNode W) (α : Kap lam) (hα : α ≤ p.level) :
    LNode W :=
  mk W α p.rep (hα.trans p.rep_spec.1)

@[simp] theorem level_restrict (p : LNode W) (α : Kap lam) (hα : α ≤ p.level) :
    (p.restrict α hα).level = α := rfl

theorem val_restrict {p : LNode W} {α ξ : Kap lam} (hα : α ≤ p.level)
    (hξ : ξ < α) : (p.restrict α hα).val ξ = p.val ξ := by
  show (mk W α p.rep (hα.trans p.rep_spec.1)).val ξ = p.val ξ
  rw [val_mk _ hξ, p.val_eq_len (hξ.trans_le hα)]

theorem restrict_le (p : LNode W) (α : Kap lam) (hα : α ≤ p.level) :
    p.restrict α hα ≤ p :=
  ⟨hα, fun ξ hξ => val_restrict hα hξ⟩

end LNode

/-- 宽度 ≤θ 的 subsystem（通用版）：无界指标、非空层、原文 (1)。 -/
structure WSubsys (T : Type u) [PartialOrder T] (ht : T → Kap lam)
    (θ : Cardinal.{u}) where
  I : Set (Kap lam)
  S : Kap lam → Set T
  unbounded : ∀ γ, ∃ α ∈ I, γ < α
  nonempty : ∀ α ∈ I, (S α).Nonempty
  ht_eq : ∀ α ∈ I, ∀ x ∈ S α, ht x = α
  width : ∀ α ∈ I, #(S α) ≤ θ
  coh : ∀ α ∈ I, ∀ β ∈ I, α < β → ∃ x ∈ S α, ∃ y ∈ S β, x ≤ y

/-- λ 无限时 κ 无最大元。 -/
theorem noMaxOrder_kap (hlam : ℵ₀ ≤ lam) : NoMaxOrder (Kap lam) := by
  constructor
  intro γ
  have hγ : typein (α := Kap lam) (· < ·) γ < lam.ord := by
    have := typein_lt_type (α := Kap lam) (· < ·) γ
    rwa [type_toType] at this
  have hsucc : typein (α := Kap lam) (· < ·) γ + 1 < lam.ord :=
    (isSuccLimit_ord hlam).isSuccPrelimit.add_one_lt hγ
  refine ⟨enum (α := Kap lam) (· < ·) ⟨typein (α := Kap lam) (· < ·) γ + 1, by
    rw [type_toType]; exact hsucc⟩, ?_⟩
  apply (typein_lt_typein (α := Kap lam) (· < ·)).mp
  rw [typein_enum]
  exact lt_add_one _

theorem cof_kap (hlam : lam.IsRegular) : Order.cof (Kap lam) = lam := by
  rw [cof_toType, hlam.cof_ord]

/-- 基数小于 cf 的集合有界（全序版）。 -/
theorem bounded_of_card_lt_cof' {β : Type u} [LinearOrder β] [WellFoundedLT β]
    {s : Set β} (hcard : #s < Order.cof β) : ∃ b, ∀ x ∈ s, x ≤ b := by
  by_contra hcon
  push_neg at hcon
  have hcof : IsCofinal s := fun a => by
    obtain ⟨x, hxs, hax⟩ := hcon a
    exact ⟨x, hxs, hax.le⟩
  exact absurd (Order.cof_le hcof) (not_le.mpr hcard)

/-- 原文 Theorem 3：条件 (3) 下 L(C⃗) 无宽度 <ν 的 subsystem。
A ⊆ E^λ_ν stationary，(3) 为界形式。 -/
theorem no_subsys_walk (hlam : lam.IsRegular) (hlam' : ℵ₀ < lam)
    (hν' : ℵ₀ ≤ ν) (hνlam : ν < lam)
    (A : Set (Kap lam)) (hAstat : IsStationary A)
    (hAcof : ∀ α ∈ A, Order.cof (Iio α) = ν)
    (h3 : ∀ α ∈ A, ∀ γ, α < γ → ∃ b, b < α ∧ ∀ δ ∈ W.C γ, δ < α → δ ≤ b)
    (hθ : θ < ν) (U : WSubsys (LNode W) LNode.level θ) : False := by
  haveI : NoMaxOrder (Kap lam) := noMaxOrder_kap hlam'.le
  -- 投影指标 i(α)=min(I∩[α,∞))
  have hne : ∀ α : Kap lam, (U.I ∩ Ici α).Nonempty := by
    intro α
    obtain ⟨β, hβ, hαβ⟩ := U.unbounded α
    exact ⟨β, hβ, hαβ.le⟩
  set i : Kap lam → Kap lam :=
    fun α => WellFounded.min wellFounded_lt _ (hne α) with hi
  have hi_mem : ∀ α, i α ∈ U.I :=
    fun α => (WellFounded.min_mem wellFounded_lt _ (hne α)).1
  have hi_ge : ∀ α, α ≤ i α :=
    fun α => (WellFounded.min_mem wellFounded_lt _ (hne α)).2
  have hi_mono : ∀ {α β : Kap lam}, α ≤ β → i α ≤ i β := by
    intro α β hαβ
    exact le_of_not_gt (fun hlt =>
      WellFounded.not_lt_min wellFounded_lt (U.I ∩ Ici α) ⟨hi_mem β, hαβ.trans (hi_ge β)⟩ hlt)
  -- 投影层 U'_α = {g↾α : g∈S_{i(α)}}
  set U' : Kap lam → Set (LNode W) := fun α =>
    {f | ∃ g ∈ U.S (i α), ∃ h : α ≤ g.level, f = g.restrict α h} with hU'
  have hU'_level : ∀ α, ∀ f ∈ U' α, f.level = α := by
    rintro α f ⟨g, -, h, rfl⟩
    simp
  have hU'_nonempty : ∀ α, (U' α).Nonempty := by
    intro α
    obtain ⟨g, hg⟩ := U.nonempty _ (hi_mem α)
    exact ⟨g.restrict α (by rw [U.ht_eq _ (hi_mem α) g hg]; exact hi_ge α),
      g, hg, _, rfl⟩
  have hU'_width : ∀ α, #(U' α) ≤ θ := by
    intro α
    have hrange : U' α = Set.range (fun g : U.S (i α) =>
        g.1.restrict α (by rw [U.ht_eq _ (hi_mem α) g.1 g.2]; exact hi_ge α)) := by
      ext f
      constructor
      · rintro ⟨g, hg, h, rfl⟩
        exact ⟨⟨g, hg⟩, rfl⟩
      · rintro ⟨⟨g, hg⟩, rfl⟩
        exact ⟨g, hg, _, rfl⟩
    rw [hrange]
    exact mk_range_le.trans (U.width _ (hi_mem α))
  -- U' 在 A 上满足 (1)
  have hcoh : ∀ α ∈ A, ∀ β ∈ A, α < β →
      ∃ f ∈ U' α, ∃ g ∈ U' β, f ≤ g := by
    intro α _ β _ hαβ
    rcases (hi_mono hαβ.le).eq_or_lt with heq | hlt
    · obtain ⟨g, hg⟩ := U.nonempty _ (hi_mem β)
      have hlev : g.level = i β := U.ht_eq _ (hi_mem β) g hg
      refine ⟨g.restrict α (by rw [hlev]; exact (hi_ge α).trans_eq heq),
        ⟨g, by rwa [← heq] at hg, _, rfl⟩,
        g.restrict β (by rw [hlev]; exact hi_ge β), ⟨g, hg, _, rfl⟩, ?_⟩
      refine ⟨by simp [hαβ.le], fun ξ hξ => ?_⟩
      simp only [LNode.level_restrict] at hξ
      rw [LNode.val_restrict _ hξ, LNode.val_restrict _ (hξ.trans hαβ)]
    · obtain ⟨x, hx, y, hy, hxy⟩ := U.coh _ (hi_mem α) _ (hi_mem β) hlt
      have hxlev : x.level = i α := U.ht_eq _ (hi_mem α) x hx
      have hylev : y.level = i β := U.ht_eq _ (hi_mem β) y hy
      refine ⟨x.restrict α (by rw [hxlev]; exact hi_ge α), ⟨x, hx, _, rfl⟩,
        y.restrict β (by rw [hylev]; exact hi_ge β), ⟨y, hy, _, rfl⟩, ?_⟩
      refine ⟨by simp [hαβ.le], fun ξ hξ => ?_⟩
      simp only [LNode.level_restrict] at hξ
      rw [LNode.val_restrict _ hξ, LNode.val_restrict _ (hξ.trans hαβ)]
      exact hxy.2 ξ (by rw [hxlev]; exact hξ.trans_le (hi_ge α))
  -- 尾恒等式：α∈A、f∈U'_α 时 f(ξ)=k_f+ℓ_α(ξ)（ξ 高于截断 η_f）
  have htail : ∀ α ∈ A, ∀ f ∈ U' α, ∃ η k, η < α ∧
      ∀ ξ, η < ξ → ξ < α → f.val ξ = k + W.len α ξ := by
    intro α hα f hf
    have hlev : f.level = α := hU'_level α f hf
    have hcof : ℵ₀ ≤ Order.cof (Iio α) := by rw [hAcof α hα]; exact hν'
    rcases f.rep_spec.1.eq_or_lt with heq | hlt
    · obtain ⟨η, hη⟩ := exists_lt_of_cof hcof
      refine ⟨η, 0, hη, fun ξ _ hξ => ?_⟩
      rw [f.val_eq_len (by rw [hlev]; exact hξ), ← hlev, ← heq]
      omega
    · obtain ⟨η, hη, htail⟩ := W.len_add (exists_lt_of_cof hcof) (h3 α hα)
        f.rep (by rw [← hlev]; exact hlt.le)
      refine ⟨η, W.len f.rep α, hη, fun ξ hξ hξα => ?_⟩
      rw [f.val_eq_len (by rw [hlev]; exact hξα), htail ξ hξ hξα]
  choose eta k heta htail' using htail
  -- 截断上界 η_α<α（宽度 θ<ν=cf(α)）
  have hbar : ∀ α (hα : α ∈ A), ∃ b, b < α ∧ ∀ f (hf : f ∈ U' α),
      eta α hα f hf ≤ b := by
    intro α hα
    obtain ⟨b, hb, hbound⟩ := bounded_of_card_lt_cof
      (s := Set.range (fun f : U' α => eta α hα f.1 f.2)) (α := α)
      (by rintro _ ⟨f, rfl⟩; exact heta α hα f.1 f.2)
      (by rw [hAcof α hα]
          exact (mk_range_le.trans (hU'_width α)).trans_lt hθ)
    exact ⟨b, hb, fun f hf => hbound _ ⟨⟨f, hf⟩, rfl⟩⟩
  choose etaBar hetaBar_lt hetaBar_le using hbar
  -- Fodor：stationary J⊆A 上 η_α 恒定
  haveI : IsRegularCardinalOrder (Kap lam) := by
    constructor
    rw [type_toType, cof_kap hlam]
  classical
  obtain ⟨ηstar, hJstat⟩ := exists_isStationary_preimage_singleton
    (s := A) (f := fun α => if h : α ∈ A then etaBar α h else α)
    (by rw [cof_kap hlam]; exact ne_of_gt hlam') hAstat
    (fun α hα => by rw [dif_pos hα]; exact hetaBar_lt α hα)
  set J := A ∩ (fun α => if h : α ∈ A then etaBar α h else α) ⁻¹' {ηstar} with hJ
  have hJsub : ∀ α (hα : α ∈ J), etaBar α hα.1 = ηstar := by
    intro α hα
    obtain ⟨hαA, hαstar⟩ := hα
    have h : (if h : α ∈ A then etaBar α h else α) = ηstar := hαstar
    rwa [dif_pos hαA] at h
  have hJunbounded : ∀ γ : Kap lam, ∃ α ∈ J, γ < α := by
    intro γ
    obtain ⟨α, hαJ, hγα⟩ := hJstat.isCofinal (Order.succ γ)
    exact ⟨α, hαJ, (Order.lt_succ γ).trans_le hγα⟩
  -- 计数：σ=max(ω,θ⁺) 长 J 中层列，其上 β，同一 g 下无限多层
  set σ := max ℵ₀ (Order.succ θ) with hσ
  have hσlam : σ < lam :=
    max_lt hlam' ((Order.succ_le_of_lt hθ).trans_lt hνlam)
  have hθσ : θ < σ := (Order.lt_succ θ).trans_le (le_max_right _ _)
  have hιcard : #(σ.ord.ToType) = σ := mk_ord_toType σ
  haveI : Infinite σ.ord.ToType :=
    infinite_iff.mpr ((le_max_left _ _).trans_eq hιcard.symm)
  have hex : ∀ ξ : σ.ord.ToType, ∀ p : ∀ η, η < ξ → Kap lam,
      ∃ α ∈ J, ∀ η (hη : η < ξ), p η hη < α := by
    intro ξ p
    obtain ⟨b, hb⟩ := bounded_of_card_lt_cof'
      (s := Set.range (fun η : {η // η < ξ} => p η.1 η.2))
      (by rw [cof_kap hlam]
          exact (mk_range_le.trans_lt
            ((mk_Iio_lt ξ (by rw [hιcard, type_toType])).trans
              (hιcard.trans_lt hσlam))))
    obtain ⟨α, hαJ, hα⟩ := hJunbounded b
    exact ⟨α, hαJ, fun η hη => (hb _ ⟨⟨η, hη⟩, rfl⟩).trans_lt hα⟩
  let step : ∀ ξ : σ.ord.ToType, (∀ η, η < ξ → Kap lam) → Kap lam :=
    fun ξ p => Classical.choose (hex ξ p)
  have hstep : ∀ ξ p, step ξ p ∈ J ∧ ∀ η (hη : η < ξ), p η hη < step ξ p :=
    fun ξ p => Classical.choose_spec (hex ξ p)
  let a : σ.ord.ToType → Kap lam := WellFounded.fix wellFounded_lt step
  have ha : ∀ ξ, a ξ = step ξ (fun η _ => a η) :=
    fun ξ => WellFounded.fix_eq _ _ ξ
  have haJ : ∀ ξ, a ξ ∈ J := fun ξ => ha ξ ▸ (hstep ξ _).1
  have hmono : ∀ η ξ, η < ξ → a η < a ξ :=
    fun η ξ hη => ha ξ ▸ (hstep ξ _).2 η hη
  obtain ⟨b, hb⟩ := bounded_of_card_lt_cof' (s := Set.range a)
    (by rw [cof_kap hlam]; exact mk_range_le.trans_lt (hιcard.trans_lt hσlam))
  obtain ⟨β, hβJ, hβ⟩ := hJunbounded b
  have haβ : ∀ ξ, a ξ < β := fun ξ => (hb _ ⟨ξ, rfl⟩).trans_lt hβ
  have hc : ∀ ξ, ∃ f ∈ U' (a ξ), ∃ g ∈ U' β, f ≤ g :=
    fun ξ => hcoh _ (haJ ξ).1 _ hβJ.1 (haβ ξ)
  choose f hf g hg hfg using hc
  obtain ⟨g₀, hJ'⟩ := exists_infinite_fiber (fun ξ => (⟨g ξ, hg ξ⟩ : U' β))
    ((hU'_width β).trans_lt (hθσ.trans_eq hιcard.symm))
  set J' := (fun ξ => (⟨g ξ, hg ξ⟩ : U' β)) ⁻¹' {g₀} with hJ'def
  have hJ'inf : J'.Infinite := Set.infinite_coe_iff.mp hJ'
  -- (5)：ξ<η 在 J' 中时 k 严格递减
  have hkdec : ∀ ξ η : σ.ord.ToType, ξ ∈ J' → η ∈ J' → ξ < η →
      k (a η) (haJ η).1 (f η) (hf η) < k (a ξ) (haJ ξ).1 (f ξ) (hf ξ) := by
    intro ξ η hξ hη hξη
    have hξA : a ξ ∈ A := (haJ ξ).1
    have hηA : a η ∈ A := (haJ η).1
    have haξη : a ξ < a η := hmono ξ η hξη
    -- f ξ ≤ f η（同在 g₀ 之下）
    have hfle : f ξ ≤ f η := by
      refine ⟨by rw [hU'_level _ _ (hf ξ), hU'_level _ _ (hf η)]; exact haξη.le,
        fun ζ hζ => ?_⟩
      rw [hU'_level _ _ (hf ξ)] at hζ
      have hgξ : g ξ = g₀.1 := congrArg Subtype.val hξ
      have hgη : g η = g₀.1 := congrArg Subtype.val hη
      have e1 : (f ξ).val ζ = g₀.1.val ζ := hgξ ▸ (hfg ξ).2 ζ (by
        rw [hU'_level _ _ (hf ξ)]; exact hζ)
      have e2 : (f η).val ζ = g₀.1.val ζ := hgη ▸ (hfg η).2 ζ (by
        rw [hU'_level _ _ (hf η)]; exact hζ.trans haξη)
      rw [e1, e2]
    -- Lemma 2 给 ℓ_{a η} 在 a ξ 以下的尾恒等式
    obtain ⟨η₂, hη₂, htail₂⟩ := W.len_add
      (exists_lt_of_cof (by rw [hAcof _ hξA]; exact hν')) (h3 _ hξA)
      (a η) haξη.le
    have hbarξ : etaBar (a ξ) hξA = ηstar := hJsub _ (haJ ξ)
    have hbarη : etaBar (a η) hηA = ηstar := hJsub _ (haJ η)
    obtain ⟨ζ, hζ1, hζ2⟩ := exists_between_of_cof
      (α := a ξ) (by rw [hAcof _ hξA]; exact hν')
      (max_lt (hbarξ ▸ hetaBar_lt _ hξA) hη₂)
    have hζstar : ηstar < ζ := (le_max_left _ _).trans_lt hζ1
    have e1 := htail' (a ξ) hξA (f ξ) (hf ξ) ζ
      ((hetaBar_le (a ξ) hξA (f ξ) (hf ξ)).trans_lt (hbarξ.symm ▸ hζstar)) hζ2
    have e2 := htail' (a η) hηA (f η) (hf η) ζ
      ((hetaBar_le (a η) hηA (f η) (hf η)).trans_lt (hbarη.symm ▸ hζstar))
      (hζ2.trans haξη)
    have e3 := htail₂ ζ ((le_max_right _ _).trans_lt hζ1) hζ2
    have e4 : (f ξ).val ζ = (f η).val ζ :=
      hfle.2 ζ (by rw [hU'_level _ _ (hf ξ)]; exact hζ2)
    have hpos := W.len_pos haξη
    omega
  -- k 在 J' 上单射且像有界，故 J' 有限，矛盾
  obtain ⟨ξ₀, hξ₀mem, hξ₀le⟩ : ∃ ξ₀ ∈ J', ∀ ξ ∈ J', ξ₀ ≤ ξ :=
    ⟨WellFounded.min wellFounded_lt J' hJ'inf.nonempty,
      WellFounded.min_mem wellFounded_lt J' hJ'inf.nonempty,
      fun ξ hξ => le_of_not_gt (fun hlt =>
        WellFounded.not_lt_min wellFounded_lt J' hξ hlt)⟩
  have hfin : J'.Finite := by
    apply Set.Finite.of_finite_image (s := J') (f := fun ξ => k (a ξ) (haJ ξ).1 (f ξ) (hf ξ))
    · apply Set.Finite.subset (Set.finite_Iic (k (a ξ₀) (haJ ξ₀).1 (f ξ₀) (hf ξ₀)))
      rintro n ⟨ξ, hξ, rfl⟩
      simp only [Set.mem_Iic]
      rcases (hξ₀le ξ hξ).eq_or_lt with heq | hlt
      · rw [← heq]
      · exact (hkdec ξ₀ ξ hξ₀mem hξ hlt).le
    · intro ξ hξ η hη h
      simp only at h
      by_contra hne
      rcases lt_trichotomy ξ η with hlt | heq | hgt
      · exact absurd h (ne_of_gt (hkdec ξ η hξ hη hlt))
      · exact hne heq
      · exact absurd h.symm (ne_of_gt (hkdec η ξ hη hξ hgt))
  exact hJ'inf hfin

/-- 原文 Theorem 3 后半：保层保序映射进 L(C⃗) 的树同样无宽度 <ν 的
subsystem。 -/
theorem no_subsys_of_map {T : Type u} [PartialOrder T] {ht : T → Kap lam}
    (φ : T → LNode W) (hlev : ∀ t, (φ t).level = ht t)
    (hmono : ∀ s t, s ≤ t → φ s ≤ φ t)
    (hlam : lam.IsRegular) (hlam' : ℵ₀ < lam) (hν' : ℵ₀ ≤ ν) (hνlam : ν < lam)
    (A : Set (Kap lam)) (hAstat : IsStationary A)
    (hAcof : ∀ α ∈ A, Order.cof (Iio α) = ν)
    (h3 : ∀ α ∈ A, ∀ γ, α < γ → ∃ b, b < α ∧ ∀ δ ∈ W.C γ, δ < α → δ ≤ b)
    (hθ : θ < ν) (U : WSubsys T ht θ) : False := by
  refine no_subsys_walk hlam hlam' hν' hνlam A hAstat hAcof h3 hθ
    { I := U.I
      S := fun α => φ '' U.S α
      unbounded := U.unbounded
      nonempty := fun α hα => (U.nonempty α hα).image φ
      ht_eq := by
        rintro α hα _ ⟨x, hx, rfl⟩
        rw [hlev, U.ht_eq α hα x hx]
      width := fun α hα => mk_image_le.trans (U.width α hα)
      coh := by
        intro α hα β hβ hαβ
        obtain ⟨x, hx, y, hy, hxy⟩ := U.coh α hα β hβ hαβ
        exact ⟨φ x, ⟨x, hx, rfl⟩, φ y, ⟨y, hy, rfl⟩, hmono x y hxy⟩ }

/-- Corollary 5 每层选集：极限层取与 A 不交的 club 的像，
后继层取单点，最小层取空集；四条性质供组装 C-序列与条件 (3)。 -/
lemma cseq_choice (hlam' : ℵ₀ < lam) (hν' : ℵ₀ ≤ ν)
    (A : Set (Kap lam))
    (hAcof : ∀ α ∈ A, Order.cof (Iio α) = ν)
    (hnonrefl : ∀ γ : Kap lam, (∀ ξ < γ, ∃ ζ, ξ < ζ ∧ ζ < γ) →
      ∃ s : Set (Iio γ), IsClub s ∧ Disjoint ((↑) ⁻¹' A) s)
    (γ : Kap lam) : ∃ s : Set (Kap lam),
      (∀ δ ∈ s, δ < γ) ∧ (∀ ξ < γ, ∃ δ ∈ s, ξ ≤ δ) ∧
      (∀ t ⊆ s, t.Nonempty → ∀ b, IsLUB t b → b < γ → b ∈ s) ∧
      (∀ α ∈ A, α < γ → ∃ b, b < α ∧ ∀ δ ∈ s, δ < α → δ ≤ b) := by
  haveI : NoMaxOrder (Kap lam) := noMaxOrder_kap hlam'.le
  have hclass : (∀ ξ < γ, ∃ ζ, ξ < ζ ∧ ζ < γ) ∨
      (∃ δ, γ = Order.succ δ) ∨ (∀ ξ, ¬ ξ < γ) := by
    by_cases hlim : ∀ ξ < γ, ∃ ζ, ξ < ζ ∧ ζ < γ
    · exact Or.inl hlim
    · push_neg at hlim
      obtain ⟨ξ, hξγ, hξ⟩ := hlim
      refine Or.inr (Or.inl ⟨ξ, ?_⟩)
      apply le_antisymm
      · by_contra hlt
        push_neg at hlt
        exact absurd hlt (not_lt.mpr (hξ (Order.succ ξ) (Order.lt_succ ξ)))
      · exact Order.succ_le_of_lt hξγ
  rcases hclass with hlim | ⟨δ, rfl⟩ | hmin
  · obtain ⟨s, hsclub, hsdisj⟩ := hnonrefl γ hlim
    refine ⟨(↑) '' s, ?_, ?_, ?_, ?_⟩
    · rintro _ ⟨x, -, rfl⟩; exact x.2
    · intro ξ hξ
      obtain ⟨b, hb, hξb⟩ := hsclub.isCofinal ⟨ξ, hξ⟩
      exact ⟨b.1, ⟨b, hb, rfl⟩, hξb⟩
    · intro t ht htne b hb hbγ
      -- 限制到 Iio γ 用 club 封闭性
      set t' : Set (Iio γ) := {x | x.1 ∈ t} with ht'
      have ht's : t' ⊆ s := by
        intro x hx
        obtain ⟨y, hy, hyx⟩ := ht hx
        have : y = x := Subtype.ext hyx
        rwa [this] at hy
      have ht'ne : t'.Nonempty := by
        obtain ⟨x, hx⟩ := htne
        exact ⟨⟨x, by obtain ⟨y, -, hyx⟩ := ht hx; rw [← hyx]; exact y.2⟩, hx⟩
      have hLUB : IsLUB t' ⟨b, hbγ⟩ := by
        constructor
        · intro x hx
          exact hb.1 hx
        · intro u hu
          apply hb.2
          intro x hx
          have hxγ : x < γ := by
            obtain ⟨y, -, hyx⟩ := ht hx; rw [← hyx]; exact y.2
          exact hu (show (⟨x, hxγ⟩ : Iio γ) ∈ t' from hx)
      have hbmem := hsclub.isLUB_mem ht's ht'ne hLUB
      exact ⟨⟨b, hbγ⟩, hbmem, rfl⟩
    · intro α hαA hαγ
      -- α∉C_γ（club 与 A 不交），封闭性给 (3) 的界
      have hαnot : α ∉ (↑) '' s := by
        rintro ⟨x, hx, hxa⟩
        exact Set.disjoint_left.mp hsdisj (show (⟨α, hαγ⟩ : Iio γ) ∈ (↑) ⁻¹' A from hαA)
          (by have : x = ⟨α, hαγ⟩ := Subtype.ext hxa; rwa [this] at hx)
      by_contra hcon
      push_neg at hcon
      -- 否则 C_γ∩α 在 α 中共尾，上确界 α∈C_γ，矛盾
      have hcofα : ℵ₀ ≤ Order.cof (Iio α) := by rw [hAcof α hαA]; exact hν'
      obtain ⟨η, hη⟩ := exists_lt_of_cof hcofα
      obtain ⟨δ₀, hδ₀, hδ₀α, -⟩ := hcon η hη
      have hLUB : IsLUB ((↑) '' s ∩ Iio α) α := by
        constructor
        · rintro x ⟨-, hxα⟩; exact hxα.le
        · intro u hu
          by_contra hlt
          push_neg at hlt
          obtain ⟨δ, hδ, hδα, huδ⟩ := hcon u hlt
          exact absurd (hu ⟨hδ, hδα⟩) (not_le.mpr huδ)
      have hαmem : α ∈ (↑) '' s := by
        -- 用上面已证的封闭性（内联重证：t=C_γ∩α）
        set t' : Set (Iio γ) := {x | x.1 ∈ (↑) '' s ∩ Iio α} with ht'
        have ht's : t' ⊆ s := by
          intro x hx
          obtain ⟨y, hy, hyx⟩ := hx.1
          have : y = x := Subtype.ext hyx
          rwa [this] at hy
        have ht'ne : t'.Nonempty :=
          ⟨⟨δ₀, (by obtain ⟨y, -, hyx⟩ := hδ₀; rw [← hyx]; exact y.2)⟩,
            hδ₀, hδ₀α⟩
        have hLUB' : IsLUB t' ⟨α, hαγ⟩ := by
          constructor
          · intro x hx; exact hx.2.le
          · intro u hu
            apply hLUB.2
            intro x hx
            have hxγ : x < γ := by
              obtain ⟨y, -, hyx⟩ := hx.1; rw [← hyx]; exact y.2
            exact hu (show (⟨x, hxγ⟩ : Iio γ) ∈ t' from hx)
        have hbmem := hsclub.isLUB_mem ht's ht'ne hLUB'
        exact ⟨⟨α, hαγ⟩, hbmem, rfl⟩
      exact hαnot hαmem
  · refine ⟨{δ}, ?_, ?_, ?_, ?_⟩
    · intro x hx
      rw [Set.mem_singleton_iff] at hx; rw [hx]
      exact Order.lt_succ δ
    · intro ξ hξ
      exact ⟨δ, rfl, Order.lt_succ_iff.mp hξ⟩
    · intro t ht htne b hb _hbγ
      obtain ⟨x, hx⟩ := htne
      have hxδ : x = δ := ht hx
      have hbδ : b = δ := by
        apply le_antisymm
        · apply hb.2
          intro y hy
          have : y = δ := ht hy
          rw [this]
        · have := hb.1 hx
          rwa [hxδ] at this
      rw [hbδ]; exact Set.mem_singleton δ
    · intro α hαA hαγ
      by_cases hδα : δ < α
      · exact ⟨δ, hδα, fun x hx _ => by rw [Set.mem_singleton_iff] at hx; rw [hx]⟩
      · obtain ⟨η, hη⟩ := exists_lt_of_cof
          (α := α) (by rw [hAcof α hαA]; exact hν')
        exact ⟨η, hη, fun x hx hxα => by
          rw [Set.mem_singleton_iff] at hx; rw [hx] at hxα
          exact absurd hxα hδα⟩
  · refine ⟨∅, ?_, ?_, ?_, ?_⟩
    · intro x hx; exact absurd hx (by simp)
    · intro ξ hξ; exact absurd hξ (hmin ξ)
    · intro t ht htne
      obtain ⟨x, hx⟩ := htne
      exact absurd (ht hx) (by simp)
    · intro α _ hαγ; exact absurd hαγ (hmin α)

/-- 原文 Corollary 5：非反射 stationary 集 A⊆E^λ_ν 有相伴 C-序列，
其 walk 长度树无宽度 <ν 的 subsystem。非反射指每个极限 γ<λ 处
A∩γ 在 γ 中非 stationary（有与 A 不交的 club）。 -/
theorem exists_cseq_of_nonreflecting (hlam : lam.IsRegular) (hlam' : ℵ₀ < lam)
    (hν' : ℵ₀ ≤ ν) (hνlam : ν < lam)
    (A : Set (Kap lam)) (hAstat : IsStationary A)
    (hAcof : ∀ α ∈ A, Order.cof (Iio α) = ν)
    (hnonrefl : ∀ γ : Kap lam, (∀ ξ < γ, ∃ ζ, ξ < ζ ∧ ζ < γ) →
      ∃ s : Set (Iio γ), IsClub s ∧ Disjoint ((↑) ⁻¹' A) s) :
    ∃ W : CSeq lam, ∀ θ' : Cardinal.{u}, θ' < ν →
      ∀ U : WSubsys (LNode W) LNode.level θ', False := by
  have hchoice := fun γ => cseq_choice hlam' hν' A hAcof hnonrefl γ
  choose C hC1 hC2 hC3 hC4 using hchoice
  exact ⟨⟨C, hC1, hC2, hC3⟩, fun θ hθ U =>
    no_subsys_walk hlam hlam' hν' hνlam A hAstat hAcof
      (fun α hα γ hαγ => hC4 γ α hα hαγ) hθ U⟩

/-- E^{μ⁺}_μ stationary（μ 正则无限）。 -/
theorem stationary_cof_eq (hμ : μ.IsRegular) (hμ' : ℵ₀ ≤ μ) :
    IsStationary {α : Kap (Order.succ μ) | Order.cof (Iio α) = μ} := by
  have hreg : (Order.succ μ).IsRegular := isRegular_succ hμ'
  haveI : NoMaxOrder (Kap (Order.succ μ)) :=
    noMaxOrder_kap (hμ'.trans (Order.le_succ μ))
  haveI : IsRegularCardinalOrder (Kap (Order.succ μ)) := by
    constructor
    rw [type_toType, cof_kap hreg]
  intro D hD
  -- club D 的 normal 枚举 f，取 α=f(β)，typein β=μ.ord
  set f := Subtype.val ∘ Order.enum D hD.isCofinal with hf
  have hfnorm : Order.IsNormal f := hD.isNormal_enum
  have hfmono : StrictMono f := hfnorm.strictMono
  have hfrange : Set.range f = D := by
    rw [hf, Set.range_comp]
    simp [Set.range_eq_univ.mpr (Order.enum D hD.isCofinal).surjective]
  have hβlt : μ.ord < typeLT (Kap (Order.succ μ)) := by
    rw [type_toType]
    exact ord_lt_ord.mpr (Order.lt_succ μ)
  set β : Kap (Order.succ μ) := enum (α := Kap (Order.succ μ)) (· < ·) ⟨μ.ord, hβlt⟩ with hβ
  have htypeinβ : typein (α := Kap (Order.succ μ)) (· < ·) β = μ.ord := typein_enum ..
  have hβlim : Order.IsSuccLimit β := by
    constructor
    · intro hmin
      have h0 : (0 : Ordinal) < μ.ord := by
        rw [pos_iff_ne_zero]
        intro h
        have hcard := congrArg Ordinal.card h
        rw [card_ord] at hcard
        simp at hcard
        rw [hcard] at hμ'
        exact absurd hμ' (by simp)
      set ξ : Kap (Order.succ μ) := enum (α := Kap (Order.succ μ)) (· < ·) ⟨0, h0.trans hβlt⟩ with hξ
      have hξβ : ξ < β := by
        apply (typein_lt_typein (α := Kap (Order.succ μ)) (· < ·)).mp
        rw [typein_enum, htypeinβ]
        exact h0
      exact absurd (hmin hξβ.le) (not_le.mpr hξβ)
    · intro ξ hcov
      -- succ ξ<β：typein ξ+1<μ.ord 给出 ξ<ζ<β，再 succ ξ≤ζ
      have hξβ : ξ < β := hcov.lt
      have h1 : typein (α := Kap (Order.succ μ)) (· < ·) ξ < μ.ord := by
        rw [← htypeinβ]
        exact (typein_lt_typein (α := Kap (Order.succ μ)) (· < ·)).mpr hξβ
      have h2 : typein (α := Kap (Order.succ μ)) (· < ·) ξ + 1 < μ.ord :=
        (isSuccLimit_ord hμ').isSuccPrelimit.add_one_lt h1
      set ζ : Kap (Order.succ μ) :=
        enum (α := Kap (Order.succ μ)) (· < ·) ⟨typein (α := Kap (Order.succ μ)) (· < ·) ξ + 1, h2.trans hβlt⟩ with hζ
      have hξζ : ξ < ζ := by
        apply (typein_lt_typein (α := Kap (Order.succ μ)) (· < ·)).mp
        rw [typein_enum]
        exact lt_add_one _
      have hζβ : ζ < β := by
        apply (typein_lt_typein (α := Kap (Order.succ μ)) (· < ·)).mp
        rw [typein_enum, htypeinβ]
        exact h2
      exact hcov.2 (Order.lt_succ ξ) ((Order.succ_le_of_lt hξζ).trans_lt hζβ)
  refine ⟨f β, ?_, ?_⟩
  · show Order.cof (Iio (f β)) = μ
    apply le_antisymm
    · -- f''Iio β 在 Iio (f β) 中共尾，基数 ≤μ
      set t : Set (Iio (f β)) := {x | ∃ ξ < β, x.1 = f ξ} with ht
      have htcof : IsCofinal t := by
        intro a
        obtain ⟨ξ, hξβ, haξ⟩ := (hfnorm.lt_iff_exists_lt hβlim).mp a.2
        exact ⟨⟨f ξ, hfmono hξβ⟩, ⟨ξ, hξβ, rfl⟩, haξ.le⟩
      refine (Order.cof_le htcof).trans ?_
      have hle : #t ≤ #(Iio β) :=
        Cardinal.mk_le_of_injective (f := fun x : t =>
          (⟨Classical.choose x.2, (Classical.choose_spec x.2).1⟩ : Iio β))
          (by
            intro x y h
            apply Subtype.ext
            have hx := (Classical.choose_spec x.2).2
            have hy := (Classical.choose_spec y.2).2
            have hchoose : Classical.choose x.2 = Classical.choose y.2 :=
              Subtype.ext_iff.mp h
            have hxy : x.1.1 = y.1.1 := by rw [hx, hy, hchoose]
            exact Subtype.ext hxy)
      refine hle.trans_eq ?_
      have hcardβ : #(Iio β) = (typein (α := Kap (Order.succ μ)) (· < ·) β).card :=
        Eq.symm (card_typein β)
      rw [hcardβ, htypeinβ, card_ord]
    · -- 共尾集基数 ≥μ：否则被 f b（b<β）界住
      rw [Order.le_cof_iff]
      intro s hs
      by_contra hlt
      push_neg at hlt
      have hex : ∀ x : s, ∃ ξ < β, x.1.1 < f ξ := by
        intro x
        exact (hfnorm.lt_iff_exists_lt hβlim).mp x.1.2
      choose ξof hξof hltf using hex
      obtain ⟨b, hbβ, hb⟩ := bounded_of_card_lt_cof
        (s := Set.range ξof) (α := β)
        (by rintro _ ⟨x, rfl⟩; exact hξof x)
        (by
          have hcofβ : Order.cof (Iio β) = μ := by
            rw [Order.cof_Iio, htypeinβ, hμ.cof_ord]
          rw [hcofβ]
          exact mk_range_le.trans_lt hlt)
      obtain ⟨y, hys, hy⟩ := hs ⟨f b, hfmono hbβ⟩
      have hybound : y.1 < f b :=
        (hltf ⟨y, hys⟩).trans_le (hfmono.monotone (hb _ ⟨⟨y, hys⟩, rfl⟩))
      exact absurd hy (not_le.mpr hybound)
  · have : f β ∈ Set.range f := ⟨β, rfl⟩
    rwa [hfrange] at this

/-- 原文 §4：ot(C_γ)≤μ 蕴含条件 (3)（α 的 cf 为 μ 时）。 -/
theorem bound_of_ot_le {W : CSeq (Order.succ μ)}
    (hot : ∀ γ, typeLT (W.C γ) ≤ μ.ord)
    {α γ : Kap (Order.succ μ)} (hαcof : Order.cof (Iio α) = μ) (hαγ : α < γ) :
    ∃ b, b < α ∧ ∀ δ ∈ W.C γ, δ < α → δ ≤ b := by
  -- #(C_γ∩α)<μ：它是 C_γ 的真初始段（next γ α 之下）
  have hcard : #((W.C γ ∩ Iio α : Set (Kap (Order.succ μ)))) < μ := by
    set δ₀ := W.next γ α with hδ₀
    have hδ₀mem : δ₀ ∈ W.C γ := (W.next_spec hαγ).1
    have hαδ₀ : α ≤ δ₀ := (W.next_spec hαγ).2.1
    have hle : #((W.C γ ∩ Iio α : Set (Kap (Order.succ μ)))) ≤ #(Iio (⟨δ₀, hδ₀mem⟩ : W.C γ)) :=
      Cardinal.mk_le_of_injective
        (f := fun x : (W.C γ ∩ Iio α : Set (Kap (Order.succ μ))) =>
          (⟨⟨x.1, x.2.1⟩, by
            show (⟨x.1, x.2.1⟩ : W.C γ) < ⟨δ₀, hδ₀mem⟩
            rw [Subtype.mk_lt_mk]
            by_contra hlt
            push_neg at hlt
            exact absurd x.2.2 (not_lt.mpr (hαδ₀.trans hlt))⟩ :
            Iio (⟨δ₀, hδ₀mem⟩ : W.C γ)))
        (fun x y h => Subtype.ext (congrArg (fun z : W.C γ => z.1)
          (Subtype.ext_iff.mp h)))
    refine hle.trans_lt ?_
    have hcard' : #(Iio (⟨δ₀, hδ₀mem⟩ : W.C γ)) =
        (typein (α := W.C γ) (· < ·) (⟨δ₀, hδ₀mem⟩ : W.C γ)).card :=
        Eq.symm (card_typein _)
    rw [hcard']
    have hlt : typein (α := W.C γ) (· < ·) (⟨δ₀, hδ₀mem⟩ : W.C γ) < μ.ord :=
      (typein_lt_type (α := W.C γ) (· < ·) _).trans_le (hot γ)
    exact Cardinal.lt_ord.mp hlt
  obtain ⟨b, hb, hbound⟩ := bounded_of_card_lt_cof
    (s := W.C γ ∩ Iio α) (α := α)
    (fun x hx => hx.2) (by rw [hαcof]; exact hcard)
  exact ⟨b, hb, fun δ hδ hδα => hbound δ ⟨hδ, hδα⟩⟩

/-- walk 的全代码表：[γ₀,…,γ_{m-1}]，长度即 ℓ_γ(ξ)。 -/
noncomputable def CSeq.walkList (W : CSeq lam) (γ ξ : Kap lam) : List (Kap lam) :=
  if h : ξ < γ then γ :: W.walkList (W.next γ ξ) ξ else []
termination_by γ
decreasing_by exact W.next_lt h

theorem CSeq.walkList_length (W : CSeq lam) :
    ∀ γ ξ, (W.walkList γ ξ).length = W.len γ ξ := by
  intro γ
  induction γ using WellFoundedLT.induction with
  | _ γ ih =>
    intro ξ
    by_cases h : ξ < γ
    · rw [CSeq.walkList, dif_pos h, List.length_cons, ih _ (W.next_lt h) ξ,
        W.len_step h]
    · rw [CSeq.walkList, dif_neg h, CSeq.len, dif_neg h]
      rfl

/-- 全 Specker–Todorčević walk 树节点：ρ_γ↾α，
ρ_γ(ξ)=⟨C_{γ_i}∩ξ : i<m⟩。 -/
def RNode (W : CSeq lam) :=
  {p : Kap lam × (Kap lam → List (Set (Kap lam))) //
    ∃ γ, p.1 ≤ γ ∧ p.2 = fun ξ => if ξ < p.1 then
      (W.walkList γ ξ).map (fun δ => W.C δ ∩ Iio ξ) else []}

namespace RNode

variable {W : CSeq lam}

def level (p : RNode W) : Kap lam := p.1.1

def val (p : RNode W) (ξ : Kap lam) : List (Set (Kap lam)) := p.1.2 ξ

noncomputable def rep (p : RNode W) : Kap lam := Classical.choose p.2

theorem rep_spec (p : RNode W) :
    p.level ≤ p.rep ∧ p.1.2 = fun ξ => if ξ < p.level then
      (W.walkList p.rep ξ).map (fun δ => W.C δ ∩ Iio ξ) else [] :=
  Classical.choose_spec p.2

instance : PartialOrder (RNode W) where
  le p q := p.level ≤ q.level ∧ ∀ ξ < p.level, p.val ξ = q.val ξ
  le_refl p := ⟨le_refl _, fun _ _ => rfl⟩
  le_trans p q r hpq hqr :=
    ⟨hpq.1.trans hqr.1, fun ξ hξ => (hpq.2 ξ hξ).trans (hqr.2 ξ (hξ.trans_le hpq.1))⟩
  le_antisymm p q hpq hqp := by
    have hlev : p.level = q.level := le_antisymm hpq.1 hqp.1
    apply Subtype.ext
    apply Prod.ext hlev
    funext ξ
    by_cases hξ : ξ < p.level
    · exact hpq.2 ξ hξ
    · have h1 : p.val ξ = [] := by
        rw [val, p.rep_spec.2]; simp [hξ]
      have h2 : q.val ξ = [] := by
        rw [val, q.rep_spec.2]; simp [hlev ▸ hξ]
      show p.val ξ = q.val ξ
      rw [h1, h2]

/-- 逐坐标取长度：全 walk 树到 walk 长度树的保层保序映射。 -/
noncomputable def toLNode (p : RNode W) : LNode W :=
  ⟨(p.level, fun ξ => (p.val ξ).length), p.rep, p.rep_spec.1, by
    funext ξ
    by_cases hξ : ξ < p.level
    · simp only [hξ, if_true]
      rw [val, p.rep_spec.2]
      simp [hξ, W.walkList_length]
    · simp only [hξ, if_false]
      rw [val, p.rep_spec.2]
      simp [hξ]⟩

theorem level_toLNode (p : RNode W) : p.toLNode.level = p.level := rfl

theorem toLNode_mono {p q : RNode W} (h : p ≤ q) : p.toLNode ≤ q.toLNode :=
  ⟨h.1, fun ξ hξ => by
    show (p.val ξ).length = (q.val ξ).length
    rw [h.2 ξ hξ]⟩

end RNode

/-- 原文 Corollary 4：μ 正则无限、ot(C_γ)≤μ 时，全 walk 树与
walk 长度树均无 narrow subsystem（宽度 θ 满足 θ⁺<μ⁺）。 -/
theorem no_narrow_walk (hμ : μ.IsRegular) (hμ' : ℵ₀ ≤ μ)
    {W : CSeq (Order.succ μ)} (hot : ∀ γ, typeLT (W.C γ) ≤ μ.ord)
    (hnarrow : Order.succ θ < Order.succ μ) :
    (∀ U : WSubsys (LNode W) LNode.level θ, False) ∧
    (∀ U : WSubsys (RNode W) RNode.level θ, False) := by
  have hθ : θ < μ := by
    by_contra hcon
    push_neg at hcon
    exact absurd hnarrow (not_lt.mpr (Order.succ_le_succ hcon))
  have h3 : ∀ α ∈ {α : Kap (Order.succ μ) | Order.cof (Iio α) = μ},
      ∀ γ, α < γ → ∃ b, b < α ∧ ∀ δ ∈ W.C γ, δ < α → δ ≤ b :=
    fun α hα γ hαγ => bound_of_ot_le hot hα hαγ
  constructor
  · intro U
    exact no_subsys_walk (isRegular_succ hμ')
      (hμ'.trans_lt (Order.lt_succ μ)) hμ' (Order.lt_succ μ)
      _ (stationary_cof_eq hμ hμ') (fun α hα => hα) h3 hθ U
  · intro U
    exact no_subsys_of_map RNode.toLNode RNode.level_toLNode
      (fun _ _ h => RNode.toLNode_mono h)
      (isRegular_succ hμ') (hμ'.trans_lt (Order.lt_succ μ)) hμ'
      (Order.lt_succ μ) _ (stationary_cof_eq hμ hμ') (fun α hα => hα) h3 hθ U

end Nsw
