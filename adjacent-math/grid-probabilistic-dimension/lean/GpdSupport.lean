/-
  网格概率度量维数 Proof II 后半：按行/列支撑压缩为二进制矩阵，
  再按支撑大小分组计数。

  跨越计数 spanCnt（GpdDefs）即原文 S_a(r)，r<2 时为 0。
-/
import GpdDefs

open Finset Polynomial

namespace Gpd

/- 第一坐标支撑。 -/
def suppX {a b : ℕ} (S : Finset (Vtx a b)) : Finset (Fin a) := S.image Prod.fst

/- 第二坐标支撑。 -/
def suppY {a b : ℕ} (S : Finset (Vtx a b)) : Finset (Fin b) := S.image Prod.snd

/- 支撑跨越两端。 -/
def spanSupp {a : ℕ} (Rx : Finset (Fin a)) : Prop :=
  (∃ x ∈ Rx, x.val = 0) ∧ ∃ x ∈ Rx, x.val = a - 1

lemma spansX_iff {a b : ℕ} (S : Finset (Vtx a b)) :
    spansX S ↔ spanSupp (suppX S) := by
  constructor
  · rintro ⟨⟨w, hw, h0⟩, ⟨v, hv, h1⟩⟩
    exact ⟨⟨w.1, mem_image_of_mem _ hw, h0⟩, ⟨v.1, mem_image_of_mem _ hv, h1⟩⟩
  · rintro ⟨⟨x, hx, h0⟩, ⟨y, hy, h1⟩⟩
    obtain ⟨w, hw, rfl⟩ := mem_image.mp hx
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hy
    exact ⟨⟨w, hw, h0⟩, ⟨v, hv, h1⟩⟩

lemma spansY_iff {a b : ℕ} (S : Finset (Vtx a b)) :
    spansY S ↔ spanSupp (suppY S) := by
  constructor
  · rintro ⟨⟨w, hw, h0⟩, ⟨v, hv, h1⟩⟩
    exact ⟨⟨w.2, mem_image_of_mem _ hw, h0⟩, ⟨v.2, mem_image_of_mem _ hv, h1⟩⟩
  · rintro ⟨⟨x, hx, h0⟩, ⟨y, hy, h1⟩⟩
    obtain ⟨w, hw, rfl⟩ := mem_image.mp hx
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hy
    exact ⟨⟨w, hw, h0⟩, ⟨v, hv, h1⟩⟩

/- 支撑元在保序枚举中的名次（支撑外取 0，仅作占位值）。 -/
noncomputable def rankOf {a : ℕ} (Rx : Finset (Fin a)) (hr : 0 < Rx.card)
    (x : Fin a) : Fin Rx.card :=
  if h : x ∈ Rx then (Rx.orderIsoOfFin rfl).symm ⟨x, h⟩ else ⟨0, hr⟩

lemma emb_rankOf {a : ℕ} {Rx : Finset (Fin a)} (hr : 0 < Rx.card)
    {x : Fin a} (hx : x ∈ Rx) :
    Rx.orderEmbOfFin rfl (rankOf Rx hr x) = x := by
  unfold rankOf
  rw [dif_pos hx]
  exact congrArg Subtype.val ((Rx.orderIsoOfFin rfl).apply_symm_apply ⟨x, hx⟩)

lemma rankOf_emb {a : ℕ} {Rx : Finset (Fin a)} (hr : 0 < Rx.card)
    (i : Fin Rx.card) :
    rankOf Rx hr (Rx.orderEmbOfFin rfl i) = i := by
  unfold rankOf
  rw [dif_pos (orderEmbOfFin_mem Rx rfl i), OrderIso.symm_apply_eq]
  ext
  simp

lemma rankOf_val_eq {a : ℕ} {Rx : Finset (Fin a)} (hr : 0 < Rx.card)
    {x : Fin a} (hx : x ∈ Rx) :
    (rankOf Rx hr x).val = (Rx.filter (· < x)).card := by
  set i := rankOf Rx hr x with hi
  have hxi : Rx.orderEmbOfFin rfl i = x := emb_rankOf hr hx
  have hset : Rx.filter (· < x) = (univ.filter (· < i)).image (Rx.orderEmbOfFin rfl) := by
    ext y
    simp only [mem_filter, mem_univ, true_and, mem_image]
    constructor
    · rintro ⟨hy, hlt⟩
      have : y ∈ Set.range (Rx.orderEmbOfFin rfl) := by
        rw [range_orderEmbOfFin]; exact hy
      obtain ⟨j, rfl⟩ := this
      exact ⟨j, by
        have h := (Rx.orderEmbOfFin rfl).lt_iff_lt (a := j) (b := i)
        rw [← hxi] at hlt; exact h.mp hlt, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      refine ⟨orderEmbOfFin_mem Rx rfl j, ?_⟩
      rw [← hxi]
      exact (Rx.orderEmbOfFin rfl).lt_iff_lt.mpr hj
  rw [hset, card_image_of_injective _ (Rx.orderEmbOfFin rfl).injective]
  have : (univ.filter (· < i)).card = i.val := by
    have himg : (univ.filter (· < i)).image Fin.val = range i.val := by
      ext n
      simp only [mem_image, mem_filter, mem_univ, true_and, mem_range]
      constructor
      · rintro ⟨j, hj, rfl⟩; exact hj
      · intro hn
        exact ⟨⟨n, hn.trans i.2⟩, hn, rfl⟩
    rw [← card_image_of_injective _ Fin.val_injective, himg, card_range]
  rw [this]

/- 名次小于切口计数 ⟺ 坐标不超过切口。 -/
lemma rankOf_lt_card_filter_le {a : ℕ} {Rx : Finset (Fin a)} (hr : 0 < Rx.card)
    {x : Fin a} (hx : x ∈ Rx) (c : ℕ) :
    (rankOf Rx hr x).val < (Rx.filter (fun y => y.val ≤ c)).card ↔ x.val ≤ c := by
  rw [rankOf_val_eq hr hx]
  constructor
  · intro hlt
    by_contra hcon
    push_neg at hcon
    have hsub : Rx.filter (fun y => y.val ≤ c) ⊆ Rx.filter (· < x) := by
      intro y hy
      simp only [mem_filter] at hy ⊢
      exact ⟨hy.1, by
        show y.val < x.val
        omega⟩
    exact absurd (card_le_card hsub) (not_le.mpr hlt)
  · intro hle
    have hsub : Rx.filter (· < x) ⊆ Rx.filter (fun y => y.val ≤ c) := by
      intro y hy
      simp only [mem_filter] at hy ⊢
      exact ⟨hy.1, by have := hy.2; omega⟩
    have hxmem : x ∈ Rx.filter (fun y => y.val ≤ c) := mem_filter.mpr ⟨hx, hle⟩
    have hxnot : x ∉ Rx.filter (· < x) := by simp
    exact card_lt_card ⟨hsub, fun h => hxnot (h hxmem)⟩

lemma card_filter_le_le_rankOf {a : ℕ} {Rx : Finset (Fin a)} (hr : 0 < Rx.card)
    {x : Fin a} (hx : x ∈ Rx) (c : ℕ) (hc : c < x.val) :
    (Rx.filter (fun y => y.val ≤ c)).card ≤ (rankOf Rx hr x).val := by
  rw [rankOf_val_eq hr hx]
  apply card_le_card
  intro y hy
  simp only [mem_filter] at hy ⊢
  exact ⟨hy.1, by show y.val < x.val; omega⟩

/- 压缩：S 映为支撑名次矩阵。 -/
noncomputable def toMat {a b : ℕ} (Rx : Finset (Fin a)) (Ry : Finset (Fin b))
    (hr : 0 < Rx.card) (hs : 0 < Ry.card) (S : Finset (Vtx a b)) :
    Finset (Fin Rx.card × Fin Ry.card) :=
  S.image fun w => (rankOf Rx hr w.1, rankOf Ry hs w.2)

/- 解压：矩阵映回支撑上的点集。 -/
def ofMat {a b : ℕ} (Rx : Finset (Fin a)) (Ry : Finset (Fin b))
    (M : Finset (Fin Rx.card × Fin Ry.card)) : Finset (Vtx a b) :=
  M.image fun p => (Rx.orderEmbOfFin rfl p.1, Ry.orderEmbOfFin rfl p.2)

lemma ofMat_card {a b : ℕ} {Rx : Finset (Fin a)} {Ry : Finset (Fin b)}
    (M : Finset (Fin Rx.card × Fin Ry.card)) :
    (ofMat Rx Ry M).card = M.card := by
  apply card_image_of_injective
  intro p q h
  simp only [Prod.mk.injEq] at h
  exact Prod.ext ((Rx.orderEmbOfFin rfl).injective h.1)
    ((Ry.orderEmbOfFin rfl).injective h.2)

lemma toMat_card {a b : ℕ} {Rx : Finset (Fin a)} {Ry : Finset (Fin b)}
    (hr : 0 < Rx.card) (hs : 0 < Ry.card) {S : Finset (Vtx a b)}
    (hS : ∀ w ∈ S, w.1 ∈ Rx ∧ w.2 ∈ Ry) :
    (toMat Rx Ry hr hs S).card = S.card := by
  apply card_image_of_injOn
  intro w hw v hv h
  simp only [Prod.mk.injEq] at h
  apply Prod.ext
  · have := congrArg (Rx.orderEmbOfFin rfl) h.1
    rwa [emb_rankOf hr (hS w hw).1, emb_rankOf hr (hS v hv).1] at this
  · have := congrArg (Ry.orderEmbOfFin rfl) h.2
    rwa [emb_rankOf hs (hS w hw).2, emb_rankOf hs (hS v hv).2] at this

lemma supp_ofMat {a b : ℕ} {Rx : Finset (Fin a)} {Ry : Finset (Fin b)}
    {M : Finset (Fin Rx.card × Fin Ry.card)} (hM : noEmpty M) :
    suppX (ofMat Rx Ry M) = Rx ∧ suppY (ofMat Rx Ry M) = Ry := by
  constructor
  · ext x
    constructor
    · intro hx
      obtain ⟨w, hw, rfl⟩ := mem_image.mp hx
      obtain ⟨p, -, rfl⟩ := mem_image.mp hw
      exact orderEmbOfFin_mem Rx rfl p.1
    · intro hx
      have : x ∈ Set.range (Rx.orderEmbOfFin rfl) := by
        rw [range_orderEmbOfFin]; exact hx
      obtain ⟨i, rfl⟩ := this
      obtain ⟨j, hj⟩ := hM.1 i
      exact mem_image_of_mem _ (mem_image_of_mem _ hj)
  · ext y
    constructor
    · intro hy
      obtain ⟨w, hw, rfl⟩ := mem_image.mp hy
      obtain ⟨p, -, rfl⟩ := mem_image.mp hw
      exact orderEmbOfFin_mem Ry rfl p.2
    · intro hy
      have : y ∈ Set.range (Ry.orderEmbOfFin rfl) := by
        rw [range_orderEmbOfFin]; exact hy
      obtain ⟨j, rfl⟩ := this
      obtain ⟨i, hi⟩ := hM.2 j
      exact mem_image_of_mem _ (mem_image_of_mem _ hi)

lemma toMat_ofMat {a b : ℕ} {Rx : Finset (Fin a)} {Ry : Finset (Fin b)}
    (hr : 0 < Rx.card) (hs : 0 < Ry.card)
    (M : Finset (Fin Rx.card × Fin Ry.card)) :
    toMat Rx Ry hr hs (ofMat Rx Ry M) = M := by
  ext p
  constructor
  · intro hp
    obtain ⟨w, hw, rfl⟩ := mem_image.mp hp
    obtain ⟨q, hq, rfl⟩ := mem_image.mp hw
    simpa [rankOf_emb hr, rankOf_emb hs] using hq
  · intro hp
    have : (rankOf Rx hr (Rx.orderEmbOfFin rfl p.1),
        rankOf Ry hs (Ry.orderEmbOfFin rfl p.2)) ∈
        toMat Rx Ry hr hs (ofMat Rx Ry M) :=
      mem_image_of_mem _ (mem_image_of_mem _ hp)
    rwa [rankOf_emb hr, rankOf_emb hs, Prod.mk.eta] at this

lemma ofMat_toMat {a b : ℕ} {Rx : Finset (Fin a)} {Ry : Finset (Fin b)}
    (hr : 0 < Rx.card) (hs : 0 < Ry.card) {S : Finset (Vtx a b)}
    (hS : ∀ w ∈ S, w.1 ∈ Rx ∧ w.2 ∈ Ry) :
    ofMat Rx Ry (toMat Rx Ry hr hs S) = S := by
  ext w
  constructor
  · intro hw
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hw
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hp
    rw [emb_rankOf hr (hS v hv).1, emb_rankOf hs (hS v hv).2, Prod.mk.eta]
    exact hv
  · intro hw
    have h := mem_image_of_mem (fun p : Fin Rx.card × Fin Ry.card =>
      (Rx.orderEmbOfFin rfl p.1, Ry.orderEmbOfFin rfl p.2))
      (mem_image_of_mem (fun v : Vtx a b =>
        (rankOf Rx hr v.1, rankOf Ry hs v.2)) hw)
    rwa [emb_rankOf hr (hS w hw).1, emb_rankOf hs (hS w hw).2, Prod.mk.eta] at h

lemma noEmpty_toMat {a b : ℕ} {Rx : Finset (Fin a)} {Ry : Finset (Fin b)}
    (hr : 0 < Rx.card) (hs : 0 < Ry.card) {S : Finset (Vtx a b)}
    (hX : suppX S = Rx) (hY : suppY S = Ry) :
    noEmpty (toMat Rx Ry hr hs S) := by
  constructor
  · intro i
    have hi : Rx.orderEmbOfFin rfl i ∈ suppX S := by
      rw [hX]; exact orderEmbOfFin_mem Rx rfl i
    obtain ⟨w, hw, hw1⟩ := mem_image.mp hi
    refine ⟨rankOf Ry hs w.2, ?_⟩
    have h := mem_image_of_mem (fun v : Vtx a b =>
      (rankOf Rx hr v.1, rankOf Ry hs v.2)) hw
    rwa [hw1, rankOf_emb hr] at h
  · intro j
    have hj : Ry.orderEmbOfFin rfl j ∈ suppY S := by
      rw [hY]; exact orderEmbOfFin_mem Ry rfl j
    obtain ⟨w, hw, hw2⟩ := mem_image.mp hj
    refine ⟨rankOf Rx hr w.1, ?_⟩
    have h := mem_image_of_mem (fun v : Vtx a b =>
      (rankOf Rx hr v.1, rankOf Ry hs v.2)) hw
    rwa [hw2, rankOf_emb hs] at h

/- S 中点的坐标属于其支撑。 -/
lemma mem_supp {a b : ℕ} {S : Finset (Vtx a b)} {w : Vtx a b} (hw : w ∈ S) :
    w.1 ∈ suppX S ∧ w.2 ∈ suppY S :=
  ⟨mem_image_of_mem _ hw, mem_image_of_mem _ hw⟩

lemma cut_count_bounds {a : ℕ} {Rx : Finset (Fin a)} {c : ℕ}
    (h1 : ∃ x ∈ Rx, x.val ≤ c) (h2 : ∃ x ∈ Rx, c < x.val) :
    0 < (Rx.filter (fun y => y.val ≤ c)).card ∧
      (Rx.filter (fun y => y.val ≤ c)).card < Rx.card := by
  obtain ⟨x, hx, hxc⟩ := h1
  obtain ⟨y, hy, hyc⟩ := h2
  constructor
  · exact card_pos.mpr ⟨x, mem_filter.mpr ⟨hx, hxc⟩⟩
  · apply card_lt_card
    refine ⟨filter_subset _ _, fun hsub => ?_⟩
    have := hsub hy
    rw [mem_filter] at this
    omega

lemma coord_le_of_rank_lt {a : ℕ} {Rx : Finset (Fin a)} (hr : 0 < Rx.card)
    {x : Fin a} (hx : x ∈ Rx) {r1 : ℕ} (h : r1 - 1 < Rx.card)
    (hlt : (rankOf Rx hr x).val < r1) :
    x.val ≤ (Rx.orderEmbOfFin rfl ⟨r1 - 1, h⟩).val := by
  rw [← emb_rankOf hr hx]
  exact (Rx.orderEmbOfFin rfl).monotone (by
    show (rankOf Rx hr x).val ≤ r1 - 1
    omega)

lemma coord_gt_of_le_rank {a : ℕ} {Rx : Finset (Fin a)} (hr : 0 < Rx.card)
    {x : Fin a} (hx : x ∈ Rx) {r1 : ℕ} (h : r1 - 1 < Rx.card) (hr1 : 0 < r1)
    (hle : r1 ≤ (rankOf Rx hr x).val) :
    (Rx.orderEmbOfFin rfl ⟨r1 - 1, h⟩).val < x.val := by
  rw [← emb_rankOf hr hx]
  exact (Rx.orderEmbOfFin rfl).strictMono (by
    show r1 - 1 < (rankOf Rx hr x).val
    omega)

lemma cut_val_lt {a : ℕ} {Rx : Finset (Fin a)} {i : Fin Rx.card}
    (hi : i.val + 1 < Rx.card) :
    (Rx.orderEmbOfFin rfl i).val < a - 1 := by
  have h1 : (Rx.orderEmbOfFin rfl i).val <
      (Rx.orderEmbOfFin rfl ⟨i.val + 1, hi⟩).val :=
    (Rx.orderEmbOfFin rfl).strictMono (by show i.val < i.val + 1; omega)
  have h2 := (Rx.orderEmbOfFin rfl ⟨i.val + 1, hi⟩).2
  omega

lemma sameDiag_iff {a b : ℕ} {Rx : Finset (Fin a)} {Ry : Finset (Fin b)}
    (hr : 0 < Rx.card) (hs : 0 < Ry.card) {S : Finset (Vtx a b)}
    (hX : suppX S = Rx) (hY : suppY S = Ry) :
    sameDiag S ↔ sameCut (toMat Rx Ry hr hs S) := by
  have hS : ∀ w ∈ S, w.1 ∈ Rx ∧ w.2 ∈ Ry := by
    intro w hw
    have h := mem_supp hw
    rwa [hX, hY] at h
  have hNE := noEmpty_toMat hr hs hX hY
  constructor
  · rintro ⟨c, d, -, -, hcont, ⟨w, hw, hw1, hw2⟩, ⟨v, hv, hv1, hv2⟩⟩
    obtain ⟨hr10, hr1⟩ := cut_count_bounds
      ⟨w.1, (hS w hw).1, hw1⟩ ⟨v.1, (hS v hv).1, hv1⟩
    obtain ⟨hs10, hs1⟩ := cut_count_bounds
      ⟨w.2, (hS w hw).2, hw2⟩ ⟨v.2, (hS v hv).2, hv2⟩
    refine ⟨_, _, hr10, hr1, hs10, hs1, fun p hp => ?_⟩
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hp
    cases hcont u hu with
    | inl h =>
      exact Or.inl ⟨(rankOf_lt_card_filter_le hr (hS u hu).1 c).mpr h.1,
        (rankOf_lt_card_filter_le hs (hS u hu).2 d).mpr h.2⟩
    | inr h =>
      exact Or.inr ⟨card_filter_le_le_rankOf hr (hS u hu).1 c h.1,
        card_filter_le_le_rankOf hs (hS u hu).2 d h.2⟩
  · rintro ⟨r1, s1, hr10, hr1, hs10, hs1, hcut⟩
    have hcr : r1 - 1 < Rx.card := by omega
    have hcs : s1 - 1 < Ry.card := by omega
    refine ⟨(Rx.orderEmbOfFin rfl ⟨r1 - 1, hcr⟩).val,
      (Ry.orderEmbOfFin rfl ⟨s1 - 1, hcs⟩).val,
      cut_val_lt (by show r1 - 1 + 1 < Rx.card; omega),
      cut_val_lt (by show s1 - 1 + 1 < Ry.card; omega), ?_, ?_, ?_⟩
    · intro w hw
      have hp : (rankOf Rx hr w.1, rankOf Ry hs w.2) ∈ toMat Rx Ry hr hs S :=
        mem_image_of_mem _ hw
      cases hcut _ hp with
      | inl h =>
        exact Or.inl ⟨coord_le_of_rank_lt hr (hS w hw).1 hcr h.1,
          coord_le_of_rank_lt hs (hS w hw).2 hcs h.2⟩
      | inr h =>
        exact Or.inr ⟨coord_gt_of_le_rank hr (hS w hw).1 hcr hr10 h.1,
          coord_gt_of_le_rank hs (hS w hw).2 hcs hs10 h.2⟩
    · obtain ⟨j, hj⟩ := hNE.1 ⟨0, hr⟩
      obtain ⟨w, hw, hpw⟩ := mem_image.mp hj
      have h1 : (rankOf Rx hr w.1).val < r1 := by
        have heq : (rankOf Rx hr w.1).val = 0 := congrArg (fun p => p.1.val) hpw
        omega
      have h2 : (rankOf Ry hs w.2).val < s1 := by
        cases hcut _ hj with
        | inl h =>
          have heq : (rankOf Ry hs w.2).val = j.val := congrArg (fun p => p.2.val) hpw
          have hj2 : j.val < s1 := h.2
          omega
        | inr h => simp at h; omega
      exact ⟨w, hw, coord_le_of_rank_lt hr (hS w hw).1 hcr h1,
        coord_le_of_rank_lt hs (hS w hw).2 hcs h2⟩
    · obtain ⟨j, hj⟩ := hNE.1 ⟨Rx.card - 1, by omega⟩
      obtain ⟨w, hw, hpw⟩ := mem_image.mp hj
      have h1 : r1 ≤ (rankOf Rx hr w.1).val := by
        have heq : (rankOf Rx hr w.1).val = Rx.card - 1 := congrArg (fun p => p.1.val) hpw
        omega
      have h2 : s1 ≤ (rankOf Ry hs w.2).val := by
        cases hcut _ hj with
        | inl h => simp at h; omega
        | inr h =>
          have heq : (rankOf Ry hs w.2).val = j.val := congrArg (fun p => p.2.val) hpw
          have hj2 : s1 ≤ j.val := h.2
          omega
      exact ⟨w, hw, coord_gt_of_le_rank hr (hS w hw).1 hcr hr10 h1,
        coord_gt_of_le_rank hs (hS w hw).2 hcs hs10 h2⟩

lemma revDiag_iff {a b : ℕ} {Rx : Finset (Fin a)} {Ry : Finset (Fin b)}
    (hr : 0 < Rx.card) (hs : 0 < Ry.card) {S : Finset (Vtx a b)}
    (hX : suppX S = Rx) (hY : suppY S = Ry) :
    revDiag S ↔ revCut (toMat Rx Ry hr hs S) := by
  have hS : ∀ w ∈ S, w.1 ∈ Rx ∧ w.2 ∈ Ry := by
    intro w hw
    have h := mem_supp hw
    rwa [hX, hY] at h
  have hNE := noEmpty_toMat hr hs hX hY
  constructor
  · rintro ⟨c, d, -, -, hcont, ⟨w, hw, hw1, hw2⟩, ⟨v, hv, hv1, hv2⟩⟩
    obtain ⟨hr10, hr1⟩ := cut_count_bounds
      ⟨w.1, (hS w hw).1, hw1⟩ ⟨v.1, (hS v hv).1, hv1⟩
    obtain ⟨hs10, hs1⟩ := cut_count_bounds
      ⟨v.2, (hS v hv).2, hv2⟩ ⟨w.2, (hS w hw).2, hw2⟩
    refine ⟨_, _, hr10, hr1, hs10, hs1, fun p hp => ?_⟩
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hp
    cases hcont u hu with
    | inl h =>
      exact Or.inl ⟨(rankOf_lt_card_filter_le hr (hS u hu).1 c).mpr h.1,
        card_filter_le_le_rankOf hs (hS u hu).2 d h.2⟩
    | inr h =>
      exact Or.inr ⟨card_filter_le_le_rankOf hr (hS u hu).1 c h.1,
        (rankOf_lt_card_filter_le hs (hS u hu).2 d).mpr h.2⟩
  · rintro ⟨r1, s1, hr10, hr1, hs10, hs1, hcut⟩
    have hcr : r1 - 1 < Rx.card := by omega
    have hcs : s1 - 1 < Ry.card := by omega
    refine ⟨(Rx.orderEmbOfFin rfl ⟨r1 - 1, hcr⟩).val,
      (Ry.orderEmbOfFin rfl ⟨s1 - 1, hcs⟩).val,
      cut_val_lt (by show r1 - 1 + 1 < Rx.card; omega),
      cut_val_lt (by show s1 - 1 + 1 < Ry.card; omega), ?_, ?_, ?_⟩
    · intro w hw
      have hp : (rankOf Rx hr w.1, rankOf Ry hs w.2) ∈ toMat Rx Ry hr hs S :=
        mem_image_of_mem _ hw
      cases hcut _ hp with
      | inl h =>
        exact Or.inl ⟨coord_le_of_rank_lt hr (hS w hw).1 hcr h.1,
          coord_gt_of_le_rank hs (hS w hw).2 hcs hs10 h.2⟩
      | inr h =>
        exact Or.inr ⟨coord_gt_of_le_rank hr (hS w hw).1 hcr hr10 h.1,
          coord_le_of_rank_lt hs (hS w hw).2 hcs h.2⟩
    · obtain ⟨j, hj⟩ := hNE.1 ⟨0, hr⟩
      obtain ⟨w, hw, hpw⟩ := mem_image.mp hj
      have h1 : (rankOf Rx hr w.1).val < r1 := by
        have heq : (rankOf Rx hr w.1).val = 0 := congrArg (fun p => p.1.val) hpw
        omega
      have h2 : s1 ≤ (rankOf Ry hs w.2).val := by
        cases hcut _ hj with
        | inl h =>
          have heq : (rankOf Ry hs w.2).val = j.val := congrArg (fun p => p.2.val) hpw
          have hj2 : s1 ≤ j.val := h.2
          omega
        | inr h => simp at h; omega
      exact ⟨w, hw, coord_le_of_rank_lt hr (hS w hw).1 hcr h1,
        coord_gt_of_le_rank hs (hS w hw).2 hcs hs10 h2⟩
    · obtain ⟨j, hj⟩ := hNE.1 ⟨Rx.card - 1, by omega⟩
      obtain ⟨w, hw, hpw⟩ := mem_image.mp hj
      have h1 : r1 ≤ (rankOf Rx hr w.1).val := by
        have heq : (rankOf Rx hr w.1).val = Rx.card - 1 := congrArg (fun p => p.1.val) hpw
        omega
      have h2 : (rankOf Ry hs w.2).val < s1 := by
        cases hcut _ hj with
        | inl h => simp at h; omega
        | inr h =>
          have heq : (rankOf Ry hs w.2).val = j.val := congrArg (fun p => p.2.val) hpw
          have hj2 : j.val < s1 := h.2
          omega
      exact ⟨w, hw, coord_gt_of_le_rank hr (hS w hw).1 hcr hr10 h1,
        coord_le_of_rank_lt hs (hS w hw).2 hcs h2⟩

/- 固定支撑时 S 与无空行列、无切矩阵双射，内层和为 H。 -/
open Classical in
lemma inner_sum {a b : ℕ}
    (hH : ∀ r s, 1 ≤ r → 1 ≤ s → Hpoly r s =
      genPoly (univ.filter (fun M : Finset (Fin r × Fin s) =>
        noEmpty M ∧ ¬sameCut M ∧ ¬revCut M)))
    {Rx : Finset (Fin a)} {Ry : Finset (Fin b)}
    (hr : 0 < Rx.card) (hs : 0 < Ry.card) :
    (∑ S ∈ univ.filter (fun S : Finset (Vtx a b) =>
        suppX S = Rx ∧ suppY S = Ry ∧ ¬sameDiag S ∧ ¬revDiag S), X ^ S.card)
      = Hpoly Rx.card Ry.card := by
  rw [hH Rx.card Ry.card hr hs]
  unfold genPoly
  apply sum_bij (fun S _ => toMat Rx Ry hr hs S)
  · intro S hS
    rw [mem_filter] at hS ⊢
    obtain ⟨-, hX, hY, hd, hr'⟩ := hS
    exact ⟨mem_univ _, noEmpty_toMat hr hs hX hY,
      fun h => hd ((sameDiag_iff hr hs hX hY).mpr h),
      fun h => hr' ((revDiag_iff hr hs hX hY).mpr h)⟩
  · intro S₁ h₁ S₂ h₂ h
    rw [mem_filter] at h₁ h₂
    have hmem : ∀ S : Finset (Vtx a b), suppX S = Rx → suppY S = Ry →
        ∀ w ∈ S, w.1 ∈ Rx ∧ w.2 ∈ Ry := by
      intro S hX hY w hw
      have := mem_supp hw
      rwa [hX, hY] at this
    rw [← ofMat_toMat hr hs (hmem S₁ h₁.2.1 h₁.2.2.1),
      ← ofMat_toMat hr hs (hmem S₂ h₂.2.1 h₂.2.2.1), h]
  · intro M hM
    rw [mem_filter] at hM
    obtain ⟨hX, hY⟩ := supp_ofMat hM.2.1
    refine ⟨ofMat Rx Ry M, ?_, toMat_ofMat hr hs M⟩
    rw [mem_filter]
    refine ⟨mem_univ _, hX, hY, fun hd => hM.2.2.1 ?_,
      fun hd => hM.2.2.2 ?_⟩
    · rw [← toMat_ofMat hr hs M]
      exact (sameDiag_iff hr hs hX hY).mp hd
    · rw [← toMat_ofMat hr hs M]
      exact (revDiag_iff hr hs hX hY).mp hd
  · intro S hS
    rw [mem_filter] at hS
    have hmem : ∀ w ∈ S, w.1 ∈ Rx ∧ w.2 ∈ Ry := by
      intro w hw
      have := mem_supp hw
      rwa [hS.2.1, hS.2.2.1] at this
    rw [toMat_card hr hs hmem]

/- 按支撑对、再按支撑大小分组的一般公式。 -/
open Classical in
lemma genPoly_diag {a b : ℕ}
    (hH : ∀ r s, 1 ≤ r → 1 ≤ s → Hpoly r s =
      genPoly (univ.filter (fun M : Finset (Fin r × Fin s) =>
        noEmpty M ∧ ¬sameCut M ∧ ¬revCut M)))
    (Q : Finset (Fin a) → Finset (Fin b) → Prop)
    (hQ : ∀ Rx Ry, Q Rx Ry → Rx.Nonempty ∧ Ry.Nonempty) :
    genPoly (univ.filter (fun S : Finset (Vtx a b) =>
        Q (suppX S) (suppY S) ∧ ¬sameDiag S ∧ ¬revDiag S))
      = ∑ r ∈ Icc 1 a, ∑ s ∈ Icc 1 b,
          C (((univ.filter (fun p : Finset (Fin a) × Finset (Fin b) =>
            Q p.1 p.2 ∧ p.1.card = r ∧ p.2.card = s)).card : ℤ)) * Hpoly r s := by
  classical
  have step1 : genPoly (univ.filter (fun S : Finset (Vtx a b) =>
        Q (suppX S) (suppY S) ∧ ¬sameDiag S ∧ ¬revDiag S))
      = ∑ p ∈ univ.filter (fun p : Finset (Fin a) × Finset (Fin b) =>
          Q p.1 p.2 ∧ p.1.Nonempty ∧ p.2.Nonempty),
          Hpoly p.1.card p.2.card := by
    unfold genPoly
    rw [← sum_fiberwise_of_maps_to
      (g := fun S : Finset (Vtx a b) => (suppX S, suppY S))
      (t := univ.filter (fun p : Finset (Fin a) × Finset (Fin b) =>
        Q p.1 p.2 ∧ p.1.Nonempty ∧ p.2.Nonempty))
      (by
        intro S hS
        rw [mem_filter] at hS ⊢
        exact ⟨mem_univ _, hS.2.1, hQ _ _ hS.2.1⟩)]
    apply sum_congr rfl
    intro p hp
    rw [mem_filter] at hp
    have hr : 0 < p.1.card := card_pos.mpr hp.2.2.1
    have hs : 0 < p.2.card := card_pos.mpr hp.2.2.2
    rw [← inner_sum hH hr hs]
    apply sum_congr _ (fun S _ => rfl)
    ext S
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨⟨hQ', hd, hr'⟩, hEq⟩
      have hX : suppX S = p.1 := congrArg Prod.fst hEq
      have hY : suppY S = p.2 := congrArg Prod.snd hEq
      exact ⟨hX, hY, hd, hr'⟩
    · rintro ⟨hX, hY, hd, hr'⟩
      refine ⟨⟨?_, hd, hr'⟩, Prod.ext hX hY⟩
      rw [hX, hY]
      exact hp.2.1
  rw [step1]
  rw [← sum_fiberwise_of_maps_to
    (g := fun p : Finset (Fin a) × Finset (Fin b) => (p.1.card, p.2.card))
    (t := Icc 1 a ×ˢ Icc 1 b)
    (by
      intro p hp
      rw [mem_filter] at hp
      rw [mem_product, mem_Icc, mem_Icc]
      have h1 : p.1.card ≤ a := by
        have := card_le_univ p.1
        rwa [Fintype.card_fin] at this
      have h2 : p.2.card ≤ b := by
        have := card_le_univ p.2
        rwa [Fintype.card_fin] at this
      exact ⟨⟨card_pos.mpr hp.2.2.1, h1⟩, ⟨card_pos.mpr hp.2.2.2, h2⟩⟩)]
  have hprod := sum_product' (Icc 1 a) (Icc 1 b)
    (fun r s => ∑ p ∈ (univ.filter (fun p : Finset (Fin a) × Finset (Fin b) =>
        Q p.1 p.2 ∧ p.1.Nonempty ∧ p.2.Nonempty)).filter
        (fun p => (p.1.card, p.2.card) = (r, s)), Hpoly p.1.card p.2.card)
  rw [hprod]
  apply sum_congr rfl
  intro r hr
  apply sum_congr rfl
  intro s hs
  rw [mem_Icc] at hr hs
  have hset : (univ.filter (fun p : Finset (Fin a) × Finset (Fin b) =>
        Q p.1 p.2 ∧ p.1.Nonempty ∧ p.2.Nonempty)).filter
        (fun p => (p.1.card, p.2.card) = (r, s))
      = univ.filter (fun p : Finset (Fin a) × Finset (Fin b) =>
          Q p.1 p.2 ∧ p.1.card = r ∧ p.2.card = s) := by
    ext p
    simp only [mem_filter, mem_univ, true_and, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨hQ', -, -⟩, h1, h2⟩
      exact ⟨hQ', h1, h2⟩
    · rintro ⟨hQ', h1, h2⟩
      refine ⟨⟨hQ', ?_, ?_⟩, h1, h2⟩
      · exact card_pos.mp (by omega)
      · exact card_pos.mp (by omega)
  rw [hset]
  calc (∑ p ∈ univ.filter (fun p : Finset (Fin a) × Finset (Fin b) =>
          Q p.1 p.2 ∧ p.1.card = r ∧ p.2.card = s), Hpoly p.1.card p.2.card)
      = ∑ _p ∈ univ.filter (fun p : Finset (Fin a) × Finset (Fin b) =>
          Q p.1 p.2 ∧ p.1.card = r ∧ p.2.card = s), Hpoly r s := by
        apply sum_congr rfl
        intro p hp
        rw [mem_filter] at hp
        rw [hp.2.2.1, hp.2.2.2]
    _ = C (((univ.filter (fun p : Finset (Fin a) × Finset (Fin b) =>
          Q p.1 p.2 ∧ p.1.card = r ∧ p.2.card = s)).card : ℤ)) * Hpoly r s := by
        rw [sum_const, nsmul_eq_mul]
        norm_cast

lemma spanSupp_iff {a : ℕ} (ha : 2 ≤ a) (Rx : Finset (Fin a)) :
    spanSupp Rx ↔ (⟨0, by omega⟩ : Fin a) ∈ Rx ∧ (⟨a - 1, by omega⟩ : Fin a) ∈ Rx := by
  constructor
  · rintro ⟨⟨x, hx, h0⟩, ⟨y, hy, h1⟩⟩
    have hx' : x = ⟨0, by omega⟩ := Fin.ext h0
    have hy' : y = ⟨a - 1, by omega⟩ := Fin.ext h1
    rw [hx'] at hx
    rw [hy'] at hy
    exact ⟨hx, hy⟩
  · rintro ⟨h0, h1⟩
    exact ⟨⟨_, h0, rfl⟩, ⟨_, h1, rfl⟩⟩

lemma card_all_support {a r : ℕ} :
    (univ.filter (fun Rx : Finset (Fin a) => Rx.card = r)).card
      = Nat.choose a r := by
  have hset : univ.filter (fun Rx : Finset (Fin a) => Rx.card = r)
      = powersetCard r univ := by
    ext Rx
    simp [mem_powersetCard]
  rw [hset, card_powersetCard, card_univ, Fintype.card_fin]

open Classical in
lemma card_span_support {a r : ℕ} (ha : 2 ≤ a) :
    (univ.filter (fun Rx : Finset (Fin a) => spanSupp Rx ∧ Rx.card = r)).card
      = spanCnt a r := by
  classical
  by_cases hr : 2 ≤ r
  · have hcnt : spanCnt a r = Nat.choose (a - 2) (r - 2) := by
      unfold spanCnt; rw [if_pos hr]
    rw [hcnt]
    set x0 : Fin a := ⟨0, by omega⟩ with hx0
    set x1 : Fin a := ⟨a - 1, by omega⟩ with hx1
    have hne : x0 ≠ x1 := by
      intro h
      have := congrArg Fin.val h
      simp [hx0, hx1] at this
      omega
    have htarget : (powersetCard (r - 2) (univ \ {x0, x1})).card
        = Nat.choose (a - 2) (r - 2) := by
      rw [card_powersetCard, card_sdiff, card_univ,
        Fintype.card_fin, inter_univ, card_pair hne]
    rw [← htarget]
    apply card_bij (fun Rx _ => Rx \ {x0, x1})
    · intro Rx hRx
      rw [mem_filter] at hRx
      obtain ⟨hspan, hcard⟩ := hRx.2
      rw [spanSupp_iff ha] at hspan
      rw [mem_powersetCard]
      constructor
      · intro y hy
        rw [mem_sdiff] at hy ⊢
        exact ⟨mem_univ y, hy.2⟩
      · have hsub : {x0, x1} ⊆ Rx := by
          intro y hy
          simp only [mem_insert, mem_singleton] at hy
          cases hy with
          | inl h => rw [h]; exact hspan.1
          | inr h => rw [h]; exact hspan.2
        rw [card_sdiff, inter_eq_left.mpr hsub, card_pair hne, hcard]
    · intro Rx₁ h₁ Rx₂ h₂ h
      rw [mem_filter] at h₁ h₂
      rw [spanSupp_iff ha] at h₁ h₂
      have hsub₁ : {x0, x1} ⊆ Rx₁ := by
        intro y hy
        simp only [mem_insert, mem_singleton] at hy
        cases hy with
        | inl hh => rw [hh]; exact h₁.2.1.1
        | inr hh => rw [hh]; exact h₁.2.1.2
      have hsub₂ : {x0, x1} ⊆ Rx₂ := by
        intro y hy
        simp only [mem_insert, mem_singleton] at hy
        cases hy with
        | inl hh => rw [hh]; exact h₂.2.1.1
        | inr hh => rw [hh]; exact h₂.2.1.2
      rw [← sdiff_union_of_subset hsub₁, ← sdiff_union_of_subset hsub₂, h]
    · intro T hT
      rw [mem_powersetCard] at hT
      refine ⟨T ∪ {x0, x1}, ?_, ?_⟩
      · rw [mem_filter]
        refine ⟨mem_univ _, ?_, ?_⟩
        · rw [spanSupp_iff ha]
          exact ⟨mem_union_right _ (by rw [hx0]; exact mem_insert_self _ _),
            mem_union_right _ (by rw [hx1]; simp)⟩
        · have hdisj : Disjoint T {x0, x1} := by
            rw [disjoint_iff_inter_eq_empty]
            apply eq_empty_of_forall_notMem
            intro y hy
            rw [mem_inter] at hy
            have := hT.1 hy.1
            rw [mem_sdiff] at this
            exact this.2 hy.2
          rw [card_union_of_disjoint hdisj, card_pair hne, hT.2]
          omega
      · ext y
        simp only [mem_sdiff, mem_union, mem_insert, mem_singleton]
        constructor
        · rintro ⟨hy | hy, hnot⟩
          · exact hy
          · exact absurd hy hnot
        · intro hy
          refine ⟨Or.inl hy, ?_⟩
          intro hbad
          have := hT.1 hy
          rw [mem_sdiff] at this
          exact this.2 (by
            cases hbad with
            | inl h => rw [h]; simp
            | inr h => rw [h]; simp)
  · have hcnt : spanCnt a r = 0 := by
      unfold spanCnt; rw [if_neg hr]
    rw [hcnt, card_eq_zero]
    apply eq_empty_of_forall_notMem
    intro Rx hRx
    rw [mem_filter] at hRx
    obtain ⟨hspan, hcard⟩ := hRx.2
    rw [spanSupp_iff ha] at hspan
    have hne : (⟨0, by omega⟩ : Fin a) ≠ ⟨a - 1, by omega⟩ := by
      intro h
      have := congrArg Fin.val h
      simp at this
      omega
    have hsub : {(⟨0, by omega⟩ : Fin a), ⟨a - 1, by omega⟩} ⊆ Rx := by
      intro y hy
      simp only [mem_insert, mem_singleton] at hy
      cases hy with
      | inl h => rw [h]; exact hspan.1
      | inr h => rw [h]; exact hspan.2
    have := card_le_card hsub
    rw [card_pair hne, hcard] at this
    omega

/- 成对支撑计数：两轴都跨越。 -/
open Classical in
lemma card_pair_span_span {a b r s : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) :
    (univ.filter (fun p : Finset (Fin a) × Finset (Fin b) =>
      (spanSupp p.1 ∧ spanSupp p.2) ∧ p.1.card = r ∧ p.2.card = s)).card
      = spanCnt a r * spanCnt b s := by
  classical
  have hset : univ.filter (fun p : Finset (Fin a) × Finset (Fin b) =>
        (spanSupp p.1 ∧ spanSupp p.2) ∧ p.1.card = r ∧ p.2.card = s)
      = (univ.filter (fun Rx : Finset (Fin a) => spanSupp Rx ∧ Rx.card = r)) ×ˢ
        (univ.filter (fun Ry : Finset (Fin b) => spanSupp Ry ∧ Ry.card = s)) := by
    ext p
    simp only [mem_filter, mem_univ, true_and, mem_product]
    tauto
  rw [hset, card_product, card_span_support ha, card_span_support hb]

/- 成对支撑计数：一轴跨越、另一轴任意。 -/
open Classical in
lemma card_pair_span_all {a b r s : ℕ} (ha : 2 ≤ a) :
    (univ.filter (fun p : Finset (Fin a) × Finset (Fin b) =>
      spanSupp p.1 ∧ p.1.card = r ∧ p.2.card = s)).card
      = spanCnt a r * Nat.choose b s := by
  classical
  have hset : univ.filter (fun p : Finset (Fin a) × Finset (Fin b) =>
        spanSupp p.1 ∧ p.1.card = r ∧ p.2.card = s)
      = (univ.filter (fun Rx : Finset (Fin a) => spanSupp Rx ∧ Rx.card = r)) ×ˢ
        (univ.filter (fun Ry : Finset (Fin b) => Ry.card = s)) := by
    ext p
    simp only [mem_filter, mem_univ, true_and, mem_product]
    tauto
  rw [hset, card_product, card_span_support ha, card_all_support]

open Classical in
lemma card_pair_all_span {a b r s : ℕ} (hb : 2 ≤ b) :
    (univ.filter (fun p : Finset (Fin a) × Finset (Fin b) =>
      spanSupp p.2 ∧ p.1.card = r ∧ p.2.card = s)).card
      = Nat.choose a r * spanCnt b s := by
  classical
  have hset : univ.filter (fun p : Finset (Fin a) × Finset (Fin b) =>
        spanSupp p.2 ∧ p.1.card = r ∧ p.2.card = s)
      = (univ.filter (fun Rx : Finset (Fin a) => Rx.card = r)) ×ˢ
        (univ.filter (fun Ry : Finset (Fin b) => spanSupp Ry ∧ Ry.card = s)) := by
    ext p
    simp only [mem_filter, mem_univ, true_and, mem_product]
    tauto
  rw [hset, card_product, card_all_support, card_span_support hb]

/- 成对支撑计数：至少一轴跨越（容斥，整数形式）。 -/
open Classical in
lemma card_pair_span_or {a b r s : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) :
    ((univ.filter (fun p : Finset (Fin a) × Finset (Fin b) =>
      (spanSupp p.1 ∨ spanSupp p.2) ∧ p.1.card = r ∧ p.2.card = s)).card : ℤ)
      = (spanCnt a r * Nat.choose b s + Nat.choose a r * spanCnt b s : ℤ)
        - spanCnt a r * spanCnt b s := by
  classical
  set A := univ.filter (fun p : Finset (Fin a) × Finset (Fin b) =>
    spanSupp p.1 ∧ p.1.card = r ∧ p.2.card = s) with hA
  set B := univ.filter (fun p : Finset (Fin a) × Finset (Fin b) =>
    spanSupp p.2 ∧ p.1.card = r ∧ p.2.card = s) with hB
  have hunion : univ.filter (fun p : Finset (Fin a) × Finset (Fin b) =>
        (spanSupp p.1 ∨ spanSupp p.2) ∧ p.1.card = r ∧ p.2.card = s) = A ∪ B := by
    ext p
    simp only [hA, hB, mem_filter, mem_univ, true_and, mem_union]
    tauto
  have hinter : A ∩ B = univ.filter (fun p : Finset (Fin a) × Finset (Fin b) =>
        (spanSupp p.1 ∧ spanSupp p.2) ∧ p.1.card = r ∧ p.2.card = s) := by
    ext p
    simp only [hA, hB, mem_filter, mem_univ, true_and, mem_inter]
    tauto
  have h := card_union_add_card_inter A B
  have hAcard : A.card = spanCnt a r * Nat.choose b s := card_pair_span_all ha
  have hBcard : B.card = Nat.choose a r * spanCnt b s := card_pair_all_span hb
  rw [hinter, card_pair_span_span ha hb, hAcard, hBcard] at h
  rw [hunion]
  have h' : ((A ∪ B).card : ℤ) + (spanCnt a r * spanCnt b s : ℤ)
      = (spanCnt a r * Nat.choose b s : ℤ)
        + (Nat.choose a r * spanCnt b s : ℤ) := by
    exact_mod_cast h
  push_cast
  omega

lemma not_spansX_of_lineX {a b : ℕ} {S : Finset (Vtx a b)}
    (h : lineX S) : ¬spansX S := by
  obtain ⟨c, hc0, -, hall⟩ := h
  rintro ⟨⟨w, hw, h0⟩, -⟩
  have := hall w hw
  omega

lemma not_spansY_of_lineY {a b : ℕ} {S : Finset (Vtx a b)}
    (h : lineY S) : ¬spansY S := by
  obtain ⟨c, hc0, -, hall⟩ := h
  rintro ⟨⟨w, hw, h0⟩, -⟩
  have := hall w hw
  omega

lemma not_sameDiag_of_lineX {a b : ℕ} {S : Finset (Vtx a b)}
    (h : lineX S) : ¬sameDiag S := by
  obtain ⟨c, -, -, hall⟩ := h
  rintro ⟨c', -, -, -, -, ⟨w, hw, hw1, -⟩, ⟨v, hv, hv1, -⟩⟩
  have h1 := hall w hw
  have h2 := hall v hv
  omega

lemma not_revDiag_of_lineX {a b : ℕ} {S : Finset (Vtx a b)}
    (h : lineX S) : ¬revDiag S := by
  obtain ⟨c, -, -, hall⟩ := h
  rintro ⟨c', -, -, -, -, ⟨w, hw, hw1, -⟩, ⟨v, hv, hv1, -⟩⟩
  have h1 := hall w hw
  have h2 := hall v hv
  omega

lemma not_sameDiag_of_lineY {a b : ℕ} {S : Finset (Vtx a b)}
    (h : lineY S) : ¬sameDiag S := by
  obtain ⟨c, -, -, hall⟩ := h
  rintro ⟨-, d', -, -, -, ⟨w, hw, -, hw2⟩, ⟨v, hv, -, hv2⟩⟩
  have h1 := hall w hw
  have h2 := hall v hv
  omega

lemma not_revDiag_of_lineY {a b : ℕ} {S : Finset (Vtx a b)}
    (h : lineY S) : ¬revDiag S := by
  obtain ⟨c, -, -, hall⟩ := h
  rintro ⟨-, d', -, -, -, ⟨w, hw, -, hw2⟩, ⟨v, hv, -, hv2⟩⟩
  have h1 := hall w hw
  have h2 := hall v hv
  omega

/- 跨越子集的生成多项式 X²(1+X)^(b-2)。 -/
open Classical in
lemma sum_spanSupp_pow {b : ℕ} (hb : 2 ≤ b) :
    ((∑ Ry ∈ univ.filter (fun Ry : Finset (Fin b) => spanSupp Ry),
        X ^ Ry.card) : Polynomial ℤ)
      = X ^ 2 * (1 + X) ^ (b - 2) := by
  classical
  set y0 : Fin b := ⟨0, by omega⟩ with hy0
  set y1 : Fin b := ⟨b - 1, by omega⟩ with hy1
  have hne : y0 ≠ y1 := by
    intro h
    have := congrArg Fin.val h
    simp [hy0, hy1] at this
    omega
  have hpow : ((∑ T ∈ (univ \ {y0, y1}).powerset, X ^ T.card) : Polynomial ℤ)
      = (1 + X) ^ (b - 2) := by
    have hcard : (univ \ {y0, y1}).card = b - 2 := by
      rw [card_sdiff, card_univ, Fintype.card_fin, inter_univ, card_pair hne]
    rw [← hcard, show (1 + X : Polynomial ℤ) = X + 1 from by ring,
      ← prod_const (X + 1 : Polynomial ℤ)]
    rw [prod_add]
    apply sum_congr rfl
    intro T _
    simp [prod_const]
  rw [← hpow, Finset.mul_sum]
  apply sum_bij (fun Ry _ => Ry \ {y0, y1})
  · intro Ry hRy
    rw [mem_filter] at hRy
    rw [mem_powerset]
    intro y hy
    rw [mem_sdiff] at hy ⊢
    exact ⟨mem_univ y, hy.2⟩
  · intro Ry₁ h₁ Ry₂ h₂ h
    rw [mem_filter, spanSupp_iff hb] at h₁ h₂
    have hsub₁ : {y0, y1} ⊆ Ry₁ := by
      intro y hy
      simp only [mem_insert, mem_singleton] at hy
      cases hy with
      | inl hh => rw [hh]; exact h₁.2.1
      | inr hh => rw [hh]; exact h₁.2.2
    have hsub₂ : {y0, y1} ⊆ Ry₂ := by
      intro y hy
      simp only [mem_insert, mem_singleton] at hy
      cases hy with
      | inl hh => rw [hh]; exact h₂.2.1
      | inr hh => rw [hh]; exact h₂.2.2
    rw [← sdiff_union_of_subset hsub₁, ← sdiff_union_of_subset hsub₂, h]
  · intro T hT
    rw [mem_powerset] at hT
    refine ⟨T ∪ {y0, y1}, ?_, ?_⟩
    · rw [mem_filter, spanSupp_iff hb]
      exact ⟨mem_univ _, mem_union_right _ (by rw [hy0]; exact mem_insert_self _ _),
        mem_union_right _ (by rw [hy1]; simp)⟩
    · ext y
      simp only [mem_sdiff, mem_union, mem_insert, mem_singleton]
      constructor
      · rintro ⟨hy | hy, hnot⟩
        · exact hy
        · exact absurd hy hnot
      · intro hy
        refine ⟨Or.inl hy, ?_⟩
        intro hbad
        have := hT hy
        rw [mem_sdiff] at this
        exact this.2 (by
          cases hbad with
          | inl h => rw [h]; simp
          | inr h => rw [h]; simp)
  · intro Ry hRy
    rw [mem_filter, spanSupp_iff hb] at hRy
    have hsub : {y0, y1} ⊆ Ry := by
      intro y hy
      simp only [mem_insert, mem_singleton] at hy
      cases hy with
      | inl hh => rw [hh]; exact hRy.2.1
      | inr hh => rw [hh]; exact hRy.2.2
    have hcard : Ry.card = (Ry \ {y0, y1}).card + 2 := by
      rw [card_sdiff, inter_eq_left.mpr hsub, card_pair hne]
      have := card_le_card hsub
      rw [card_pair hne] at this
      omega
    rw [hcard, pow_add, mul_comm]

/- 任取 S 中一点的第一坐标（线集时即线坐标）。 -/
noncomputable def fstCoord {a b : ℕ} (ha : 0 < a) (S : Finset (Vtx a b)) : Fin a :=
  if h : S.Nonempty then (Classical.choose h).1 else ⟨0, ha⟩

lemma fstCoord_spec {a b : ℕ} (ha : 0 < a) {S : Finset (Vtx a b)}
    (h : lineX S) (hS : S.Nonempty) :
    0 < (fstCoord ha S).val ∧ (fstCoord ha S).val < a - 1 ∧
      ∀ w ∈ S, w.1 = fstCoord ha S := by
  obtain ⟨c, hc0, hc1, hall⟩ := h
  have hmem : Classical.choose hS ∈ S := Classical.choose_spec hS
  have hcoord : fstCoord ha S = (Classical.choose hS).1 := by
    unfold fstCoord
    rw [dif_pos hS]
  have hval : (fstCoord ha S).val = c := by
    rw [hcoord]
    exact hall _ hmem
  exact ⟨by omega, by omega, fun v hv => Fin.ext (by rw [hall v hv, hval])⟩

/- 竖线集（跨纵轴）的生成多项式。 -/
open Classical in
lemma genPoly_lineX {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) :
    genPoly (univ.filter (fun S : Finset (Vtx a b) => lineX S ∧ spansY S))
      = C ((a : ℤ) - 2) * (X ^ 2 * (1 + X) ^ (b - 2)) := by
  classical
  have ha0 : 0 < a := by omega
  have hcardx : (univ.filter (fun x : Fin a =>
      0 < x.val ∧ x.val < a - 1)).card = a - 2 := by
    have hne : (⟨0, by omega⟩ : Fin a) ≠ ⟨a - 1, by omega⟩ := by
      intro h
      have := congrArg Fin.val h
      simp at this
      omega
    have hset : univ.filter (fun x : Fin a => 0 < x.val ∧ x.val < a - 1)
        = univ \ {⟨0, by omega⟩, ⟨a - 1, by omega⟩} := by
      ext x
      simp only [mem_filter, mem_univ, true_and, mem_sdiff, mem_insert,
        mem_singleton, not_or]
      constructor
      · rintro ⟨h0, h1⟩
        constructor <;> intro h
        · have := congrArg Fin.val h
          simp at this
          omega
        · have := congrArg Fin.val h
          simp at this
          omega
      · rintro ⟨h0, h1⟩
        have hv0 : x.val ≠ 0 := fun h => h0 (Fin.ext h)
        have hv1 : x.val ≠ a - 1 := fun h => h1 (Fin.ext h)
        have hx := x.2
        omega
    rw [hset, card_sdiff, card_univ, Fintype.card_fin, inter_univ,
      card_pair hne]
  have hchar : ∀ S : Finset (Vtx a b), lineX S → S.Nonempty →
      S = (suppY S).image (fun y => (fstCoord ha0 S, y)) := by
    intro S hline hS
    have hspec := fstCoord_spec ha0 hline hS
    ext w
    constructor
    · intro hw
      exact mem_image.mpr ⟨w.2, (mem_supp hw).2,
        Prod.ext (hspec.2.2 w hw).symm rfl⟩
    · intro hw
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hw
      obtain ⟨v, hv, hv2⟩ := mem_image.mp hy
      have : v = (fstCoord ha0 S, y) := Prod.ext (hspec.2.2 v hv) hv2
      rw [← this]
      exact hv
  unfold genPoly
  calc (∑ S ∈ univ.filter (fun S : Finset (Vtx a b) => lineX S ∧ spansY S),
        X ^ S.card)
      = ∑ p ∈ (univ.filter (fun x : Fin a => 0 < x.val ∧ x.val < a - 1)) ×ˢ
          (univ.filter (fun Ry : Finset (Fin b) => spanSupp Ry)),
          X ^ p.2.card := by
        apply sum_bij (fun S _ => (fstCoord ha0 S, suppY S))
        · intro S hS
          rw [mem_filter] at hS
          obtain ⟨hline, hspan⟩ := hS.2
          have hSne : S.Nonempty := by
            obtain ⟨⟨w, hw, -⟩, -⟩ := hspan
            exact ⟨w, hw⟩
          have hspec := fstCoord_spec ha0 hline hSne
          rw [mem_product, mem_filter, mem_filter]
          exact ⟨⟨mem_univ _, hspec.1, hspec.2.1⟩,
            ⟨mem_univ _, (spansY_iff S).mp hspan⟩⟩
        · intro S₁ h₁ S₂ h₂ h
          rw [mem_filter] at h₁ h₂
          have hne₁ : S₁.Nonempty := by
            obtain ⟨⟨w, hw, -⟩, -⟩ := h₁.2.2
            exact ⟨w, hw⟩
          have hne₂ : S₂.Nonempty := by
            obtain ⟨⟨w, hw, -⟩, -⟩ := h₂.2.2
            exact ⟨w, hw⟩
          rw [hchar S₁ h₁.2.1 hne₁, hchar S₂ h₂.2.1 hne₂]
          have h1 : fstCoord ha0 S₁ = fstCoord ha0 S₂ := congrArg Prod.fst h
          have h2 : suppY S₁ = suppY S₂ := congrArg Prod.snd h
          rw [h1, h2]
        · intro p hp
          rw [mem_product, mem_filter, mem_filter] at hp
          obtain ⟨⟨-, hx0, hx1⟩, ⟨-, hRy⟩⟩ := hp
          obtain ⟨⟨y0, hy0, h0⟩, ⟨y1, hy1, h1⟩⟩ := hRy
          set S := p.2.image (fun y => (p.1, y)) with hSdef
          have hline : lineX S := by
            refine ⟨p.1.val, hx0, hx1, fun w hw => ?_⟩
            obtain ⟨y, -, rfl⟩ := mem_image.mp hw
            rfl
          have hspan : spansY S :=
            ⟨⟨(p.1, y0), mem_image_of_mem _ hy0, h0⟩,
              ⟨(p.1, y1), mem_image_of_mem _ hy1, h1⟩⟩
          refine ⟨S, mem_filter.mpr ⟨mem_univ _, hline, hspan⟩, ?_⟩
          have hSne : S.Nonempty := ⟨(p.1, y0), mem_image_of_mem _ hy0⟩
          have hspec := fstCoord_spec ha0 hline hSne
          have hfst : fstCoord ha0 S = p.1 :=
            (hspec.2.2 (p.1, y0) (mem_image_of_mem _ hy0)).symm
          have hsupp : suppY S = p.2 := by
            ext y
            constructor
            · intro hy
              obtain ⟨w, hw, rfl⟩ := mem_image.mp hy
              obtain ⟨y', hy', rfl⟩ := mem_image.mp hw
              exact hy'
            · intro hy
              exact mem_image_of_mem _ (mem_image_of_mem _ hy)
          exact Prod.ext hfst hsupp
        · intro S hS
          rw [mem_filter] at hS
          obtain ⟨c, -, -, hall⟩ := hS.2.1
          have hcard : (suppY S).card = S.card := by
            apply card_image_of_injOn
            intro w hw v hv h
            exact Prod.ext (Fin.ext (by rw [hall w hw, hall v hv])) h
          rw [hcard]
    _ = ∑ x ∈ univ.filter (fun x : Fin a => 0 < x.val ∧ x.val < a - 1),
          ∑ Ry ∈ univ.filter (fun Ry : Finset (Fin b) => spanSupp Ry),
            X ^ Ry.card := sum_product' _ _ (fun (_ : Fin a) (Ry : Finset (Fin b)) => (X : Polynomial ℤ) ^ Ry.card)
    _ = ∑ _x ∈ univ.filter (fun x : Fin a => 0 < x.val ∧ x.val < a - 1),
          X ^ 2 * (1 + X) ^ (b - 2) := by
        apply sum_congr rfl
        intro x _
        exact sum_spanSupp_pow hb
    _ = C ((a : ℤ) - 2) * (X ^ 2 * (1 + X) ^ (b - 2)) := by
        rw [sum_const, hcardx, nsmul_eq_mul, ← C_eq_natCast, Nat.cast_sub ha, Nat.cast_ofNat]

/- 横线集（跨横轴）的生成多项式，由转置得到。 -/
open Classical in
lemma genPoly_lineY {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) :
    genPoly (univ.filter (fun S : Finset (Vtx a b) => lineY S ∧ spansX S))
      = C ((b : ℤ) - 2) * (X ^ 2 * (1 + X) ^ (a - 2)) := by
  classical
  rw [← genPoly_lineX hb ha]
  unfold genPoly
  apply sum_bij (fun S _ => S.image (Prod.swap : Vtx a b → Vtx b a))
  · intro S hS
    rw [mem_filter] at hS ⊢
    obtain ⟨hline, hspan⟩ := hS.2
    obtain ⟨c, hc0, hc1, hall⟩ := hline
    refine ⟨mem_univ _, ⟨c, hc0, hc1, fun w hw => ?_⟩, ?_⟩
    · obtain ⟨v, hv, rfl⟩ := mem_image.mp hw
      exact hall v hv
    · obtain ⟨⟨w, hw, h0⟩, ⟨v, hv, h1⟩⟩ := hspan
      exact ⟨⟨Prod.swap w, mem_image_of_mem _ hw, h0⟩,
        ⟨Prod.swap v, mem_image_of_mem _ hv, h1⟩⟩
  · intro S₁ _ S₂ _ h
    have := congrArg (Finset.image (Prod.swap : Vtx b a → Vtx a b)) h
    simp only [image_image] at this
    have hcomp : (Prod.swap : Vtx b a → Vtx a b) ∘ (Prod.swap : Vtx a b → Vtx b a) = id := by
      funext w
      exact Prod.swap_swap w
    rw [hcomp, image_id, image_id] at this
    exact this
  · intro T hT
    rw [mem_filter] at hT
    obtain ⟨hline, hspan⟩ := hT.2
    obtain ⟨c, hc0, hc1, hall⟩ := hline
    refine ⟨T.image (Prod.swap : Vtx b a → Vtx a b), ?_, ?_⟩
    · rw [mem_filter]
      refine ⟨mem_univ _, ⟨c, hc0, hc1, fun w hw => ?_⟩, ?_⟩
      · obtain ⟨v, hv, rfl⟩ := mem_image.mp hw
        exact hall v hv
      · obtain ⟨⟨w, hw, h0⟩, ⟨v, hv, h1⟩⟩ := hspan
        exact ⟨⟨Prod.swap w, mem_image_of_mem _ hw, h0⟩,
          ⟨Prod.swap v, mem_image_of_mem _ hv, h1⟩⟩
    · simp only [image_image]
      have hcomp : (Prod.swap : Vtx a b → Vtx b a) ∘ (Prod.swap : Vtx b a → Vtx a b) = id := by
        funext w
        exact Prod.swap_swap w
      rw [hcomp, image_id]
  · intro S _
    rw [card_image_of_injective _ (by
      intro w v hwv
      exact Prod.ext (congrArg Prod.snd hwv) (congrArg Prod.fst hwv))]

/- 跨至少一轴且两支撑非空。 -/
def Qor {a b : ℕ} (Rx : Finset (Fin a)) (Ry : Finset (Fin b)) : Prop :=
  (spanSupp Rx ∨ spanSupp Ry) ∧ Rx.Nonempty ∧ Ry.Nonempty

/- 两轴都跨越。 -/
def Qand {a b : ℕ} (Rx : Finset (Fin a)) (Ry : Finset (Fin b)) : Prop :=
  spanSupp Rx ∧ spanSupp Ry

/- 式 (1)：分辨集生成多项式。 -/
open Classical in
theorem genPoly_resolving {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (hH : ∀ r s, 1 ≤ r → 1 ≤ s → Hpoly r s =
      genPoly (univ.filter (fun M : Finset (Fin r × Fin s) =>
        noEmpty M ∧ ¬sameCut M ∧ ¬revCut M)))
    (P : Finset (Vtx a b) → Prop)
    (hP : ∀ S, P S ↔ (spansX S ∨ spansY S) ∧ ¬sameDiag S ∧ ¬revDiag S
      ∧ ¬lineCont S) :
    genPoly (univ.filter P) = Rpoly a b := by
  -- 主项：跨至少一轴、无对角障碍
  have hmain : genPoly (univ.filter (fun S : Finset (Vtx a b) =>
        Qor (suppX S) (suppY S)
          ∧ ¬sameDiag S ∧ ¬revDiag S))
      = ∑ r ∈ Icc 1 a, ∑ s ∈ Icc 1 b,
          C ((spanCnt a r * Nat.choose b s +
            Nat.choose a r * spanCnt b s : ℤ) -
            spanCnt a r * spanCnt b s) * Hpoly r s := by
    refine Eq.trans (b := ∑ r ∈ Icc 1 a, ∑ s ∈ Icc 1 b,
        C (((univ.filter (fun p : Finset (Fin a) × Finset (Fin b) =>
          Qor p.1 p.2
            ∧ p.1.card = r ∧ p.2.card = s)).card : ℤ)) * Hpoly r s)
      (genPoly_diag hH Qor (fun Rx Ry h => ⟨h.2.1, h.2.2⟩)) ?_
    apply sum_congr rfl
    intro r hr
    apply sum_congr rfl
    intro s hs
    rw [mem_Icc] at hr hs
    have hset : univ.filter (fun p : Finset (Fin a) × Finset (Fin b) =>
          Qor p.1 p.2
            ∧ p.1.card = r ∧ p.2.card = s)
        = univ.filter (fun p : Finset (Fin a) × Finset (Fin b) =>
            (spanSupp p.1 ∨ spanSupp p.2) ∧ p.1.card = r ∧ p.2.card = s) := by
      ext p
      simp only [mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨⟨hor, -, -⟩, h1, h2⟩
        exact ⟨hor, h1, h2⟩
      · rintro ⟨hor, h1, h2⟩
        exact ⟨⟨hor, card_pos.mp (by omega), card_pos.mp (by omega)⟩, h1, h2⟩
    rw [hset, card_pair_span_or ha hb]
  -- P 族 = 主项族去掉线集
  have hF : univ.filter P
      = univ.filter (fun S : Finset (Vtx a b) =>
          Qor (suppX S) (suppY S)
            ∧ ¬sameDiag S ∧ ¬revDiag S)
        \ univ.filter (fun S : Finset (Vtx a b) =>
            (lineX S ∧ spansY S) ∨ (lineY S ∧ spansX S)) := by
    ext S
    simp only [mem_filter, mem_univ, true_and, mem_sdiff]
    rw [hP S]
    show ((spansX S ∨ spansY S) ∧ ¬sameDiag S ∧ ¬revDiag S ∧ ¬lineCont S) ↔
      (((spanSupp (suppX S) ∨ spanSupp (suppY S))
        ∧ (suppX S).Nonempty ∧ (suppY S).Nonempty)
        ∧ ¬sameDiag S ∧ ¬revDiag S)
        ∧ ¬((lineX S ∧ spansY S) ∨ (lineY S ∧ spansX S))
    rw [← spansX_iff S, ← spansY_iff S]
    have h1 : lineX S → ¬spansX S := not_spansX_of_lineX
    have h2 : lineY S → ¬spansY S := not_spansY_of_lineY
    constructor
    · rintro ⟨hspan, hd, hr, hline⟩
      have hSne : S.Nonempty := by
        cases hspan with
        | inl h =>
          obtain ⟨⟨w, hw, -⟩, -⟩ := h
          exact ⟨w, hw⟩
        | inr h =>
          obtain ⟨⟨w, hw, -⟩, -⟩ := h
          exact ⟨w, hw⟩
      obtain ⟨w, hw⟩ := hSne
      refine ⟨⟨⟨hspan, ⟨w.1, (mem_supp hw).1⟩, ⟨w.2, (mem_supp hw).2⟩⟩,
        hd, hr⟩, ?_⟩
      rintro (⟨hl, -⟩ | ⟨hl, -⟩)
      · exact hline (Or.inl hl)
      · exact hline (Or.inr hl)
    · rintro ⟨⟨⟨hspan, -, -⟩, hd, hr⟩, hL⟩
      refine ⟨hspan, hd, hr, ?_⟩
      rintro (hl | hl)
      · apply hL
        left
        refine ⟨hl, ?_⟩
        cases hspan with
        | inl h => exact absurd h (h1 hl)
        | inr h => exact h
      · apply hL
        right
        refine ⟨hl, ?_⟩
        cases hspan with
        | inl h => exact h
        | inr h => exact absurd h (h2 hl)
  have hLsub : univ.filter (fun S : Finset (Vtx a b) =>
        (lineX S ∧ spansY S) ∨ (lineY S ∧ spansX S))
      ⊆ univ.filter (fun S : Finset (Vtx a b) =>
          Qor (suppX S) (suppY S)
            ∧ ¬sameDiag S ∧ ¬revDiag S) := by
    intro S hS
    rw [mem_filter] at hS ⊢
    cases hS.2 with
    | inl h =>
      obtain ⟨hl, hspan⟩ := h
      obtain ⟨w, hw, -⟩ := hspan.1
      exact ⟨mem_univ _, ⟨⟨Or.inr ((spansY_iff S).mp hspan),
        ⟨w.1, (mem_supp hw).1⟩, ⟨w.2, (mem_supp hw).2⟩⟩,
        not_sameDiag_of_lineX hl, not_revDiag_of_lineX hl⟩⟩
    | inr h =>
      obtain ⟨hl, hspan⟩ := h
      obtain ⟨w, hw, -⟩ := hspan.1
      exact ⟨mem_univ _, ⟨⟨Or.inl ((spansX_iff S).mp hspan),
        ⟨w.1, (mem_supp hw).1⟩, ⟨w.2, (mem_supp hw).2⟩⟩,
        not_sameDiag_of_lineY hl, not_revDiag_of_lineY hl⟩⟩
  have hgenL : genPoly (univ.filter (fun S : Finset (Vtx a b) =>
        (lineX S ∧ spansY S) ∨ (lineY S ∧ spansX S)))
      = C ((a : ℤ) - 2) * (X ^ 2 * (1 + X) ^ (b - 2))
        + C ((b : ℤ) - 2) * (X ^ 2 * (1 + X) ^ (a - 2)) := by
    have hUnion : univ.filter (fun S : Finset (Vtx a b) =>
          (lineX S ∧ spansY S) ∨ (lineY S ∧ spansX S))
        = univ.filter (fun S : Finset (Vtx a b) => lineX S ∧ spansY S)
          ∪ univ.filter (fun S : Finset (Vtx a b) => lineY S ∧ spansX S) := by
      ext S
      simp only [mem_filter, mem_univ, true_and, mem_union]
    have hdisj : Disjoint
        (univ.filter (fun S : Finset (Vtx a b) => lineX S ∧ spansY S))
        (univ.filter (fun S : Finset (Vtx a b) => lineY S ∧ spansX S)) := by
      rw [disjoint_left]
      intro S hS1 hS2
      rw [mem_filter] at hS1 hS2
      exact not_spansY_of_lineY hS2.2.1 hS1.2.2
    have hx := genPoly_lineX ha hb
    have hy := genPoly_lineY ha hb
    rw [hUnion]
    unfold genPoly at hx hy ⊢
    rw [sum_union hdisj, hx, hy]
  rw [hF]
  have hsdiff : genPoly (univ.filter (fun S : Finset (Vtx a b) =>
          Qor (suppX S) (suppY S)
            ∧ ¬sameDiag S ∧ ¬revDiag S)
        \ univ.filter (fun S : Finset (Vtx a b) =>
            (lineX S ∧ spansY S) ∨ (lineY S ∧ spansX S)))
      = genPoly (univ.filter (fun S : Finset (Vtx a b) =>
          Qor (suppX S) (suppY S)
            ∧ ¬sameDiag S ∧ ¬revDiag S))
        - genPoly (univ.filter (fun S : Finset (Vtx a b) =>
            (lineX S ∧ spansY S) ∨ (lineY S ∧ spansX S))) := by
    unfold genPoly
    have hsplit : (∑ S ∈ univ.filter (fun S : Finset (Vtx a b) =>
            Qor (suppX S) (suppY S)
              ∧ ¬sameDiag S ∧ ¬revDiag S), (X : Polynomial ℤ) ^ S.card)
        = (∑ S ∈ univ.filter (fun S : Finset (Vtx a b) =>
              Qor (suppX S) (suppY S)
                ∧ ¬sameDiag S ∧ ¬revDiag S)
            \ univ.filter (fun S : Finset (Vtx a b) =>
                (lineX S ∧ spansY S) ∨ (lineY S ∧ spansX S)), (X : Polynomial ℤ) ^ S.card)
          + ∑ S ∈ univ.filter (fun S : Finset (Vtx a b) =>
              (lineX S ∧ spansY S) ∨ (lineY S ∧ spansX S)), (X : Polynomial ℤ) ^ S.card := by
      conv_lhs => rw [← sdiff_union_of_subset hLsub]
      rw [sum_union sdiff_disjoint]
    rw [hsplit, add_sub_cancel_right]
  rw [hsdiff, hmain, hgenL]
  unfold Rpoly
  rw [sub_sub]

/- 式 (2)：混合分辨集生成多项式。 -/
open Classical in
theorem genPoly_mixed {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (hH : ∀ r s, 1 ≤ r → 1 ≤ s → Hpoly r s =
      genPoly (univ.filter (fun M : Finset (Fin r × Fin s) =>
        noEmpty M ∧ ¬sameCut M ∧ ¬revCut M)))
    (P : Finset (Vtx a b) → Prop)
    (hP : ∀ S, P S ↔ (spansX S ∧ spansY S) ∧ ¬sameDiag S ∧ ¬revDiag S) :
    genPoly (univ.filter P) = Rmpoly a b := by
  have hF : univ.filter P
      = univ.filter (fun S : Finset (Vtx a b) =>
          Qand (suppX S) (suppY S)
            ∧ ¬sameDiag S ∧ ¬revDiag S) := by
    ext S
    simp only [mem_filter, mem_univ, true_and]
    rw [hP S]
    show ((spansX S ∧ spansY S) ∧ ¬sameDiag S ∧ ¬revDiag S) ↔
      (spanSupp (suppX S) ∧ spanSupp (suppY S)) ∧ ¬sameDiag S ∧ ¬revDiag S
    rw [← spansX_iff S, ← spansY_iff S]
  rw [hF]
  refine Eq.trans (b := ∑ r ∈ Icc 1 a, ∑ s ∈ Icc 1 b,
      C (((univ.filter (fun p : Finset (Fin a) × Finset (Fin b) =>
        Qand p.1 p.2 ∧ p.1.card = r ∧ p.2.card = s)).card : ℤ))
        * Hpoly r s)
    (genPoly_diag hH Qand (by
      intro Rx Ry h
      obtain ⟨⟨⟨x, hx, -⟩, -⟩, ⟨⟨y, hy, -⟩, -⟩⟩ := h
      exact ⟨⟨x, hx⟩, ⟨y, hy⟩⟩)) ?_
  unfold Rmpoly
  apply sum_congr rfl
  intro r _
  apply sum_congr rfl
  intro s _
  have hcard : (univ.filter (fun p : Finset (Fin a) × Finset (Fin b) =>
        Qand p.1 p.2 ∧ p.1.card = r ∧ p.2.card = s)).card
      = spanCnt a r * spanCnt b s := by
    rw [← card_pair_span_span ha hb]
    apply Finset.card_bij' (fun p _ => p) (fun p _ => p)
    · intro p hp
      rw [mem_filter] at hp ⊢
      exact ⟨hp.1, by simpa [Qand] using hp.2⟩
    · intro p hp
      rw [mem_filter] at hp ⊢
      exact ⟨hp.1, by simpa [Qand] using hp.2⟩
    · intro p _; rfl
    · intro p _; rfl
  rw [hcard]
  simp only [Nat.cast_mul]

end Gpd
