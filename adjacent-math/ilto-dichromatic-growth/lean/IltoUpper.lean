/-
ILTO 上界：取 G₀ 的最优二染色，与零步历史的 key 类
κ(p,q,e)=(p+q,(p+q)·p,e) 组合。同一 key 类内零步点积为常数 c；
初始顶点块按原拓扑秩（c=1 时反序）排列，块内历史按
「共同前缀奇偶决定分支先后」的字典序排列，得到无环色类。
key 类计数与点积常数用已有的 `KeyClasses`。
-/
import IltoDefs
import KeyClasses
import Mathlib.Data.Fintype.Sum
import Mathlib.Algebra.BigOperators.Fin

namespace Ilto

/-- 二进制字典序权重和的上界。 -/
theorem sum_digit_weight_le {t : ℕ} (d : Fin t → ℕ) (hd : ∀ i, d i ≤ 1) :
    ∑ i, d i * 2 ^ (t - 1 - i.val) ≤ 2 ^ t - 1 := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Fin.sum_univ_succ]
    have htail : ∑ i : Fin t, d i.succ * 2 ^ (t - 1 - i.val) ≤ 2 ^ t - 1 :=
      ih (fun i => d i.succ) (fun i => hd i.succ)
    have h0 : d 0 ≤ 1 := hd 0
    have hpow : 0 < 2 ^ t := pow_pos (by norm_num) t
    have hsum : (∑ i : Fin t, d i.succ * 2 ^ (t + 1 - 1 - i.succ.val))
        = ∑ i : Fin t, d i.succ * 2 ^ (t - 1 - i.val) := by
      apply Finset.sum_congr rfl
      intro i _
      have hexp : t + 1 - 1 - i.succ.val = t - 1 - i.val := by
        simp [Fin.succ]
        omega
      rw [hexp]
    have hexp0 : t + 1 - 1 - (0 : Fin (t + 1)).val = t := by simp
    rw [hsum, hexp0]
    have : d 0 * 2 ^ t ≤ 2 ^ t := by
      calc d 0 * 2 ^ t ≤ 1 * 2 ^ t := Nat.mul_le_mul_right _ h0
      _ = 2 ^ t := one_mul _
    omega

/-- 字典序：首次分歧处数字小者权重和更小。 -/
theorem sum_digit_weight_lt {t : ℕ} (d e : Fin t → ℕ)
    (hd : ∀ i, d i ≤ 1) (he : ∀ i, e i ≤ 1)
    (i : Fin t) (hpre : ∀ j, j < i → d j = e j) (hlt : d i < e i) :
    ∑ j, d j * 2 ^ (t - 1 - j.val) < ∑ j, e j * 2 ^ (t - 1 - j.val) := by
  induction t with
  | zero => exact absurd i.isLt (by simp)
  | succ t ih =>
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    have htail_d := sum_digit_weight_le (fun j : Fin t => d j.succ)
      (fun j => hd j.succ)
    have htail_e := sum_digit_weight_le (fun j : Fin t => e j.succ)
      (fun j => he j.succ)
    have hconv : ∀ f : Fin (t + 1) → ℕ,
        (∑ j : Fin t, f j.succ * 2 ^ (t + 1 - 1 - j.succ.val))
          = ∑ j : Fin t, f j.succ * 2 ^ (t - 1 - j.val) := by
      intro f
      apply Finset.sum_congr rfl
      intro j _
      have hexp : t + 1 - 1 - j.succ.val = t - 1 - j.val := by
        simp [Fin.succ]
        omega
      rw [hexp]
    rw [hconv d, hconv e]
    have hexp0 : t + 1 - 1 - (0 : Fin (t + 1)).val = t := by simp
    rw [hexp0]
    by_cases hi : i = 0
    · subst hi
      have hd0le := hd 0
      have he0le := he 0
      have hpow : 0 < 2 ^ t := pow_pos (by norm_num) t
      have hd0 : d 0 = 0 := by omega
      have he0 : e 0 = 1 := by omega
      rw [hd0, he0]
      simp
      omega
    · obtain ⟨i', rfl⟩ : ∃ i' : Fin t, i = i'.succ := by
        refine ⟨i.pred hi, ?_⟩
        simp [Fin.succ_pred]
      have h0 : d 0 = e 0 := hpre 0 (by simp [Fin.succ_pos])
      have hlt' : d i'.succ < e i'.succ := hlt
      have hpre' : ∀ j : Fin t, j < i' → d j.succ = e j.succ := by
        intro j hj
        exact hpre j.succ (by
          simp only [Fin.succ_lt_succ_iff]
          exact hj)
      have := ih (fun j => d j.succ) (fun j => e j.succ)
        (fun j => hd j.succ) (fun j => he j.succ) i' hpre' hlt'
      rw [h0]
      omega

section Upper

variable {t : ℕ} (s : Fin t → Bool) (G : OGraph)

/-- 首次分歧前的零步前缀奇偶。 -/
def prefZ (b : Fin t → Bool) (i : Fin t) : ZMod 2 :=
  ∑ j ∈ (zeroSet s).filter (fun j => j < i), (if b j then 1 else 0)

/-- 点积分解：首次分歧处贡献为零，之前贡献为前缀奇偶，之后为 revZ。 -/
theorem dotZ_eq_pref_add_rev {b c : Fin t → Bool} {i : Fin t}
    (hpre : ∀ j, j < i → b j = c j) (hne : b i ≠ c i) :
    dotZ s b c = prefZ s b i + revZ s b c i := by
  unfold dotZ prefZ revZ
  have hsplit : ∀ f : Fin t → ZMod 2,
      ∑ j ∈ zeroSet s, f j
        = (∑ j ∈ (zeroSet s).filter (fun j => j < i), f j)
          + (∑ j ∈ (zeroSet s).filter (fun j => i < j), f j)
          + (if i ∈ zeroSet s then f i else 0) := by
    intro f
    have h1 := Finset.sum_filter_add_sum_filter_not (zeroSet s)
      (fun j => j < i) f
    have h2 := Finset.sum_filter_add_sum_filter_not
      ((zeroSet s).filter (fun j => ¬ j < i)) (fun j => i < j) f
    have hfilter : ((zeroSet s).filter (fun j => ¬ j < i)).filter
        (fun j => i < j) = (zeroSet s).filter (fun j => i < j) := by
      ext j
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨⟨hj, -⟩, hlt⟩; exact ⟨hj, hlt⟩
      · rintro ⟨hj, hlt⟩; exact ⟨⟨hj, by omega⟩, hlt⟩
    have hrest : ((zeroSet s).filter (fun j => ¬ j < i)).filter
        (fun j => ¬ i < j)
        = if i ∈ zeroSet s then {i} else ∅ := by
      ext j
      simp only [Finset.mem_filter, not_lt]
      by_cases hi : i ∈ zeroSet s
      · rw [if_pos hi]
        simp only [Finset.mem_singleton]
        constructor
        · rintro ⟨⟨hj, h1⟩, h2⟩
          omega
        · intro h; subst h; exact ⟨⟨hi, le_rfl⟩, le_rfl⟩
      · rw [if_neg hi]
        simp only [Finset.notMem_empty, iff_false]
        rintro ⟨⟨hj, h1⟩, h2⟩
        have : j = i := by omega
        subst this
        exact hi hj
    rw [hfilter, hrest] at h2
    by_cases hi : i ∈ zeroSet s
    · rw [if_pos hi] at h2 ⊢
      rw [Finset.sum_singleton] at h2
      rw [← h1, ← h2]
      ac_rfl
    · rw [if_neg hi] at h2 ⊢
      rw [Finset.sum_empty] at h2
      rw [← h1, ← h2]
      ac_rfl
  rw [hsplit]
  have hterm : (if b i ∧ c i then (1 : ZMod 2) else 0) = 0 := by
    cases hbi : b i <;> cases hci : c i <;> simp_all
  have hif0 : (if i ∈ zeroSet s then (0 : ZMod 2) else 0) = 0 := by
    split <;> rfl
  rw [hterm, hif0, add_zero]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  simp only [Finset.mem_filter] at hj
  rw [← hpre j hj.2]
  cases b j <;> simp

/-- 块内历史字典序的数字：与「优先分支」相同记 0，否则记 1。
优先分支由 c + 前缀奇偶决定（原文的共同前缀排序）。 -/
def digitHist (cbit : ZMod 2) (b : Fin t → Bool) (i : Fin t) : ℕ :=
  if b i = (if cbit + prefZ s b i = 0 then true else false) then 0 else 1

theorem digitHist_le (cbit : ZMod 2) (b : Fin t → Bool) (i : Fin t) :
    digitHist s cbit b i ≤ 1 := by
  unfold digitHist
  split_ifs <;> omega

/-- 块内历史的字典序秩。 -/
def histOrder (cbit : ZMod 2) (b : Fin t → Bool) : ℕ :=
  ∑ i, digitHist s cbit b i * 2 ^ (t - 1 - i.val)

theorem histOrder_lt_pow (cbit : ZMod 2) (b : Fin t → Bool) :
    histOrder s cbit b < 2 ^ t := by
  unfold histOrder
  refine lt_of_le_of_lt (sum_digit_weight_le _ (digitHist_le s cbit b)) ?_
  have h : 0 < 2 ^ t := pow_pos (by norm_num) t
  omega

theorem prefZ_eq_of_pre {b c : Fin t → Bool} {i : Fin t}
    (hpre : ∀ j, j < i → b j = c j) {j : Fin t} (hj : j ≤ i) :
    prefZ s b j = prefZ s c j := by
  unfold prefZ
  apply Finset.sum_congr rfl
  intro l hl
  simp only [Finset.mem_filter] at hl
  rw [hpre l (lt_of_lt_of_le hl.2 hj)]

section KeyExtract

variable {k r : ℕ}
  (φ : {i // i ∈ zeroSet s} ≃ Fin k ⊕ Fin k ⊕ Fin r)

/-- 把零步历史按固定配对拆成 (p, q, e) 后取 key。 -/
def keyOf (b : Fin t → Bool) : IltoKey.Vec k × ZMod 2 × IltoKey.Vec r :=
  IltoKey.key k r
    ((fun i => if b (φ.symm (Sum.inl i)).1 then 1 else 0),
     (fun i => if b (φ.symm (Sum.inr (Sum.inl i))).1 then 1 else 0),
     (fun i => if b (φ.symm (Sum.inr (Sum.inr i))).1 then 1 else 0))

/-- key 的点积常数值 c = d·d + e·e。 -/
def cval (kv : IltoKey.Vec k × ZMod 2 × IltoKey.Vec r) : ZMod 2 :=
  IltoKey.dot kv.1 kv.1 + IltoKey.dot kv.2.2 kv.2.2

theorem dotZ_eq_concatDot (b c : Fin t → Bool) :
    dotZ s b c = IltoKey.concatDot
      ((fun i => if b (φ.symm (Sum.inl i)).1 then 1 else 0),
       (fun i => if b (φ.symm (Sum.inr (Sum.inl i))).1 then 1 else 0),
       (fun i => if b (φ.symm (Sum.inr (Sum.inr i))).1 then 1 else 0))
      ((fun i => if c (φ.symm (Sum.inl i)).1 then 1 else 0),
       (fun i => if c (φ.symm (Sum.inr (Sum.inl i))).1 then 1 else 0),
       (fun i => if c (φ.symm (Sum.inr (Sum.inr i))).1 then 1 else 0)) := by
  unfold dotZ IltoKey.concatDot IltoKey.dot
  rw [← Finset.sum_attach (zeroSet s)
    (fun i => if b i ∧ c i then (1 : ZMod 2) else 0),
    Finset.attach_eq_univ]
  rw [Fintype.sum_equiv φ (fun x => if b x.1 ∧ c x.1 then (1 : ZMod 2) else 0)
    (fun y => if b (φ.symm y).1 ∧ c (φ.symm y).1 then (1 : ZMod 2) else 0)
    (fun x => by simp)]
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, ← add_assoc]
  have hterm : ∀ i : Fin t,
      (if b i ∧ c i then (1 : ZMod 2) else 0)
        = (if b i then 1 else 0) * (if c i then 1 else 0) := by
    intro i
    cases b i <;> cases c i <;> simp
  congr 1
  · congr 1
    · exact Finset.sum_congr rfl fun i _ => hterm _
    · exact Finset.sum_congr rfl fun i _ => hterm _
  · exact Finset.sum_congr rfl fun i _ => hterm _

/-- 同一 key 类内零步点积为常数 cval。 -/
theorem dotZ_eq_cval_of_keyOf_eq {b c : Fin t → Bool}
    (h : keyOf s φ b = keyOf s φ c) :
    dotZ s b c = cval (keyOf s φ b) := by
  rw [dotZ_eq_concatDot s φ b c]
  unfold keyOf at h
  unfold keyOf cval
  exact IltoKey.concatDot_eq_of_key_eq h

end KeyExtract


/-- 上界：vecχ(G_t) ≤ 2^r (2^{k+1} - 1) vecχ(G₀)，
其中 z 为 0 步个数，k = ⌊z/2⌋，r = z - 2k。 -/
theorem dichromatic_ilto_le :
    dichromatic (iltoGraph s G)
      ≤ 2 ^ ((zeroSet s).card - 2 * ((zeroSet s).card / 2))
        * (2 ^ ((zeroSet s).card / 2 + 1) - 1) * dichromatic G := by
  set z := (zeroSet s).card with hzdef
  set k := z / 2 with hkdef
  set r := z - 2 * k with hrdef
  have hz : z = 2 * k + r := by omega
  obtain ⟨c0, hc0⟩ := exists_dicoloring_dichromatic G
  -- 零步坐标的固定配对拆分
  have hcard : Fintype.card {i // i ∈ zeroSet s}
      = Fintype.card (Fin k ⊕ Fin k ⊕ Fin r) := by
    simp [Fintype.card_subtype, hz]
    omega
  set φ := Fintype.equivOfCardEq hcard with hφdef
  set B := 2 ^ r * (2 ^ (k + 1) - 1) with hBdef
  -- key 类编码进 Fin B
  have hScard : (Finset.univ.image (keyOf s φ)).card ≤ B := by
    refine le_trans (Finset.card_le_card ?_) (IltoKey.card_image_key_le k r)
    intro kv hkv
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at hkv ⊢
    obtain ⟨b, rfl⟩ := hkv
    exact ⟨_, rfl⟩
  set codeEquiv : {x // x ∈ Finset.univ.image (keyOf s φ)}
      ≃ Fin (Finset.univ.image (keyOf s φ)).card :=
    Fintype.equivOfCardEq (by simp [Fintype.card_subtype]) with hcodeEquiv
  set code : (Fin t → Bool) → Fin B := fun b =>
    Fin.castLE hScard (codeEquiv ⟨keyOf s φ b, by
      simp [Finset.mem_image]⟩) with hcode
  have hcode_inj : ∀ {b c}, code b = code c → keyOf s φ b = keyOf s φ c := by
    intro b c h
    have h1 : codeEquiv ⟨keyOf s φ b, by simp [Finset.mem_image]⟩
        = codeEquiv ⟨keyOf s φ c, by simp [Finset.mem_image]⟩ :=
      Fin.castLE_injective hScard h
    have h2 := codeEquiv.injective h1
    exact congrArg Subtype.val h2
  -- 初始颜色的拓扑秩
  set R : Fin (dichromatic G) → G.V → ℕ :=
    fun col0 => Classical.choose (hc0 col0) with hRdef
  have hR : ∀ col0 u v, c0 u = col0 → c0 v = col0 → G.Adj u v →
      R col0 u < R col0 v :=
    fun col0 => Classical.choose_spec (hc0 col0)
  set color : (iltoGraph s G).V → Fin (dichromatic G * B) :=
    fun x => finProdFinEquiv (c0 x.1, code x.2) with hcolor
  refine le_trans (dichromatic_le (c := color) ?_) (le_of_eq (Nat.mul_comm _ _))
  intro col
  by_cases hcol : ∃ x, color x = col
  · obtain ⟨⟨v0, b0⟩, rfl⟩ := hcol
    set col0 := c0 v0 with hcol0
    set kv := keyOf s φ b0 with hkv
    set cbit := cval kv with hcbit
    -- 该色类的秩：块序 * 2^t + 块内字典序
    refine ⟨fun x =>
      (if cbit = 0 then R col0 x.1
       else Finset.univ.sup (R col0) - R col0 x.1) * 2 ^ t
        + histOrder s cbit x.2, ?_⟩
    rintro ⟨u, b⟩ ⟨v, c⟩ hx hy hadj
    have hpairx : (c0 u, code b) = (c0 v0, code b0) :=
      finProdFinEquiv.injective hx
    have hpairy : (c0 v, code c) = (c0 v0, code b0) :=
      finProdFinEquiv.injective hy
    have hc0u : c0 u = col0 := congrArg Prod.fst hpairx
    have hc0v : c0 v = col0 := congrArg Prod.fst hpairy
    have hkeyb : keyOf s φ b = kv :=
      hcode_inj (congrArg Prod.snd hpairx)
    have hkeyc : keyOf s φ c = kv :=
      hcode_inj (congrArg Prod.snd hpairy)
    have hdot : dotZ s b c = cbit := by
      rw [dotZ_eq_cval_of_keyOf_eq s φ (hkeyb.trans hkeyc.symm), hkeyb]
    by_cases huv : u = v
    · subst huv
      rw [iltoAdj_same] at hadj
      obtain ⟨i, hpre, hne, hiff⟩ := hadj
      have hhist : histOrder s cbit b < histOrder s cbit c := by
        unfold histOrder
        refine sum_digit_weight_lt _ _ (digitHist_le s cbit b)
          (digitHist_le s cbit c) i ?_ ?_
        · intro j hj
          unfold digitHist
          rw [prefZ_eq_of_pre s hpre hj.le, hpre j hj]
        · -- 首次分歧处 b 的数字为 0、c 的数字为 1
          have hpref : prefZ s b i = prefZ s c i :=
            prefZ_eq_of_pre s hpre le_rfl
          have hrev : cbit + prefZ s b i = revZ s b c i := by
            have h1 : cbit = prefZ s b i + revZ s b c i := by
              rw [← hdot]
              exact dotZ_eq_pref_add_rev s hpre hne
            rw [h1]
            have h2 : prefZ s b i + prefZ s b i = 0 :=
              CharTwo.add_self_eq_zero _
            calc prefZ s b i + revZ s b c i + prefZ s b i
                = (prefZ s b i + prefZ s b i) + revZ s b c i := by ac_rfl
              _ = revZ s b c i := by rw [h2, zero_add]
          have hdigitb : digitHist s cbit b i = 0 := by
            unfold digitHist
            rw [hrev]
            by_cases hr : revZ s b c i = 0
            · rw [if_pos hr, if_pos (hiff.mpr hr)]
            · have hb : b i = false := by
                cases hbi : b i with
                | true => exact absurd (hiff.mp hbi) hr
                | false => rfl
              rw [if_neg hr, if_pos hb]
          have hdigitc : digitHist s cbit c i = 1 := by
            unfold digitHist
            rw [← hpref, hrev]
            by_cases hr : revZ s b c i = 0
            · have hb : b i = true := hiff.mpr hr
              have hc : c i = false := by
                cases hci : c i with
                | true => exact absurd (hb.trans hci.symm) hne
                | false => rfl
              rw [if_pos hr, if_neg (by simp [hc])]
            · have hb : b i = false := by
                cases hbi : b i with
                | true => exact absurd (hiff.mp hbi) hr
                | false => rfl
              have hc : c i = true := by
                cases hci : c i with
                | true => rfl
                | false => exact absurd (hb.trans hci.symm) hne
              rw [if_neg hr, if_neg (by simp [hc])]
          rw [hdigitb, hdigitc]
          omega
      exact Nat.add_lt_add_left hhist _
    · rw [iltoAdj_diff s G huv] at hadj
      have hblock : (if cbit = 0 then R col0 u
            else Finset.univ.sup (R col0) - R col0 u)
          < (if cbit = 0 then R col0 v
            else Finset.univ.sup (R col0) - R col0 v) := by
        rcases hadj with ⟨hadj0, hd⟩ | ⟨hadj0, hd⟩
        · have hcbit0 : cbit = 0 := by rw [← hdot]; exact hd
          rw [if_pos hcbit0, if_pos hcbit0]
          exact hR col0 u v hc0u hc0v hadj0
        · have hcbit1 : cbit = 1 := by rw [← hdot]; exact hd
          have hcbit0 : cbit ≠ 0 := by rw [hcbit1]; exact one_ne_zero
          rw [if_neg hcbit0, if_neg hcbit0]
          have hlt : R col0 v < R col0 u := hR col0 v u hc0v hc0u hadj0
          have hsupu : R col0 u ≤ Finset.univ.sup (R col0) :=
            Finset.le_sup (Finset.mem_univ u)
          have hsupv : R col0 v ≤ Finset.univ.sup (R col0) :=
            Finset.le_sup (Finset.mem_univ v)
          omega
      have hhist : histOrder s cbit b < 2 ^ t := histOrder_lt_pow s cbit b
      have hmul : ((if cbit = 0 then R col0 u
            else Finset.univ.sup (R col0) - R col0 u) + 1) * 2 ^ t
          ≤ (if cbit = 0 then R col0 v
            else Finset.univ.sup (R col0) - R col0 v) * 2 ^ t :=
        Nat.mul_le_mul_right _ hblock
      have hpow : 0 < 2 ^ t := pow_pos (by norm_num) t
      have hexpand : ((if cbit = 0 then R col0 u
            else Finset.univ.sup (R col0) - R col0 u) + 1) * 2 ^ t
          = (if cbit = 0 then R col0 u
            else Finset.univ.sup (R col0) - R col0 u) * 2 ^ t + 2 ^ t := by
        ring
      dsimp only
      omega
  · refine ⟨fun _ => 0, ?_⟩
    intro x _ hx _ _
    exact absurd ⟨x, hx⟩ hcol


end Upper

end Ilto
