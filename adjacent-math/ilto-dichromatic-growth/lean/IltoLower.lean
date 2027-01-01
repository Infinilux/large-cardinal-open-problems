/-
ILTO 下界：限制在「1 步处取 0」的历史与单个初始顶点上，得到
z 步全零 tournament。其弧符号矩阵 M 满足 M·Mᵀ=(2^z-1)I
（与 Hadamard 矩阵 H 反对易，归纳证明），故无环色类大小 m 满足
m²≤3·2^z-2，颜色数至少 ⌈2^z/√(3·2^z-2)⌉。
-/
import IltoDefs
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.LinearCombination

namespace Ilto

section Lower

variable {t : ℕ} (s : Fin t → Bool)

/-- 1 步处取 0 的历史（下界限制子图顶点）。 -/
abbrev RestHist : Type :=
  {b : Fin t → Bool // ∀ i, s i = true → b i = false}

instance : Fintype (RestHist s) := Subtype.fintype _
instance : DecidableEq (RestHist s) := fun a b =>
  decidable_of_iff (a.1 = b.1) ⟨Subtype.ext, congrArg Subtype.val⟩

theorem card_restHist : Fintype.card (RestHist s) = 2 ^ (zeroSet s).card := by
  let e : RestHist s ≃ ({i // i ∈ zeroSet s} → Bool) :=
    { toFun := fun b i => b.1 i.1
      invFun := fun f => ⟨fun i => if h : i ∈ zeroSet s then f ⟨i, h⟩ else false, by
        intro i hi
        have hnot : i ∉ zeroSet s := by
          rw [mem_zeroSet]
          simp [hi]
        dsimp only
        rw [dif_neg hnot]⟩
      left_inv := by
        intro b
        apply Subtype.ext
        funext i
        dsimp only
        by_cases hi : i ∈ zeroSet s
        · rw [dif_pos hi]
        · rw [dif_neg hi]
          have hsi : s i = true := by
            cases h : s i with
            | true => rfl
            | false => exact absurd (by rw [mem_zeroSet]; exact h) hi
          exact (b.2 i hsi).symm
      right_inv := by
        intro f
        funext ⟨i, hi⟩
        dsimp only
        rw [dif_pos hi] }
  rw [Fintype.card_congr e, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_subtype]
  simp

/-- 弧符号 ε(b,c)：b→c 记 1，c→b 记 -1，b=c 记 0。 -/
def sgnHist (b c : Fin t → Bool) : ℤ :=
  if b = c then 0 else if ArcHist s b c then 1 else -1

theorem sgnHist_self (b : Fin t → Bool) : sgnHist s b b = 0 := by
  simp [sgnHist]

theorem sgnHist_antisymm (b c : Fin t → Bool) :
    sgnHist s b c = -sgnHist s c b := by
  by_cases h : b = c
  · subst h; simp [sgnHist]
  · have h' : c ≠ b := fun hh => h hh.symm
    unfold sgnHist
    rw [if_neg h, if_neg h']
    rcases arcHist_total s h with har | har
    · rw [if_pos har, if_neg (arcHist_asymm s har)]
      norm_num
    · rw [if_neg (arcHist_asymm s har), if_pos har]

theorem sgnHist_sq {b c : Fin t → Bool} (h : b ≠ c) :
    sgnHist s b c * sgnHist s b c = 1 := by
  unfold sgnHist
  rw [if_neg h]
  split <;> norm_num

/-- Hadamard 符号 H(b,c)=(-1)^{dotZ(b,c)}。 -/
def hadamard (b c : Fin t → Bool) : ℤ :=
  if dotZ s b c = 0 then 1 else -1

theorem hadamard_symm (b c : Fin t → Bool) :
    hadamard s b c = hadamard s c b := by
  unfold hadamard
  rw [dotZ_comm]

theorem hadamard_sq (b c : Fin t → Bool) :
    hadamard s b c * hadamard s b c = 1 := by
  unfold hadamard
  split <;> norm_num

/-- 点积对异或的线性：dotZ(u⊕v,w)=dotZ(u,w)+dotZ(v,w)。 -/
theorem dotZ_xor (u v w : Fin t → Bool) :
    dotZ s (fun i => xor (u i) (v i)) w = dotZ s u w + dotZ s v w := by
  unfold dotZ
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  cases hu : u i <;> cases hv : v i <;> cases hw : w i <;>
    simp only [hu, hv, hw] <;> decide

theorem hadamard_mul (u v w : Fin t → Bool) :
    hadamard s u w * hadamard s v w
      = hadamard s (fun i => xor (u i) (v i)) w := by
  unfold hadamard
  rw [dotZ_xor]
  rcases zmod2_eq_zero_or_one (dotZ s u w) with hu | hu <;>
    rcases zmod2_eq_zero_or_one (dotZ s v w) with hv | hv <;>
    simp only [hu, hv, ↓reduceIte] <;> decide

/-- 翻转一位后点积奇偶翻转（该位为 0 步且 a 在该位为 1）。 -/
theorem dotZ_update_flip {a w : Fin t → Bool} {i : Fin t}
    (hi : i ∈ zeroSet s) (ha : a i = true) :
    dotZ s a (Function.update w i (!w i)) = dotZ s a w + 1 := by
  unfold dotZ
  have hsplit : ∀ f : Fin t → ZMod 2,
      ∑ j ∈ zeroSet s, f j = f i + ∑ j ∈ (zeroSet s).erase i, f j :=
    fun f => (Finset.add_sum_erase _ f hi).symm
  rw [hsplit, hsplit]
  have herase : (∑ j ∈ (zeroSet s).erase i,
        (if a j ∧ Function.update w i (!w i) j then (1 : ZMod 2) else 0))
      = ∑ j ∈ (zeroSet s).erase i, (if a j ∧ w j then (1 : ZMod 2) else 0) := by
    apply Finset.sum_congr rfl
    intro j hj
    have hji : j ≠ i := by
      have := Finset.mem_erase.mp hj
      exact this.1
    rw [Function.update_of_ne hji]
  rw [herase]
  have hterm : (if a i ∧ Function.update w i (!w i) i then (1 : ZMod 2) else 0)
      = (if a i ∧ w i then (1 : ZMod 2) else 0) + 1 := by
    rw [Function.update_self]
    cases hwi : w i <;>
      simp only [ha, hwi, Bool.not_true, Bool.not_false, and_true,
        true_and, ↓reduceIte] <;> decide
  rw [hterm]
  ac_rfl

/-- Hadamard 字符和：a=0 时为 2^z，否则为 0。 -/
theorem sum_hadamard (a : RestHist s) :
    ∑ w : RestHist s, hadamard s a.1 w.1
      = if (∀ i, a.1 i = false) then 2 ^ (zeroSet s).card else 0 := by
  by_cases ha : ∀ i, a.1 i = false
  · rw [if_pos ha]
    have hterm : ∀ w : RestHist s, hadamard s a.1 w.1 = 1 := by
      intro w
      unfold hadamard dotZ
      rw [if_pos]
      apply Finset.sum_eq_zero
      intro i _
      rw [ha i]
      simp
    rw [Finset.sum_congr rfl (fun w _ => hterm w), Finset.sum_const,
      Finset.card_univ, card_restHist]
    simp
  · rw [if_neg ha]
    push_neg at ha
    obtain ⟨i, hi⟩ := ha
    have hai : a.1 i = true := by cases h : a.1 i with
      | true => rfl
      | false => exact absurd h hi
    have hsi : s i = false := by
      cases h : s i with
      | false => rfl
      | true => rw [a.2 i h] at hai; exact absurd hai (by simp)
    have hiZ : i ∈ zeroSet s := by rw [mem_zeroSet]; exact hsi
    -- 翻转第 i 位的对合
    set flip : RestHist s → RestHist s := fun w =>
      ⟨Function.update w.1 i (!w.1 i), by
        intro j hj
        by_cases hji : j = i
        · subst hji; rw [hsi] at hj; exact absurd hj (by simp)
        · rw [Function.update_of_ne hji]
          exact w.2 j hj⟩ with hflip
    apply Finset.sum_ninvolution flip
    · intro w
      have hdot : dotZ s a.1 (flip w).1 = dotZ s a.1 w.1 + 1 :=
        dotZ_update_flip s hiZ hai
      unfold hadamard
      rw [hdot]
      rcases zmod2_eq_zero_or_one (dotZ s a.1 w.1) with h | h <;>
        simp only [h, ↓reduceIte] <;> decide
    · intro w _ hEq
      have hval := congrArg (fun x : RestHist s => x.1 i) hEq
      simp [hflip] at hval
    · intro w
      exact Finset.mem_univ _
    · intro w
      apply Subtype.ext
      funext j
      by_cases hji : j = i
      · subst hji
        simp [hflip]
      · simp [hflip, Function.update_of_ne hji]

/-- Hadamard 行正交。 -/
theorem sum_hadamard_mul (u v : RestHist s) :
    ∑ w : RestHist s, hadamard s u.1 w.1 * hadamard s v.1 w.1
      = if u = v then 2 ^ (zeroSet s).card else 0 := by
  have hterm : ∀ w : RestHist s,
      hadamard s u.1 w.1 * hadamard s v.1 w.1
        = hadamard s (fun i => xor (u.1 i) (v.1 i)) w.1 :=
    fun w => hadamard_mul s u.1 v.1 w.1
  rw [Finset.sum_congr rfl (fun w _ => hterm w)]
  set a : RestHist s := ⟨fun i => xor (u.1 i) (v.1 i), by
    intro i hi
    dsimp only
    rw [u.2 i hi, v.2 i hi]
    rfl⟩ with ha
  have hsum := sum_hadamard s a
  by_cases huv : u = v
  · subst huv
    rw [if_pos rfl]
    have ha0 : ∀ i, a.1 i = false := by
      intro i
      simp [ha]
    rw [if_pos ha0] at hsum
    exact hsum
  · rw [if_neg huv]
    have ha0 : ¬ (∀ i, a.1 i = false) := by
      intro hall
      apply huv
      apply Subtype.ext
      funext i
      have h := hall i
      simp only [ha] at h
      cases hui : u.1 i <;> cases hvi : v.1 i <;> simp_all
    rw [if_neg ha0] at hsum
    exact hsum

section Cons

variable {t : ℕ} (s' : Fin t → Bool)

theorem zeroSet_cons_false :
    zeroSet (Fin.cons false s') = insert 0 ((zeroSet s').image Fin.succ) := by
  ext i
  refine Fin.cases ?_ ?_ i
  · simp [zeroSet]
  · intro j
    simp [zeroSet, Fin.succ_inj]

theorem zeroSet_cons_true :
    zeroSet (Fin.cons true s') = (zeroSet s').image Fin.succ := by
  ext i
  refine Fin.cases ?_ ?_ i
  · simp [zeroSet]
  · intro j
    simp [zeroSet, Fin.succ_inj]

theorem card_zeroSet_cons (a : Bool) :
    (zeroSet (Fin.cons a s')).card
      = (if a = false then 1 else 0) + (zeroSet s').card := by
  cases a with
  | false =>
    rw [zeroSet_cons_false, Finset.card_insert_of_notMem, Finset.card_image_of_injective _ (Fin.succ_injective t)]
    · simp only [↓reduceIte]
      omega
    · simp
  | true =>
    rw [zeroSet_cons_true, Finset.card_image_of_injective _ (Fin.succ_injective t)]
    simp

theorem dotZ_cons (a α β : Bool) (x y : Fin t → Bool) :
    dotZ (Fin.cons a s') (Fin.cons α x) (Fin.cons β y)
      = (if a = false ∧ α ∧ β then 1 else 0) + dotZ s' x y := by
  unfold dotZ
  cases a with
  | false =>
    rw [zeroSet_cons_false, Finset.sum_insert (by simp),
      Finset.sum_image (fun i _ j _ h => Fin.succ_injective t h)]
    simp [Fin.cons_zero, Fin.cons_succ]
  | true =>
    rw [zeroSet_cons_true,
      Finset.sum_image (fun i _ j _ h => Fin.succ_injective t h)]
    simp [Fin.cons_succ]

theorem revZ_cons_zero (a α β : Bool) (x y : Fin t → Bool) :
    revZ (Fin.cons a s') (Fin.cons α x) (Fin.cons β y) 0 = dotZ s' x y := by
  unfold revZ dotZ
  cases a with
  | false =>
    rw [zeroSet_cons_false]
    have hfilter : (insert 0 ((zeroSet s').image Fin.succ)).filter
        (fun j => (0 : Fin (t + 1)) < j) = (zeroSet s').image Fin.succ := by
      ext i
      refine Fin.cases ?_ ?_ i
      · simp
      · intro j
        simp [Fin.succ_inj]
    rw [hfilter, Finset.sum_image (fun i _ j _ h => Fin.succ_injective t h)]
    simp [Fin.cons_succ]
  | true =>
    rw [zeroSet_cons_true]
    have hfilter : ((zeroSet s').image Fin.succ).filter
        (fun j => (0 : Fin (t + 1)) < j) = (zeroSet s').image Fin.succ := by
      ext i
      simp only [Finset.mem_filter]
      constructor
      · intro h; exact h.1
      · intro h
        refine ⟨h, ?_⟩
        obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp h
        simp
    rw [hfilter, Finset.sum_image (fun i _ j _ h => Fin.succ_injective t h)]
    simp [Fin.cons_succ]

theorem revZ_cons_succ (a α β : Bool) (x y : Fin t → Bool) (i : Fin t) :
    revZ (Fin.cons a s') (Fin.cons α x) (Fin.cons β y) i.succ
      = revZ s' x y i := by
  unfold revZ
  cases a with
  | false =>
    rw [zeroSet_cons_false]
    have hfilter : (insert 0 ((zeroSet s').image Fin.succ)).filter
        (fun j => i.succ < j)
        = ((zeroSet s').filter (fun j => i < j)).image Fin.succ := by
      ext j
      refine Fin.cases ?_ ?_ j
      · simp
      · intro l
        simp [Fin.succ_inj, Fin.succ_lt_succ_iff]
    rw [hfilter, Finset.sum_image (fun i _ j _ h => Fin.succ_injective t h)]
    simp [Fin.cons_succ]
  | true =>
    rw [zeroSet_cons_true]
    have hfilter : ((zeroSet s').image Fin.succ).filter
        (fun j => i.succ < j)
        = ((zeroSet s').filter (fun j => i < j)).image Fin.succ := by
      ext j
      refine Fin.cases ?_ ?_ j
      · simp
      · intro l
        simp [Fin.succ_inj, Fin.succ_lt_succ_iff]
    rw [hfilter, Finset.sum_image (fun i _ j _ h => Fin.succ_injective t h)]
    simp [Fin.cons_succ]

theorem arcHist_cons_same (a α : Bool) (x y : Fin t → Bool) :
    ArcHist (Fin.cons a s') (Fin.cons α x) (Fin.cons α y)
      ↔ ArcHist s' x y := by
  constructor
  · rintro ⟨i, hpre, hne, hiff⟩
    have hi : i ≠ 0 := by
      intro h
      subst h
      simp at hne
    obtain ⟨i', rfl⟩ : ∃ i' : Fin t, i = i'.succ :=
      ⟨i.pred hi, by simp [Fin.succ_pred]⟩
    refine ⟨i', ?_, ?_, ?_⟩
    · intro j hj
      have h := hpre j.succ (by
        simp only [Fin.succ_lt_succ_iff]; exact hj)
      simpa [Fin.cons_succ] using h
    · intro h
      apply hne
      simp [Fin.cons_succ, h]
    · rw [revZ_cons_succ] at hiff
      simpa [Fin.cons_succ] using hiff
  · rintro ⟨i, hpre, hne, hiff⟩
    refine ⟨i.succ, ?_, ?_, ?_⟩
    · intro j
      refine Fin.cases ?_ ?_ j
      · intro _
        simp
      · intro l hj
        have hl : l < i := Fin.succ_lt_succ_iff.mp hj
        simp [Fin.cons_succ, hpre l hl]
    · simp [Fin.cons_succ, hne]
    · rw [revZ_cons_succ]
      simpa [Fin.cons_succ] using hiff

theorem arcHist_cons_diff (a : Bool) {α β : Bool} (hαβ : α ≠ β)
    (x y : Fin t → Bool) :
    ArcHist (Fin.cons a s') (Fin.cons α x) (Fin.cons β y)
      ↔ ((α = true) ↔ dotZ s' x y = 0) := by
  constructor
  · rintro ⟨i, hpre, hne, hiff⟩
    have hi : i = 0 := by
      by_contra hi
      have h0 := hpre 0 (Fin.pos_iff_ne_zero.mpr hi)
      simp [Fin.cons_zero] at h0
      exact hαβ h0
    subst hi
    rw [revZ_cons_zero] at hiff
    simpa [Fin.cons_zero] using hiff
  · intro hiff
    refine ⟨0, fun j hj => absurd hj (by simp), ?_, ?_⟩
    · simp [Fin.cons_zero, hαβ]
    · rw [revZ_cons_zero]
      simpa [Fin.cons_zero] using hiff

theorem sgnHist_cons_same (a α : Bool) (x y : Fin t → Bool) :
    sgnHist (Fin.cons a s') (Fin.cons α x) (Fin.cons α y)
      = sgnHist s' x y := by
  unfold sgnHist
  by_cases h : x = y
  · subst h; simp
  · have hcons : (Fin.cons α x : Fin (t + 1) → Bool)
        ≠ Fin.cons α y := by
      intro hh
      apply h
      funext i
      have := congrFun hh i.succ
      simpa [Fin.cons_succ] using this
    rw [if_neg hcons, if_neg h]
    simp only [arcHist_cons_same]

theorem sgnHist_cons_diff (a : Bool) {α β : Bool} (hαβ : α ≠ β)
    (x y : Fin t → Bool) :
    sgnHist (Fin.cons a s') (Fin.cons α x) (Fin.cons β y)
      = (if α = true then 1 else -1) * hadamard s' x y := by
  have hcons : (Fin.cons α x : Fin (t + 1) → Bool)
      ≠ Fin.cons β y := by
    intro hh
    apply hαβ
    have := congrFun hh 0
    simpa [Fin.cons_zero] using this
  unfold sgnHist hadamard
  rw [if_neg hcons]
  simp only [arcHist_cons_diff s' a hαβ]
  cases hα : α with
  | true =>
    simp only [hα, ↓reduceIte, one_mul]
    by_cases hd : dotZ s' x y = 0 <;> simp [hd]
  | false =>
    have hβ : β = true := by cases β with
      | true => rfl
      | false => exact absurd (hα.trans rfl) hαβ
    simp only [hα, Bool.false_eq_true, ↓reduceIte]
    by_cases hd : dotZ s' x y = 0 <;> simp [hd]

theorem hadamard_cons (a α β : Bool) (x y : Fin t → Bool) :
    hadamard (Fin.cons a s') (Fin.cons α x) (Fin.cons β y)
      = (if a = false ∧ α ∧ β then -1 else 1) * hadamard s' x y := by
  unfold hadamard
  rw [dotZ_cons]
  by_cases hhead : a = false ∧ α ∧ β
  · rw [if_pos hhead, if_pos hhead]
    rcases zmod2_eq_zero_or_one (dotZ s' x y) with hd | hd <;>
      simp only [hd, ↓reduceIte] <;> decide
  · rw [if_neg hhead, if_neg hhead]
    simp

/-- 1 步为首步时 RestHist 等价于尾部 RestHist。 -/
def restHistConsTrueEquiv : RestHist (Fin.cons true s') ≃ RestHist s' where
  toFun b := ⟨Fin.tail b.1, by
    intro i hi
    have h := b.2 i.succ (by simpa [Fin.cons_succ] using hi)
    simpa [Fin.tail] using h⟩
  invFun x := ⟨Fin.cons false x.1, by
    intro i
    refine Fin.cases ?_ ?_ i
    · intro _
      simp
    · intro j hi
      simp only [Fin.cons_succ] at hi ⊢
      exact x.2 j hi⟩
  left_inv b := by
    apply Subtype.ext
    have hb0 : b.1 0 = false := b.2 0 (by simp)
    calc Fin.cons false (Fin.tail b.1) = Fin.cons (b.1 0) (Fin.tail b.1) := by
          rw [hb0]
      _ = b.1 := Fin.cons_self_tail b.1
  right_inv x := by
    apply Subtype.ext
    funext i
    simp [Fin.tail, Fin.cons_succ]

/-- 0 步为首步时 RestHist 等价于 Bool × 尾部 RestHist。 -/
def restHistConsFalseEquiv :
    RestHist (Fin.cons false s') ≃ Bool × RestHist s' where
  toFun b := (b.1 0, ⟨Fin.tail b.1, by
    intro i hi
    have h := b.2 i.succ (by simpa [Fin.cons_succ] using hi)
    simpa [Fin.tail] using h⟩)
  invFun p := ⟨Fin.cons p.1 p.2.1, by
    intro i
    refine Fin.cases ?_ ?_ i
    · intro hi
      simp at hi
    · intro j hi
      simp only [Fin.cons_succ] at hi ⊢
      exact p.2.2 j hi⟩
  left_inv b := by
    apply Subtype.ext
    exact Fin.cons_self_tail b.1
  right_inv p := by
    obtain ⟨α, x⟩ := p
    apply Prod.ext
    · simp
    · apply Subtype.ext
      funext i
      simp [Fin.tail, Fin.cons_succ]

end Cons


section Orth

variable {t : ℕ} (s' : Fin t → Bool)

theorem sgnHist_cons (a α β : Bool) (x y : Fin t → Bool) :
    sgnHist (Fin.cons a s') (Fin.cons α x) (Fin.cons β y)
      = if α = β then sgnHist s' x y
        else (if α = true then 1 else -1) * hadamard s' x y := by
  by_cases h : α = β
  · subst h
    rw [if_pos rfl, sgnHist_cons_same]
  · rw [if_neg h, sgnHist_cons_diff s' a h]

theorem sum_restHist_cons_true (f : RestHist (Fin.cons true s') → ℤ) :
    ∑ w, f w = ∑ w : RestHist s', f ((restHistConsTrueEquiv s').symm w) :=
  (Fintype.sum_equiv (restHistConsTrueEquiv s').symm
    (fun w => f ((restHistConsTrueEquiv s').symm w)) f
    (fun w => by simp)).symm

theorem sum_restHist_cons_false (f : RestHist (Fin.cons false s') → ℤ) :
    ∑ w, f w = ∑ γ : Bool, ∑ w : RestHist s',
      f ((restHistConsFalseEquiv s').symm (γ, w)) := by
  rw [← Fintype.sum_prod_type
    (fun p : Bool × RestHist s' => f ((restHistConsFalseEquiv s').symm p))]
  exact (Fintype.sum_equiv (restHistConsFalseEquiv s').symm
    (fun p => f ((restHistConsFalseEquiv s').symm p)) f
    (fun p => by simp)).symm

/-- 符号矩阵正交性与反对易性（对步数归纳，剥首步）。 -/
theorem orth_anticomm {t : ℕ} (s : Fin t → Bool) :
    (∀ u v : RestHist s,
      ∑ w : RestHist s, sgnHist s u.1 w.1 * sgnHist s v.1 w.1
        = if u = v then (2 ^ (zeroSet s).card : ℤ) - 1 else 0)
    ∧ (∀ u v : RestHist s,
      (∑ w : RestHist s, sgnHist s u.1 w.1 * hadamard s w.1 v.1)
        + (∑ w : RestHist s, hadamard s u.1 w.1 * sgnHist s w.1 v.1)
        = 0) := by
  induction t with
  | zero =>
    have huniq : ∀ u v : RestHist s, u = v := by
      intro u v
      apply Subtype.ext
      funext i
      exact absurd i.isLt (by simp)
    constructor
    · intro u v
      rw [if_pos (huniq u v)]
      have hcard : (zeroSet s).card = 0 := by
        apply Finset.card_eq_zero.mpr
        apply Finset.eq_empty_of_forall_notMem
        intro i _
        exact absurd i.isLt (by simp)
      rw [hcard]
      simp [Finset.sum_eq_single u (fun w _ hw => absurd (huniq w u) hw)
        (fun h => absurd (Finset.mem_univ u) h), sgnHist_self]
    · intro u v
      have hsum : ∀ f : RestHist s → ℤ, ∑ w, f w = f u := by
        intro f
        exact Finset.sum_eq_single u
          (fun w _ hw => absurd (huniq w u) hw)
          (fun h => absurd (Finset.mem_univ u) h)
      rw [hsum, hsum, huniq u v]
      simp [sgnHist_self]
  | succ t ih =>
    obtain ⟨a, s', rfl⟩ : ∃ a s', s = Fin.cons a s' :=
      ⟨s 0, Fin.tail s, (Fin.cons_self_tail s).symm⟩
    obtain ⟨ihOrth, ihAnti⟩ := ih s'
    cases a with
    | true =>
      set e := restHistConsTrueEquiv s' with hedef
      have hhist : ∀ w : RestHist (Fin.cons true s'),
          w.1 = Fin.cons false (e w).1 := by
        intro w
        have h : w = e.symm (e w) := (e.symm_apply_apply w).symm
        conv_lhs => rw [h]
        rfl
      have hsgn : ∀ u w : RestHist (Fin.cons true s'),
          sgnHist (Fin.cons true s') u.1 w.1
            = sgnHist s' (e u).1 (e w).1 := by
        intro u w
        rw [hhist u, hhist w, sgnHist_cons_same]
      have hhad : ∀ u w : RestHist (Fin.cons true s'),
          hadamard (Fin.cons true s') u.1 w.1
            = hadamard s' (e u).1 (e w).1 := by
        intro u w
        rw [hhist u, hhist w, hadamard_cons]
        simp
      have hcard : (zeroSet (Fin.cons true s')).card = (zeroSet s').card := by
        rw [card_zeroSet_cons]
        simp
      constructor
      · intro u v
        rw [sum_restHist_cons_true]
        have hterm : ∀ w : RestHist s',
            sgnHist (Fin.cons true s') u.1 ((e.symm w).1)
              * sgnHist (Fin.cons true s') v.1 ((e.symm w).1)
            = sgnHist s' (e u).1 w.1 * sgnHist s' (e v).1 w.1 := by
          intro w
          rw [hsgn u (e.symm w), hsgn v (e.symm w)]
          simp [e]
        rw [Finset.sum_congr rfl (fun w _ => hterm w), ihOrth (e u) (e v),
          hcard]
        by_cases huv : u = v
        · subst huv
          simp
        · have hne : e u ≠ e v := fun h => huv (e.injective h)
          simp [huv, hne]
      · intro u v
        rw [sum_restHist_cons_true, sum_restHist_cons_true]
        have hterm1 : ∀ w : RestHist s',
            sgnHist (Fin.cons true s') u.1 ((e.symm w).1)
              * hadamard (Fin.cons true s') ((e.symm w).1) v.1
            = sgnHist s' (e u).1 w.1 * hadamard s' w.1 (e v).1 := by
          intro w
          rw [hsgn u (e.symm w), hhad (e.symm w) v]
          simp [e]
        have hterm2 : ∀ w : RestHist s',
            hadamard (Fin.cons true s') u.1 ((e.symm w).1)
              * sgnHist (Fin.cons true s') ((e.symm w).1) v.1
            = hadamard s' (e u).1 w.1 * sgnHist s' w.1 (e v).1 := by
          intro w
          rw [hhad u (e.symm w), hsgn (e.symm w) v]
          simp [e]
        rw [Finset.sum_congr rfl (fun w _ => hterm1 w),
          Finset.sum_congr rfl (fun w _ => hterm2 w)]
        exact ihAnti (e u) (e v)
    | false =>
      set e := restHistConsFalseEquiv s' with hedef
      have hhist : ∀ w : RestHist (Fin.cons false s'),
          w.1 = Fin.cons (e w).1 (e w).2.1 := by
        intro w
        have h : w = e.symm (e w) := (e.symm_apply_apply w).symm
        conv_lhs => rw [h]
        obtain ⟨γ, x⟩ := e w
        rfl
      have hcard : (zeroSet (Fin.cons false s')).card
          = (zeroSet s').card + 1 := by
        rw [card_zeroSet_cons]
        simp [add_comm]
      -- 反对易推出的等式 Σ ε(x,w)H(y,w) = Σ H(x,w)ε(y,w)
      have hEH : ∀ x y : RestHist s',
          (∑ w : RestHist s', sgnHist s' x.1 w.1 * hadamard s' y.1 w.1)
            = ∑ w : RestHist s', hadamard s' x.1 w.1 * sgnHist s' y.1 w.1 := by
        intro x y
        have h := ihAnti x y
        have h1 : (∑ w : RestHist s', sgnHist s' x.1 w.1 * hadamard s' w.1 y.1)
            = ∑ w : RestHist s', sgnHist s' x.1 w.1 * hadamard s' y.1 w.1 :=
          Finset.sum_congr rfl fun w _ => by rw [hadamard_symm]
        have h2 : (∑ w : RestHist s', hadamard s' x.1 w.1 * sgnHist s' w.1 y.1)
            = -∑ w : RestHist s', hadamard s' x.1 w.1 * sgnHist s' y.1 w.1 := by
          rw [← Finset.sum_neg_distrib]
          apply Finset.sum_congr rfl
          intro w _
          rw [sgnHist_antisymm s' w.1 y.1]
          ring
        rw [h1, h2] at h
        omega
      constructor
      · intro u v
        obtain ⟨α, x, heu⟩ : ∃ α x, e u = (α, x) :=
          ⟨(e u).1, (e u).2, rfl⟩
        obtain ⟨β, y, hev⟩ : ∃ β y, e v = (β, y) :=
          ⟨(e v).1, (e v).2, rfl⟩
        have hu : u.1 = Fin.cons α x.1 := by rw [hhist u, heu]
        have hv : v.1 = Fin.cons β y.1 := by rw [hhist v, hev]
        have huv_iff : u = v ↔ α = β ∧ x = y := by
          constructor
          · intro h
            have h2 : e u = e v := by rw [h]
            rw [heu, hev] at h2
            exact ⟨congrArg Prod.fst h2, congrArg Prod.snd h2⟩
          · rintro ⟨rfl, rfl⟩
            apply e.injective
            rw [heu, hev]
        rw [sum_restHist_cons_false, Fintype.sum_bool]
        have hsumγ : ∀ γ : Bool,
            (∑ w : RestHist s',
              sgnHist (Fin.cons false s') u.1 ((e.symm (γ, w)).1)
                * sgnHist (Fin.cons false s') v.1 ((e.symm (γ, w)).1))
            = ∑ w : RestHist s',
              sgnHist (Fin.cons false s') (Fin.cons α x.1) (Fin.cons γ w.1)
                * sgnHist (Fin.cons false s') (Fin.cons β y.1)
                    (Fin.cons γ w.1) := by
          intro γ
          apply Finset.sum_congr rfl
          intro w _
          rw [hu, hv]
          rfl
        rw [hsumγ false, hsumγ true]
        -- 按 α, β 分四种情形化简
        cases α <;> cases β <;>
          simp only [sgnHist_cons, eq_self_iff_true, Bool.false_eq_true,
            Bool.true_eq_false, ↓reduceIte]
        · -- α = β = false
          have h1 : (∑ w : RestHist s', sgnHist s' x.1 w.1
                * sgnHist s' y.1 w.1)
              = if x = y then (2 ^ (zeroSet s').card : ℤ) - 1 else 0 :=
            ihOrth x y
          have h2 : (∑ w : RestHist s',
                (-1 * hadamard s' x.1 w.1) * (-1 * hadamard s' y.1 w.1))
              = if x = y then (2 ^ (zeroSet s').card : ℤ) else 0 := by
            rw [← sum_hadamard_mul s' x y]
            apply Finset.sum_congr rfl
            intro w _
            ring
          rw [h1, h2, hcard]
          by_cases hxy : x = y
          · subst hxy
            simp only [huv_iff, eq_self_iff_true, and_true, ↓reduceIte, pow_succ]
            ring
          · simp [hxy, huv_iff]
        · -- α = false, β = true
          have h1 : (∑ w : RestHist s', sgnHist s' x.1 w.1
                * (1 * hadamard s' y.1 w.1))
              = ∑ w : RestHist s', hadamard s' x.1 w.1
                  * sgnHist s' y.1 w.1 := by
            rw [← hEH x y]
            apply Finset.sum_congr rfl
            intro w _
            ring
          have h2 : (∑ w : RestHist s',
                (-1 * hadamard s' x.1 w.1) * sgnHist s' y.1 w.1)
              = -∑ w : RestHist s', hadamard s' x.1 w.1
                  * sgnHist s' y.1 w.1 := by
            rw [← Finset.sum_neg_distrib]
            apply Finset.sum_congr rfl
            intro w _
            ring
          rw [h1, h2]
          simp [huv_iff]
        · -- α = true, β = false
          have h1 : (∑ w : RestHist s',
                (1 * hadamard s' x.1 w.1) * sgnHist s' y.1 w.1)
              = ∑ w : RestHist s', hadamard s' x.1 w.1
                  * sgnHist s' y.1 w.1 :=
            Finset.sum_congr rfl fun w _ => by ring
          have h2 : (∑ w : RestHist s', sgnHist s' x.1 w.1
                * (-1 * hadamard s' y.1 w.1))
              = -∑ w : RestHist s', hadamard s' x.1 w.1
                  * sgnHist s' y.1 w.1 := by
            rw [← hEH x y, ← Finset.sum_neg_distrib]
            apply Finset.sum_congr rfl
            intro w _
            ring
          rw [h1, h2]
          simp [huv_iff]
        · -- α = β = true
          have h1 : (∑ w : RestHist s',
                (1 * hadamard s' x.1 w.1) * (1 * hadamard s' y.1 w.1))
              = if x = y then (2 ^ (zeroSet s').card : ℤ) else 0 := by
            rw [← sum_hadamard_mul s' x y]
            apply Finset.sum_congr rfl
            intro w _
            ring
          have h2 : (∑ w : RestHist s', sgnHist s' x.1 w.1
                * sgnHist s' y.1 w.1)
              = if x = y then (2 ^ (zeroSet s').card : ℤ) - 1 else 0 :=
            ihOrth x y
          rw [h1, h2, hcard]
          by_cases hxy : x = y
          · subst hxy
            simp only [huv_iff, eq_self_iff_true, and_true, ↓reduceIte, pow_succ]
            ring
          · simp [hxy, huv_iff]
      · intro u v
        obtain ⟨α, x, heu⟩ : ∃ α x, e u = (α, x) :=
          ⟨(e u).1, (e u).2, rfl⟩
        obtain ⟨β, y, hev⟩ : ∃ β y, e v = (β, y) :=
          ⟨(e v).1, (e v).2, rfl⟩
        have hu : u.1 = Fin.cons α x.1 := by rw [hhist u, heu]
        have hv : v.1 = Fin.cons β y.1 := by rw [hhist v, hev]
        set EH := ∑ w : RestHist s', sgnHist s' x.1 w.1
          * hadamard s' w.1 y.1 with hEHdef
        set HE := ∑ w : RestHist s', hadamard s' x.1 w.1
          * sgnHist s' w.1 y.1 with hHEdef
        set HH := ∑ w : RestHist s', hadamard s' x.1 w.1
          * hadamard s' w.1 y.1 with hHHdef
        have hanti : EH + HE = 0 := ihAnti x y
        rw [hEHdef, hHEdef] at hanti
        rw [sum_restHist_cons_false, sum_restHist_cons_false,
          Fintype.sum_bool, Fintype.sum_bool]
        have hsumγ1 : ∀ γ : Bool,
            (∑ w : RestHist s',
              sgnHist (Fin.cons false s') u.1 ((e.symm (γ, w)).1)
                * hadamard (Fin.cons false s') ((e.symm (γ, w)).1) v.1)
            = ∑ w : RestHist s',
              sgnHist (Fin.cons false s') (Fin.cons α x.1) (Fin.cons γ w.1)
                * hadamard (Fin.cons false s') (Fin.cons γ w.1)
                    (Fin.cons β y.1) := by
          intro γ
          apply Finset.sum_congr rfl
          intro w _
          rw [hu, hv]
          rfl
        have hsumγ2 : ∀ γ : Bool,
            (∑ w : RestHist s',
              hadamard (Fin.cons false s') u.1 ((e.symm (γ, w)).1)
                * sgnHist (Fin.cons false s') ((e.symm (γ, w)).1) v.1)
            = ∑ w : RestHist s',
              hadamard (Fin.cons false s') (Fin.cons α x.1) (Fin.cons γ w.1)
                * sgnHist (Fin.cons false s') (Fin.cons γ w.1)
                    (Fin.cons β y.1) := by
          intro γ
          apply Finset.sum_congr rfl
          intro w _
          rw [hu, hv]
          rfl
        rw [hsumγ1 false, hsumγ1 true, hsumγ2 false, hsumγ2 true]
        cases α <;> cases β <;>
          simp only [sgnHist_cons, hadamard_cons, eq_self_iff_true,
            Bool.false_eq_true, Bool.true_eq_false, and_true, true_and,
            and_false, false_and, ↓reduceIte]
        all_goals
          simp only [one_mul, neg_one_mul, neg_mul, mul_neg,
            Finset.sum_neg_distrib]
          omega

end Orth


section AcyclicBound

variable {t : ℕ} (s : Fin t → Bool)

/-- Σ_{r<m} (m-1-2r) = 0。 -/
theorem sum_centered_eq_zero (m : ℕ) :
    ∑ r ∈ Finset.range m, ((m : ℤ) - 1 - 2 * r) = 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ]
    have h : (∑ r ∈ Finset.range m, (((m + 1 : ℕ) : ℤ) - 1 - 2 * r))
        = (∑ r ∈ Finset.range m, ((m : ℤ) - 1 - 2 * r)) + m := by
      have hterm : ∀ r ∈ Finset.range m,
          (((m + 1 : ℕ) : ℤ) - 1 - 2 * r)
            = ((m : ℤ) - 1 - 2 * r) + 1 := by
        intro r _
        push_cast
        ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
      simp
    rw [h, ih]
    push_cast
    ring

/-- 3·Σ_{r<m} (m-1-2r)² = m(m²-1)。 -/
theorem sum_centered_sq (m : ℕ) :
    3 * ∑ r ∈ Finset.range m, ((m : ℤ) - 1 - 2 * r) ^ 2
      = m * ((m : ℤ) ^ 2 - 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ]
    have h : (∑ r ∈ Finset.range m, (((m + 1 : ℕ) : ℤ) - 1 - 2 * r) ^ 2)
        = (∑ r ∈ Finset.range m, ((m : ℤ) - 1 - 2 * r) ^ 2)
          + 2 * (∑ r ∈ Finset.range m, ((m : ℤ) - 1 - 2 * r)) + m := by
      have hterm : ∀ r ∈ Finset.range m,
          (((m + 1 : ℕ) : ℤ) - 1 - 2 * r) ^ 2
            = ((m : ℤ) - 1 - 2 * r) ^ 2
              + 2 * ((m : ℤ) - 1 - 2 * r) + 1 := by
        intro r _
        push_cast
        ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib,
        Finset.sum_add_distrib, ← Finset.mul_sum]
      simp
    rw [h, sum_centered_eq_zero]
    push_cast
    have ih' := ih
    push_cast at ih'
    linarith [ih']

/-- 无环集大小界：m² ≤ 3·2^z - 2。 -/
theorem card_sq_le_of_acyclic {A : Finset (RestHist s)}
    (rank : RestHist s → ℕ)
    (hrank : ∀ u ∈ A, ∀ v ∈ A, ArcHist s u.1 v.1 → rank u < rank v) :
    A.card ^ 2 ≤ 3 * 2 ^ (zeroSet s).card - 2 := by
  set m := A.card with hm
  by_cases hm0 : m = 0
  · rw [hm0]
    simp
  -- 入邻居数 r_w
  set rdeg : RestHist s → ℕ :=
    fun w => (A.filter (fun a => ArcHist s a.1 w.1)).card with hrdeg
  have hrdeg_lt : ∀ w ∈ A, rdeg w < m := by
    intro w hw
    have hsub : A.filter (fun a => ArcHist s a.1 w.1) ⊆ A.erase w := by
      intro a ha
      simp only [Finset.mem_filter] at ha
      rw [Finset.mem_erase]
      refine ⟨?_, ha.1⟩
      intro h
      subst h
      exact not_arcHist_self s a.1 ha.2
    calc rdeg w ≤ (A.erase w).card := Finset.card_le_card hsub
      _ = m - 1 := Finset.card_erase_of_mem hw
      _ < m := by omega
  have hrdeg_inj : Set.InjOn rdeg A := by
    intro w hw w' hw' heq
    by_contra hne
    have harc : ArcHist s w.1 w'.1 ∨ ArcHist s w'.1 w.1 := by
      apply arcHist_total
      intro h
      apply hne
      exact Subtype.ext h
    have key : ∀ {a b : RestHist s}, a ∈ A → b ∈ A →
        ArcHist s a.1 b.1 → rdeg a < rdeg b := by
      intro a b ha hb hab
      apply Finset.card_lt_card
      constructor
      · intro c hc
        simp only [Finset.mem_filter] at hc ⊢
        refine ⟨hc.1, ?_⟩
        by_contra hcb
        have hca : c ≠ b := by
          intro h
          subst h
          exact arcHist_asymm s hab hc.2
        have hbc : ArcHist s b.1 c.1 := by
          rcases arcHist_total s (show b.1 ≠ c.1 from
            fun h => hca (Subtype.ext h.symm)) with h | h
          · exact h
          · exact absurd h hcb
        have h1 := hrank c hc.1 a ha hc.2
        have h2 := hrank a ha b hb hab
        have h3 := hrank b hb c hc.1 hbc
        omega
      · intro hsub
        have hbmem : a ∈ A.filter (fun c => ArcHist s c.1 b.1) := by
          simp [ha, hab]
        have := hsub hbmem
        simp only [Finset.mem_filter] at this
        exact not_arcHist_self s a.1 this.2
    rcases harc with h | h
    · have := key hw hw' h
      omega
    · have := key hw' hw h
      omega
  -- 符号矩阵二次型
  have hquad : (∑ w : RestHist s,
        (∑ a ∈ A, sgnHist s w.1 a.1) ^ 2)
      = ((2 ^ (zeroSet s).card : ℤ) - 1) * m := by
    have hexpand : (∑ w : RestHist s, (∑ a ∈ A, sgnHist s w.1 a.1) ^ 2)
        = ∑ a ∈ A, ∑ a' ∈ A, ∑ w : RestHist s,
            sgnHist s w.1 a.1 * sgnHist s w.1 a'.1 := by
      calc (∑ w : RestHist s, (∑ a ∈ A, sgnHist s w.1 a.1) ^ 2)
          = ∑ w : RestHist s, ∑ a ∈ A, ∑ a' ∈ A,
              sgnHist s w.1 a.1 * sgnHist s w.1 a'.1 :=
            Finset.sum_congr rfl fun w _ => by
              rw [sq, Finset.sum_mul_sum]
        _ = ∑ a ∈ A, ∑ w : RestHist s, ∑ a' ∈ A,
              sgnHist s w.1 a.1 * sgnHist s w.1 a'.1 := Finset.sum_comm
        _ = ∑ a ∈ A, ∑ a' ∈ A, ∑ w : RestHist s,
              sgnHist s w.1 a.1 * sgnHist s w.1 a'.1 :=
            Finset.sum_congr rfl fun a _ => Finset.sum_comm
    rw [hexpand]
    have hinner : ∀ a ∈ A, ∀ a' ∈ A,
        (∑ w : RestHist s, sgnHist s w.1 a.1 * sgnHist s w.1 a'.1)
          = if a = a' then (2 ^ (zeroSet s).card : ℤ) - 1 else 0 := by
      intro a _ a' _
      have hterm : ∀ w : RestHist s,
          sgnHist s w.1 a.1 * sgnHist s w.1 a'.1
            = sgnHist s a.1 w.1 * sgnHist s a'.1 w.1 := by
        intro w
        rw [sgnHist_antisymm s w.1 a.1, sgnHist_antisymm s w.1 a'.1]
        ring
      rw [Finset.sum_congr rfl (fun w _ => hterm w)]
      exact (orth_anticomm s).1 a a'
    rw [Finset.sum_congr rfl (fun a ha =>
      Finset.sum_congr rfl (fun a' ha' => hinner a ha a' ha'))]
    have hconst : ∀ a ∈ A,
        (∑ a' ∈ A, if a = a' then (2 ^ (zeroSet s).card : ℤ) - 1 else 0)
          = (2 ^ (zeroSet s).card : ℤ) - 1 := by
      intro a ha
      simp [ha, eq_comm]
    rw [Finset.sum_congr rfl hconst]
    simp [hm, mul_comm]
    ring
  -- A 上逐点行和
  have hrowsum : ∀ w ∈ A,
      (∑ a ∈ A, sgnHist s w.1 a.1) = (m : ℤ) - 1 - 2 * rdeg w := by
    intro w hw
    have hterm : ∀ a ∈ A, sgnHist s w.1 a.1
        = (if ArcHist s w.1 a.1 then (1 : ℤ) else 0)
          - (if ArcHist s a.1 w.1 then (1 : ℤ) else 0) := by
      intro a _
      by_cases h : w = a
      · subst h
        simp [sgnHist_self, not_arcHist_self]
      · have hne : w.1 ≠ a.1 := fun hh => h (Subtype.ext hh)
        rcases arcHist_total s hne with har | har
        · have hnot : ¬ ArcHist s a.1 w.1 := arcHist_asymm s har
          unfold sgnHist
          rw [if_neg hne, if_pos har, if_pos har, if_neg hnot]
          norm_num
        · have hnot : ¬ ArcHist s w.1 a.1 := arcHist_asymm s har
          unfold sgnHist
          rw [if_neg hne, if_neg hnot, if_neg hnot, if_pos har]
          norm_num
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib]
    have hout : (∑ a ∈ A, if ArcHist s w.1 a.1 then (1 : ℤ) else 0)
        = ((A.filter (fun a => ArcHist s w.1 a.1)).card : ℤ) := by
      rw [Finset.sum_boole]
    have hin : (∑ a ∈ A, if ArcHist s a.1 w.1 then (1 : ℤ) else 0)
        = (rdeg w : ℤ) := by
      rw [Finset.sum_boole]
    rw [hout, hin]
    have hcount : (A.filter (fun a => ArcHist s w.1 a.1)).card + rdeg w
        = m - 1 := by
      have h1 := Finset.card_filter_add_card_filter_not
        (s := A) (p := fun a => ArcHist s a.1 w.1)
      have h2 : A.filter (fun a => ¬ ArcHist s a.1 w.1)
          = insert w (A.filter (fun a => ArcHist s w.1 a.1)) := by
        ext a
        simp only [Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨ha, hnot⟩
          by_cases haw : a = w
          · exact Or.inl haw
          · right
            refine ⟨ha, ?_⟩
            rcases arcHist_total s (show w.1 ≠ a.1 from
              fun hh => haw (Subtype.ext hh.symm)) with h | h
            · exact h
            · exact absurd h hnot
        · rintro (rfl | ⟨ha, har⟩)
          · exact ⟨hw, not_arcHist_self s a.1⟩
          · exact ⟨ha, arcHist_asymm s har⟩
      rw [h2, Finset.card_insert_of_notMem (by
        simp [not_arcHist_self])] at h1
      have hrw : rdeg w
          = (A.filter (fun a => ArcHist s a.1 w.1)).card := by
        rw [hrdeg]
      omega
    have hmpos : 1 ≤ m := by omega
    have hcount' : ((A.filter (fun a => ArcHist s w.1 a.1)).card : ℤ)
        + rdeg w = m - 1 := by
      have := congrArg (fun n : ℕ => (n : ℤ)) hcount
      push_cast at this
      omega
    linarith
  have hle : (∑ w ∈ A, ((m : ℤ) - 1 - 2 * rdeg w) ^ 2)
      ≤ ((2 ^ (zeroSet s).card : ℤ) - 1) * m := by
    rw [← hquad]
    calc (∑ w ∈ A, ((m : ℤ) - 1 - 2 * rdeg w) ^ 2)
        = ∑ w ∈ A, (∑ a ∈ A, sgnHist s w.1 a.1) ^ 2 :=
          Finset.sum_congr rfl fun w hw => by rw [hrowsum w hw]
      _ ≤ ∑ w : RestHist s, (∑ a ∈ A, sgnHist s w.1 a.1) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A)
            (fun w _ _ => sq_nonneg _)
  have himage : (∑ w ∈ A, ((m : ℤ) - 1 - 2 * rdeg w) ^ 2)
      = ∑ r ∈ Finset.range m, ((m : ℤ) - 1 - 2 * r) ^ 2 := by
    have himg : A.image rdeg = Finset.range m := by
      apply Finset.eq_of_subset_of_card_le
      · intro r hr
        simp only [Finset.mem_image] at hr
        obtain ⟨w, hw, rfl⟩ := hr
        simp [hrdeg_lt w hw]
      · rw [Finset.card_range, Finset.card_image_of_injOn hrdeg_inj]
    rw [← himg, Finset.sum_image]
    intro w hw w' hw' h
    exact hrdeg_inj hw hw' h
  rw [himage] at hle
  have h3 := sum_centered_sq m
  have hmpos : (0 : ℤ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm0
  have hbound : (m : ℤ) ^ 2 ≤ 3 * 2 ^ (zeroSet s).card - 2 := by
    have hmul : (m : ℤ) * ((m : ℤ) ^ 2 - 1)
        ≤ (m : ℤ) * (3 * 2 ^ (zeroSet s).card - 3) := by
      have hle3 := mul_le_mul_of_nonneg_left hle (by norm_num : (0 : ℤ) ≤ 3)
      linarith [h3, hle3]
    have hcancel := le_of_mul_le_mul_left hmul hmpos
    linarith
  have hpow : 1 ≤ 2 ^ (zeroSet s).card := Nat.one_le_pow _ _ (by norm_num)
  have hcast : ((3 * 2 ^ (zeroSet s).card - 2 : ℕ) : ℤ)
      = 3 * 2 ^ (zeroSet s).card - 2 := by
    rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_pow]
    norm_num
  have : ((m ^ 2 : ℕ) : ℤ) ≤ ((3 * 2 ^ (zeroSet s).card - 2 : ℕ) : ℤ) := by
    rw [hcast]
    push_cast
    exact hbound
  exact_mod_cast this

end AcyclicBound


/-- 下界：⌈2^z/√(3·2^z-2)⌉ ≤ vecχ(G_t)。 -/
theorem ceil_le_dichromatic_ilto (G : OGraph) [Nonempty G.V] :
    Nat.ceil ((2 ^ (zeroSet s).card : ℝ)
        / Real.sqrt (3 * 2 ^ (zeroSet s).card - 2))
      ≤ dichromatic (iltoGraph s G) := by
  set n := dichromatic (iltoGraph s G) with hn
  obtain ⟨c0, hc⟩ := exists_dicoloring_dichromatic (iltoGraph s G)
  obtain ⟨v0⟩ := ‹Nonempty G.V›
  set A : Fin n → Finset (RestHist s) :=
    fun col => Finset.univ.filter
      (fun w => c0 (⟨v0, w.1⟩ : (iltoGraph s G).V) = col) with hA
  have hcard_le : ∀ col, ((A col).card : ℝ)
      ≤ Real.sqrt (3 * 2 ^ (zeroSet s).card - 2) := by
    intro col
    obtain ⟨rank, hrank⟩ := hc col
    have hsq := card_sq_le_of_acyclic (A := A col) s
      (fun w => rank (⟨v0, w.1⟩ : (iltoGraph s G).V)) (by
      intro u hu v hv har
      have hu' : c0 (⟨v0, u.1⟩ : (iltoGraph s G).V) = col := by
        have h := hu
        rw [hA] at h
        exact (Finset.mem_filter.mp h).2
      have hv' : c0 (⟨v0, v.1⟩ : (iltoGraph s G).V) = col := by
        have h := hv
        rw [hA] at h
        exact (Finset.mem_filter.mp h).2
      exact hrank (⟨v0, u.1⟩ : (iltoGraph s G).V)
        (⟨v0, v.1⟩ : (iltoGraph s G).V) hu' hv'
        ((iltoAdj_same s G v0 u.1 v.1).mpr har))
    have hpow : (1 : ℝ) ≤ 2 ^ (zeroSet s).card := by
      have h : 1 ≤ 2 ^ (zeroSet s).card :=
        Nat.one_le_pow _ _ (by norm_num)
      exact_mod_cast h
    have hsq' : ((A col).card : ℝ) ^ 2
        ≤ 3 * 2 ^ (zeroSet s).card - 2 := by
      have h1 : ((A col).card : ℝ) ^ 2
          ≤ ((3 * 2 ^ (zeroSet s).card - 2 : ℕ) : ℝ) := by
        exact_mod_cast hsq
      have h2 : ((3 * 2 ^ (zeroSet s).card - 2 : ℕ) : ℝ)
          = 3 * (2 : ℝ) ^ (zeroSet s).card - 2 := by
        have hpowNat : 1 ≤ 2 ^ (zeroSet s).card :=
          Nat.one_le_pow _ _ (by norm_num)
        rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_pow]
        norm_num
      rwa [h2] at h1
    exact Real.le_sqrt_of_sq_le hsq'
  have hsum : ∑ col : Fin n, (A col).card = 2 ^ (zeroSet s).card := by
    have h := Finset.card_eq_sum_card_fiberwise
      (s := (Finset.univ : Finset (RestHist s)))
      (t := (Finset.univ : Finset (Fin n)))
      (f := fun w => c0 (⟨v0, w.1⟩ : (iltoGraph s G).V))
      (fun w _ => Finset.mem_univ _)
    rw [Finset.card_univ, card_restHist] at h
    rw [← h]
  have hle : (2 ^ (zeroSet s).card : ℝ)
      ≤ n * Real.sqrt (3 * 2 ^ (zeroSet s).card - 2) := by
    have hsum' : ((∑ col : Fin n, (A col).card : ℕ) : ℝ)
        = 2 ^ (zeroSet s).card := by
      rw [hsum]
      push_cast
      ring
    calc (2 ^ (zeroSet s).card : ℝ)
        = ∑ col : Fin n, ((A col).card : ℝ) := by
          rw [← hsum', Nat.cast_sum]
      _ ≤ ∑ _col : Fin n, Real.sqrt (3 * 2 ^ (zeroSet s).card - 2) :=
          Finset.sum_le_sum fun col _ => hcard_le col
      _ = n * Real.sqrt (3 * 2 ^ (zeroSet s).card - 2) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
          simp [nsmul_eq_mul]
  have hsqrt_pos : 0 < Real.sqrt (3 * 2 ^ (zeroSet s).card - 2) := by
    apply Real.sqrt_pos.mpr
    have hpow : (1 : ℝ) ≤ 2 ^ (zeroSet s).card := by
      have h : 1 ≤ 2 ^ (zeroSet s).card :=
        Nat.one_le_pow _ _ (by norm_num)
      exact_mod_cast h
    linarith
  rw [Nat.ceil_le]
  rw [div_le_iff₀ hsqrt_pos]
  calc (2 ^ (zeroSet s).card : ℝ)
      ≤ n * Real.sqrt (3 * 2 ^ (zeroSet s).card - 2) := hle
    _ = (n : ℝ) * Real.sqrt (3 * 2 ^ (zeroSet s).card - 2) := by
        push_cast
        ring


end Lower

end Ilto
