/-
整题补齐（续 TamTree）：§2 三状态 DP 的正确性与根公式 (3)。

`dp_correct`：DP 数组在状态 s、精确冲突预算 b 处的值，恰为该状态下
冲突数 = b 的合法选择的最大分数（可靠性：达到值的选择存在；
完备性：任一合法选择的分数不超过数组值）。
`aim_spec`：原文 (3)，aim(T,k) = max_{b<k} max(U_r[b], C_r[b])，
等于冲突数 ≤ k-1 的合法选择的最大分数；结合已有 §1 引理
（k-admissible ⟺ c_T(M) ≤ k-1），这正是最大 k-admissible 匹配大小。
另附森林版（§3 末段：各连通分支根数组合并、无新冲突收费，
此处即子节点列表的 U 状态）。
-/
import TamTree

namespace Tam

/-- 选择与状态相容：U/P 根不与子节点匹配，C 根与子节点匹配。 -/
def stateOK (s : St) {t : RTree} (sel : Sel t) : Prop :=
  match s with
  | .U => sel.childMatched = false
  | .P => sel.childMatched = false
  | .C => sel.childMatched = true

/-- 单棵树 DP 数组的正确性（可靠性 + 完备性）。 -/
def Correct (t : RTree) : Prop :=
  (∀ s b (m : ℕ), dp t s b = m → ∃ sel : Sel t, valid sel ∧ stateOK s sel ∧
      conflict s.parent sel = b ∧ score sel = m) ∧
  (∀ s (sel : Sel t), valid sel → stateOK s sel →
      (score sel : WithBot ℕ) ≤ dp t s (conflict s.parent sel))

/-- 子节点列表部分 DP 数组的正确性。 -/
def ListCorrect (cs : List RTree) : Prop :=
  (∀ s b (m : ℕ), dpChildren cs s b = m → ∃ p : PSel cs, pvalid p ∧
      pstateOK s p ∧ pconflict s.μ p = b ∧ pscore p = m) ∧
  (∀ s (p : PSel cs), pvalid p → pstateOK s p →
      (pscore p : WithBot ℕ) ≤ dpChildren cs s (pconflict s.μ p))

/-- add1 取到有限值时原数组取到有限值。 -/
theorem add1_eq_coe {A : Arr} {b m : ℕ} (h : add1 A b = m) :
    ∃ x : ℕ, A b = x ∧ x + 1 = m := by
  unfold add1 at h
  cases hA : A b with
  | bot => simp [hA] at h
  | coe x =>
    refine ⟨x, rfl, ?_⟩
    rw [hA, ← WithBot.coe_one, ← WithBot.coe_add] at h
    exact WithBot.coe_eq_coe.mp h

/-- 合并一步的可靠性：由子节点与尾部的正确性推出。 -/
theorem merge_sound {w : RTree} {cs : List RTree}
    (hw : Correct w) (hcs : ListCorrect cs)
    {s : St} {b m : ℕ}
    (h : merge (dp w) (dpChildren cs) s b = m) :
    ∃ p : PSel (w :: cs), pvalid p ∧ pstateOK s p ∧
      pconflict s.μ p = b ∧ pscore p = m := by
  -- 通用组装：尾部选择 p（状态 ts、预算 i、分数 x）与子节点选择 sel
  -- （状态 ks、预算 j、分数 y），here 表示选中边 w，shift 为冲突收费。
  have assemble : ∀ (ts ks : St) (here : Bool) (shift i j x y : ℕ),
      dpChildren cs ts i = x → dp w ks j = y → i + j + shift = b →
      x + y + here.toNat = m →
      (here = true → ks = St.P ∧ ts = St.P ∧ s = St.C) →
      (here = false → ts = s) →
      ks.parent = here →
      (if s.μ && !here && (ks = St.C) then 1 else 0) = shift →
      (ks = St.C → True) →
      ∃ p : PSel (w :: cs), pvalid p ∧ pstateOK s p ∧
        pconflict s.μ p = b ∧ pscore p = m := by
    intro ts ks here shift i j x y htail hchild hsum hscore hhere hts
      hparent hshift _
    obtain ⟨p, hpv, hps, hpc, hpx⟩ := hcs.1 ts i x htail
    obtain ⟨sel, hsv, hss, hsc, hsy⟩ := hw.1 ks j y hchild
    refine ⟨PSel.cons sel p here, ⟨hsv, hpv, ?_⟩, ?_, ?_, ?_⟩
    · intro hhere_true
      obtain ⟨rfl, rfl, -⟩ := hhere hhere_true
      exact ⟨hss, hps⟩
    · -- pstateOK
      by_cases hh : here = true
      · obtain ⟨-, -, rfl⟩ := hhere hh
        show (PSel.cons sel p here).hasSel = true
        simp [PSel.hasSel, hh]
      · have hhere_false : here = false := Bool.eq_false_iff.mpr (by simpa using hh)
        subst hhere_false
        have hts' : ts = s := hts rfl
        subst hts'
        show pstateOK ts (PSel.cons sel p false)
        cases ts <;> simp [pstateOK, PSel.hasSel] at hps ⊢ <;> exact hps
    · -- pconflict
      show (if s.μ && !here && sel.childMatched then 1 else 0)
          + conflict here sel + pconflict s.μ p = b
      have hcharge : (if s.μ && !here && sel.childMatched then 1 else 0)
          = shift := by
        by_cases hk : ks = St.C
        · subst hk
          have : sel.childMatched = true := hss
          rw [this]
          simpa using hshift
        · have hcm : sel.childMatched = false := by
            cases ks with
            | U => exact hss
            | P => exact hss
            | C => exact absurd rfl hk
          rw [hcm]
          simpa [hk] using hshift
      have hμ : s.μ = ts.μ := by
        by_cases hh : here = true
        · obtain ⟨-, rfl, rfl⟩ := hhere hh
          rfl
        · have : here = false := Bool.eq_false_iff.mpr (by simpa using hh)
          rw [hts this]
      rw [hcharge, ← hparent, hsc, hμ, hpc]
      omega
    · show score sel + pscore p + here.toNat = m
      omega
  cases s with
  | U =>
    unfold merge at h
    rcases amax_eq_coe h with h | h <;>
      obtain ⟨i, j, x, y, hsum, htail, hchild, hxy⟩ := conv_eq_coe h
    · exact assemble .U .U false 0 i j x y htail hchild hsum (by rw [show Bool.toNat false = 0 from rfl, add_zero]; exact hxy)
        (by simp) (fun _ => rfl) rfl (by simp) (fun _ => trivial)
    · exact assemble .U .C false 0 i j x y htail hchild hsum (by rw [show Bool.toNat false = 0 from rfl, add_zero]; exact hxy)
        (by simp) (fun _ => rfl) rfl (by simp [St.μ]) (fun _ => trivial)
  | P =>
    unfold merge at h
    rcases amax_eq_coe h with h | h <;>
      obtain ⟨i, j, x, y, hsum, htail, hchild, hxy⟩ := conv_eq_coe h
    · exact assemble .P .U false 0 i j x y htail hchild hsum (by rw [show Bool.toNat false = 0 from rfl, add_zero]; exact hxy)
        (by simp) (fun _ => rfl) rfl (by simp) (fun _ => trivial)
    · exact assemble .P .C false 1 i j x y htail hchild hsum (by rw [show Bool.toNat false = 0 from rfl, add_zero]; exact hxy)
        (by simp) (fun _ => rfl) rfl (by simp [St.μ]) (fun _ => trivial)
  | C =>
    unfold merge at h
    rcases amax_eq_coe h with h | h
    · rcases amax_eq_coe h with h | h <;>
        obtain ⟨i, j, x, y, hsum, htail, hchild, hxy⟩ := conv_eq_coe h
      · exact assemble .C .U false 0 i j x y htail hchild hsum (by rw [show Bool.toNat false = 0 from rfl, add_zero]; exact hxy)
          (by simp) (fun _ => rfl) rfl (by simp) (fun _ => trivial)
      · exact assemble .C .C false 1 i j x y htail hchild hsum (by rw [show Bool.toNat false = 0 from rfl, add_zero]; exact hxy)
          (by simp) (fun _ => rfl) rfl (by simp [St.μ]) (fun _ => trivial)
    · obtain ⟨x, hconv, hx⟩ := add1_eq_coe h
      obtain ⟨i, j, x', y, hsum, htail, hchild, hxy⟩ := conv_eq_coe hconv
      exact assemble .P .P true 0 i j x' y htail hchild hsum (by simp; omega)
        (fun _ => ⟨rfl, rfl, rfl⟩) (by simp) rfl (by simp) (fun _ => trivial)

/-- 合并一步的完备性。 -/
theorem merge_complete {w : RTree} {cs : List RTree}
    (hw : Correct w) (hcs : ListCorrect cs)
    (s : St) (p : PSel (w :: cs)) (hv : pvalid p) (hs : pstateOK s p) :
    (pscore p : WithBot ℕ) ≤
      merge (dp w) (dpChildren cs) s (pconflict s.μ p) := by
  cases p with
  | cons sel rest hd =>
    obtain ⟨hsv, hrv, hhere⟩ := hv
    -- 子节点状态 ks 与尾部状态 ts 的确定
    by_cases hh : hd = true
    · -- 选中边 w：s = C，子节点 P，尾部 P，收费 0，分数 +1
      obtain ⟨hcm, hrest⟩ := hhere hh
      have hsC : s = St.C := by
        cases s with
        | U => simp [pstateOK, PSel.hasSel, hh] at hs
        | P => simp [pstateOK, PSel.hasSel, hh] at hs
        | C => rfl
      subst hsC
      have h1 := hcs.2 St.P rest hrv hrest
      have h2 := hw.2 St.P sel hsv hcm
      have hconf : pconflict St.C.μ (PSel.cons sel rest hd)
          = pconflict St.P.μ rest + conflict St.P.parent sel + 0 := by
        show (if St.C.μ && !hd && sel.childMatched then 1 else 0)
            + conflict hd sel + pconflict St.C.μ rest = _
        simp [hh, hcm, St.μ, St.parent]
        omega
      rw [hconf]
      unfold merge
      refine le_trans ?_ (le_amax_right _ _ _)
      show ((score sel + pscore rest + hd.toNat : ℕ) : WithBot ℕ)
          ≤ add1 (conv 0 (dpChildren cs St.P) (dp w St.P))
            (pconflict St.P.μ rest + conflict St.P.parent sel + 0)
      unfold add1
      have hle : dpChildren cs St.P (pconflict St.P.μ rest)
          + dp w St.P (conflict St.P.parent sel)
          ≤ conv 0 (dpChildren cs St.P) (dp w St.P)
            (pconflict St.P.μ rest + conflict St.P.parent sel + 0) :=
        le_conv (by omega) _ _
      have hscore : ((score sel + pscore rest + hd.toNat : ℕ) : WithBot ℕ)
          = (pscore rest : WithBot ℕ) + (score sel : WithBot ℕ) + 1 := by
        rw [hh]; simp; push_cast; ring
      rw [hscore]
      exact add_le_add (add_le_add h1 h2) le_rfl |>.trans
        (add_le_add hle le_rfl)
    · have hhere_false : hd = false :=
        Bool.eq_false_iff.mpr (by simpa using hh)
      subst hhere_false
      -- 子节点状态：childMatched 则 C，否则 U；尾部状态 = s
      have hrest : pstateOK s rest := by
        cases s <;> simpa [pstateOK, PSel.hasSel] using hs
      have h1 := hcs.2 s rest hrv hrest
      by_cases hcm : sel.childMatched = true
      · have h2 := hw.2 St.C sel hsv hcm
        have hcharge : (if s.μ && !(false) && sel.childMatched then 1 else 0)
            = if s = St.U then 0 else 1 := by
          cases s <;> simp [St.μ, hcm]
        have hconf : pconflict s.μ (PSel.cons sel rest false)
            = pconflict s.μ rest + conflict St.C.parent sel
              + (if s = St.U then 0 else 1) := by
          show (if s.μ && !(false) && sel.childMatched then 1 else 0)
              + conflict false sel + pconflict s.μ rest = _
          rw [hcharge]; simp [St.parent]; omega
        rw [hconf]
        have hle : dpChildren cs s (pconflict s.μ rest)
            + dp w St.C (conflict St.C.parent sel)
            ≤ conv (if s = St.U then 0 else 1) (dpChildren cs s) (dp w St.C)
              (pconflict s.μ rest + conflict St.C.parent sel
                + (if s = St.U then 0 else 1)) :=
          le_conv (by omega) _ _
        have hscore : ((pscore (PSel.cons sel rest false) : ℕ) : WithBot ℕ)
            = (pscore rest : WithBot ℕ) + (score sel : WithBot ℕ) := by
          show ((score sel + pscore rest + Bool.toNat false : ℕ) : WithBot ℕ) = _
          simp; push_cast; ring
        cases s with
        | U =>
          unfold merge
          refine le_trans ?_ (le_amax_right _ _ _)
          rw [hscore]
          exact (add_le_add h1 h2).trans hle
        | P =>
          unfold merge
          refine le_trans ?_ (le_amax_right _ _ _)
          rw [hscore]
          exact (add_le_add h1 h2).trans hle
        | C =>
          unfold merge
          refine le_trans ?_ (le_trans (le_amax_right _ _ _)
            (le_amax_left _ _ _))
          rw [hscore]
          exact (add_le_add h1 h2).trans hle
      · have hcm' : sel.childMatched = false :=
          Bool.eq_false_iff.mpr (by simpa using hcm)
        have h2 := hw.2 St.U sel hsv hcm'
        have hconf : pconflict s.μ (PSel.cons sel rest false)
            = pconflict s.μ rest + conflict St.U.parent sel + 0 := by
          show (if s.μ && !(false) && sel.childMatched then 1 else 0)
              + conflict false sel + pconflict s.μ rest = _
          simp [hcm', St.parent]; omega
        rw [hconf]
        have hle : dpChildren cs s (pconflict s.μ rest)
            + dp w St.U (conflict St.U.parent sel)
            ≤ conv 0 (dpChildren cs s) (dp w St.U)
              (pconflict s.μ rest + conflict St.U.parent sel + 0) :=
          le_conv (by omega) _ _
        have hscore : ((pscore (PSel.cons sel rest false) : ℕ) : WithBot ℕ)
            = (pscore rest : WithBot ℕ) + (score sel : WithBot ℕ) := by
          show ((score sel + pscore rest + Bool.toNat false : ℕ) : WithBot ℕ) = _
          simp; push_cast; ring
        cases s with
        | U =>
          unfold merge
          refine le_trans ?_ (le_amax_left _ _ _)
          rw [hscore]
          exact (add_le_add h1 h2).trans hle
        | P =>
          unfold merge
          refine le_trans ?_ (le_amax_left _ _ _)
          rw [hscore]
          exact (add_le_add h1 h2).trans hle
        | C =>
          unfold merge
          refine le_trans ?_ (le_trans (le_amax_left _ _ _)
            (le_amax_left _ _ _))
          rw [hscore]
          exact (add_le_add h1 h2).trans hle

/-- 子节点列表 DP 的正确性（对列表归纳，用各子树的正确性）。 -/
theorem dpChildren_correct (cs : List RTree)
    (hIH : ∀ w ∈ cs, Correct w) : ListCorrect cs := by
  induction cs with
  | nil =>
    constructor
    · intro s b m h
      unfold dpChildren init at h
      by_cases hb : b = 0 ∧ s ≠ St.C
      · rw [if_pos hb] at h
        refine ⟨PSel.nil, trivial, ?_, hb.1.symm, ?_⟩
        · cases s with
          | U => rfl
          | P => rfl
          | C => exact absurd rfl hb.2
        · show (0 : ℕ) = m
          have h' : m = 0 := by simpa using h.symm
          omega
      · rw [if_neg hb] at h
        exact absurd h (by simp)
    · intro s p _ hs
      obtain ⟨⟩ := p
      cases s with
      | U => exact le_rfl
      | P => exact le_rfl
      | C => simp [pstateOK, PSel.hasSel] at hs
  | cons w cs ih =>
    have hw : Correct w := hIH w (by simp)
    have hcs : ListCorrect cs := ih (fun x hx => hIH x (List.mem_cons_of_mem w hx))
    constructor
    · intro s b m h
      unfold dpChildren at h
      exact merge_sound hw hcs h
    · intro s p hv hs
      unfold dpChildren
      exact merge_complete hw hcs s p hv hs

/-- **§2 DP 正确性**：三状态数组恰为各状态精确预算下的最优分数。 -/
theorem dp_correct : ∀ t : RTree, Correct t
  | .node cs => by
    have ih : ∀ w ∈ cs, Correct w := fun w _ => dp_correct w
    have hcs := dpChildren_correct cs ih
    constructor
    · intro s b m h
      unfold dp at h
      obtain ⟨p, hpv, hps, hpc, hpx⟩ := hcs.1 s b m h
      refine ⟨Sel.node p, hpv, ?_, ?_, hpx⟩
      · cases s <;> exact hps
      · show pconflict (s.parent || p.hasSel) p = b
        have : (s.parent || p.hasSel) = s.μ := by
          cases s <;> unfold pstateOK at hps <;> simp [St.parent, St.μ, hps]
        rw [this]; exact hpc
    · intro s sel hv hs
      obtain ⟨p⟩ := sel
      have hps : pstateOK s p := by cases s <;> exact hs
      have h := hcs.2 s p hv hps
      have hconf : conflict s.parent (Sel.node p) = pconflict s.μ p := by
        show pconflict (s.parent || p.hasSel) p = pconflict s.μ p
        congr 1
        cases s <;> unfold pstateOK at hps <;> simp [St.parent, St.μ, hps]
      unfold dp
      rwa [hconf]
termination_by t => sizeOf t
decreasing_by
  simp_wf
  exact lt_of_lt_of_le (List.sizeOf_lt_of_mem ‹_›) (Nat.le_add_left _ _)

/-- 原文 (3)：aim(T,k) = max_{b<k} max(U_r[b], C_r[b])。 -/
def aim (t : RTree) (k : ℕ) : ℕ :=
  WithBot.unbotD 0 ((Finset.range k).sup
    (fun b => max (dp t St.U b) (dp t St.C b)))

/-- aim 的语义：冲突数 < k 的合法选择的最大分数。 -/
theorem aim_spec (t : RTree) (k : ℕ) :
    (∀ sel : Sel t, valid sel → conflict false sel < k →
        score sel ≤ aim t k) ∧
    (aim t k = 0 ∨ ∃ sel : Sel t, valid sel ∧
        conflict false sel < k ∧ score sel = aim t k) := by
  constructor
  · intro sel hv hconf
    by_cases hcm : sel.childMatched = true
    · have h := (dp_correct t).2 St.C sel hv hcm
      have hle : (score sel : WithBot ℕ) ≤ (Finset.range k).sup
          (fun b => max (dp t St.U b) (dp t St.C b)) :=
        le_trans (le_trans h (le_max_right _ _))
          (Finset.le_sup (b := conflict false sel) (f := fun b => max (dp t St.U b) (dp t St.C b)) (Finset.mem_range.mpr hconf))
      unfold aim
      cases hsup : (Finset.range k).sup
          (fun b => max (dp t St.U b) (dp t St.C b)) with
      | bot => simp [hsup] at hle
      | coe m =>
        simp [WithBot.unbotD, hsup] at hle ⊢
        exact WithBot.coe_le_coe.mp hle
    · have hcm' : sel.childMatched = false :=
        Bool.eq_false_iff.mpr (by simpa using hcm)
      have h := (dp_correct t).2 St.U sel hv hcm'
      have hle : (score sel : WithBot ℕ) ≤ (Finset.range k).sup
          (fun b => max (dp t St.U b) (dp t St.C b)) :=
        le_trans (le_trans h (le_max_left _ _))
          (Finset.le_sup (b := conflict false sel) (f := fun b => max (dp t St.U b) (dp t St.C b)) (Finset.mem_range.mpr hconf))
      unfold aim
      cases hsup : (Finset.range k).sup
          (fun b => max (dp t St.U b) (dp t St.C b)) with
      | bot => simp [hsup] at hle
      | coe m =>
        simp [WithBot.unbotD, hsup] at hle ⊢
        exact WithBot.coe_le_coe.mp hle
  · by_cases hk : k = 0
    · left; simp [aim, hk]
    · obtain ⟨b, hb, hsup⟩ := Finset.exists_mem_eq_sup (Finset.range k)
        ⟨0, Finset.mem_range.mpr (Nat.pos_of_ne_zero hk)⟩
        (fun b => max (dp t St.U b) (dp t St.C b))
      rw [Finset.mem_range] at hb
      cases hmax : max (dp t St.U b) (dp t St.C b) with
      | bot =>
        left
        unfold aim
        rw [hsup, hmax]
        rfl
      | coe m =>
        right
        have haim : aim t k = m := by
          unfold aim
          rw [hsup, hmax]
          rfl
        rcases amax_eq_coe (A := dp t St.U) (B := dp t St.C) hmax with h | h
        · obtain ⟨sel, hv, hs, hc, hscore⟩ := (dp_correct t).1 St.U b m h
          exact ⟨sel, hv, by show conflict St.U.parent sel < k; rw [hc]; exact hb, by rw [hscore, haim]⟩
        · obtain ⟨sel, hv, hs, hc, hscore⟩ := (dp_correct t).1 St.C b m h
          exact ⟨sel, hv, by show conflict St.C.parent sel < k; rw [hc]; exact hb, by rw [hscore, haim]⟩

/-- 森林版（§3 末段）：各树根数组合并、无新冲突收费，
即子节点列表的 U 状态最大值。 -/
def forestAim (cs : List RTree) (k : ℕ) : ℕ :=
  WithBot.unbotD 0 ((Finset.range k).sup (fun b => dpChildren cs St.U b))

theorem forestAim_spec (cs : List RTree) (k : ℕ) :
    (∀ p : PSel cs, pvalid p → p.hasSel = false →
        pconflict false p < k → pscore p ≤ forestAim cs k) ∧
    (forestAim cs k = 0 ∨ ∃ p : PSel cs, pvalid p ∧ p.hasSel = false ∧
        pconflict false p < k ∧ pscore p = forestAim cs k) := by
  have hcs := dpChildren_correct cs (fun w _ => dp_correct w)
  constructor
  · intro p hv hsel hconf
    have h := hcs.2 St.U p hv hsel
    have hle : (pscore p : WithBot ℕ) ≤ (Finset.range k).sup
        (fun b => dpChildren cs St.U b) :=
      le_trans h (Finset.le_sup (b := pconflict false p)
        (f := fun b => dpChildren cs St.U b) (Finset.mem_range.mpr hconf))
    unfold forestAim
    cases hsup : (Finset.range k).sup (fun b => dpChildren cs St.U b) with
    | bot => simp [hsup] at hle
    | coe m =>
      simp [WithBot.unbotD, hsup] at hle ⊢
      exact WithBot.coe_le_coe.mp hle
  · by_cases hk : k = 0
    · left; simp [forestAim, hk]
    · obtain ⟨b, hb, hsup⟩ := Finset.exists_mem_eq_sup (Finset.range k)
        ⟨0, Finset.mem_range.mpr (Nat.pos_of_ne_zero hk)⟩
        (fun b => dpChildren cs St.U b)
      rw [Finset.mem_range] at hb
      cases hval : dpChildren cs St.U b with
      | bot =>
        left
        unfold forestAim
        rw [hsup, hval]
        rfl
      | coe m =>
        right
        have haim : forestAim cs k = m := by
          unfold forestAim
          rw [hsup, hval]
          rfl
        obtain ⟨p, hv, hs, hc, hscore⟩ := hcs.1 St.U b m hval
        exact ⟨p, hv, hs, by show pconflict St.U.μ p < k; rw [hc]; exact hb, by rw [hscore, haim]⟩

end Tam
