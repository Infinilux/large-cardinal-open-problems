/-
  网格概率度量维数整题组装（GridProbabilisticDimension.md）。

  覆盖原文全部结论：
  * Proof I：equalizer 分类、顶点与边分辨族相同（GpdGeom）；
  * Proof II：矩阵直和分解计数 E/I/H（GpdMatrix）、支撑压缩与
    式 (1)(2)（GpdSupport）；
  * Proof III：混合分辨 = 顶点分辨 + 跨两轴（GpdGeom）；
  * Proof IV：式 (3) 期望的计数形式与退化路径（GpdExpect）；
    期望恒等式本身为 Geneson–Lu–Worley 定理 3.1，原文引用，
    pdim 按式 (3) 计数形式定义（见 GpdDefs）。
  已有 GpdEqualizer 的欧氏构型部分非原文结论，文件头已明示。
-/
import GpdGeom
import GpdMatrix
import GpdSupport
import GpdExpect

open Finset Polynomial
open scoped Classical

namespace Gpd

/-- 式 (1)：顶点分辨多项式。 -/
theorem genPoly_vRes {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) :
    genPoly (univ.filter (vRes (a := a) (b := b))) = Rpoly a b :=
  genPoly_resolving ha hb (fun r s hr hs => Hpoly_eq_gen hr hs) vRes
    (fun S => vRes_iff ha hb S)

/-- 式 (1)：边分辨多项式与顶点相同。 -/
theorem genPoly_eRes {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) :
    genPoly (univ.filter (eRes (a := a) (b := b))) = Rpoly a b :=
  genPoly_resolving ha hb (fun r s hr hs => Hpoly_eq_gen hr hs) eRes
    (fun S => eRes_iff ha hb S)

/-- 顶点与边分辨族相同。 -/
theorem vRes_eq_eRes {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (S : Finset (Vtx a b)) :
    vRes S ↔ eRes S := by
  rw [vRes_iff ha hb, eRes_iff ha hb]

/-- 式 (2)：混合分辨多项式。 -/
theorem genPoly_mRes {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) :
    genPoly (univ.filter (mRes (a := a) (b := b))) = Rmpoly a b := by
  refine genPoly_mixed ha hb (fun r s hr hs => Hpoly_eq_gen hr hs) mRes (fun S => ?_)
  rw [mRes_iff ha hb, vRes_iff ha hb]
  constructor
  · rintro ⟨⟨-, hsame, hrev, -⟩, hx, hy⟩
    exact ⟨⟨hx, hy⟩, hsame, hrev⟩
  · rintro ⟨⟨hx, hy⟩, hsame, hrev⟩
    refine ⟨⟨Or.inl hx, hsame, hrev, ?_⟩, hx, hy⟩
    rintro (⟨c, hc0, hca, hc⟩ | ⟨c, hc0, hcb, hc⟩)
    · obtain ⟨w, hw, hw0⟩ := hx.1
      obtain ⟨v, hv, hv1⟩ := hx.2
      have := hc w hw
      have := hc v hv
      omega
    · obtain ⟨w, hw, hw0⟩ := hy.1
      obtain ⟨v, hv, hv1⟩ := hy.2
      have := hc w hw
      have := hc v hv
      omega

/-- 式 (3)：pdim(G) = L_n(R)。 -/
theorem pdimV_eq {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) :
    pdimV a b = Lpoly (a * b) (Rpoly a b) := by
  have h := pdimOf_eq_Lpoly (vRes (a := a) (b := b)) (Rpoly a b) (genPoly_vRes ha hb)
  rwa [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at h

/-- 式 (3)：pdim_e(G) = L_n(R)。 -/
theorem pdimE_eq {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) :
    pdimE a b = Lpoly (a * b) (Rpoly a b) := by
  have h := pdimOf_eq_Lpoly (eRes (a := a) (b := b)) (Rpoly a b) (genPoly_eRes ha hb)
  rwa [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at h

/-- 式 (3)：pdim_m(G) = L_n(R_m)。 -/
theorem pdimM_eq {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) :
    pdimM a b = Lpoly (a * b) (Rmpoly a b) := by
  have h := pdimOf_eq_Lpoly (mRes (a := a) (b := b)) (Rmpoly a b) (genPoly_mRes ha hb)
  rwa [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at h

/-- 原文主结论：pdim = pdim_e。 -/
theorem pdimV_eq_pdimE {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) :
    pdimV a b = pdimE a b := by
  rw [pdimV_eq ha hb, pdimE_eq ha hb]

end Gpd
