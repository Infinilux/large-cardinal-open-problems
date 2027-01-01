/-
强等稳定代入反例（原文 §3）之四：代入 K₂（真孪生）破坏等稳定性。
把 G 的顶点 e₀ 代入 K₂：新图顶点为 Option W，none 与 some e₀ 是
相邻的真孪生，外部邻居与 e₀ 相同，其余顶点 some x 保持原邻接。
在接口假设（含区分边关系 heq：2x_e + x_f = 1）下证代入图不等稳定，
并组装主定理：存在强等稳定图 G 与 K₂，代入后不等稳定。
-/
import SePotential

open Finset SimpleGraph

namespace Se

variable {W : Type*} [Fintype W] [DecidableEq W] {G : SimpleGraph W}

/-- 代入投影：none 与 some e₀ 都映到 e₀，其余 some x 映到 x。 -/
def seπ (e₀ : W) : Option W → W := fun a => a.getD e₀

@[simp] theorem seπ_none (e₀ : W) : seπ e₀ none = e₀ := rfl
@[simp] theorem seπ_some (e₀ x : W) : seπ e₀ (some x) = x := rfl

/-- 把 G 的顶点 e₀ 代入 K₂ 得到的图（真孪生 none、some e₀）。 -/
def SeSubst (G : SimpleGraph W) (e₀ : W) : SimpleGraph (Option W) where
  Adj a b := a ≠ b ∧ (seπ e₀ a = seπ e₀ b ∨ G.Adj (seπ e₀ a) (seπ e₀ b))
  symm := ⟨fun a b h => ⟨h.1.symm, h.2.elim (fun he => Or.inl he.symm)
    (fun hadj => Or.inr hadj.symm)⟩⟩
  loopless := ⟨fun a h => h.1 rfl⟩

theorem se_subst_adj_none_some {e₀ x : W} :
    (SeSubst G e₀).Adj none (some x) ↔ x = e₀ ∨ G.Adj e₀ x := by
  constructor
  · rintro ⟨-, h | h⟩
    · exact Or.inl h.symm
    · exact Or.inr h
  · intro h
    refine ⟨by simp, ?_⟩
    rcases h with rfl | h
    · exact Or.inl rfl
    · exact Or.inr h

theorem se_subst_adj_some_some {e₀ x y : W} :
    (SeSubst G e₀).Adj (some x) (some y) ↔ x ≠ y ∧ G.Adj x y := by
  constructor
  · rintro ⟨hne, h | h⟩
    · simp only [seπ_some] at h
      exact (hne (by rw [h])).elim
    · exact ⟨fun hxy => hne (by rw [hxy]), h⟩
  · rintro ⟨hne, h⟩
    exact ⟨by simp [hne], Or.inr h⟩

/-- M 极大独立时，some '' M 在代入图中极大独立（无论 e₀ 是否在 M 中）。 -/
theorem se_subst_maximal_some {e₀ : W} {M : Finset W}
    (hM : Maximal G.IsIndepSet (M : Set W)) :
    Maximal (SeSubst G e₀).IsIndepSet ((M.image some : Finset (Option W)) : Set (Option W)) := by
  classical
  rw [se_maximalIndep_iff] at hM ⊢
  constructor
  · intro a ha b hb hab hadj
    simp only [Finset.coe_image, Finset.mem_coe, Set.mem_image] at ha hb
    obtain ⟨x, hxM, rfl⟩ := ha
    obtain ⟨y, hyM, rfl⟩ := hb
    rw [se_subst_adj_some_some] at hadj
    exact hM.1 (by simpa using hxM) (by simpa using hyM) hadj.1 hadj.2
  · intro v hv
    rcases v with - | x
    · by_cases he₀ : e₀ ∈ M
      · exact ⟨some e₀, Finset.mem_image.mpr ⟨e₀, he₀, rfl⟩,
          se_subst_adj_none_some.mpr (Or.inl rfl)⟩
      · obtain ⟨u, huM, hadj⟩ := hM.2 e₀ he₀
        exact ⟨some u, Finset.mem_image.mpr ⟨u, huM, rfl⟩,
          se_subst_adj_none_some.mpr (Or.inr hadj)⟩
    · have hxM : x ∉ M := fun h => hv (Finset.mem_image.mpr ⟨x, h, rfl⟩)
      obtain ⟨u, huM, hadj⟩ := hM.2 x hxM
      exact ⟨some u, Finset.mem_image.mpr ⟨u, huM, rfl⟩,
        se_subst_adj_some_some.mpr ⟨hadj.ne, hadj⟩⟩

/-- M 极大独立且 e₀ ∈ M 时，用孪生 none 替换 some e₀ 仍极大独立。 -/
theorem se_subst_maximal_none {e₀ : W} {M : Finset W}
    (hM : Maximal G.IsIndepSet (M : Set W)) (he₀ : e₀ ∈ M) :
    Maximal (SeSubst G e₀).IsIndepSet
      ((insert none ((M.erase e₀).image some) : Finset (Option W)) : Set (Option W)) := by
  classical
  rw [se_maximalIndep_iff] at hM ⊢
  have hπM : ∀ a ∈ insert none ((M.erase e₀).image some), seπ e₀ a ∈ M := by
    intro a ha
    simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_erase] at ha
    rcases ha with rfl | ⟨x, ⟨-, hxM⟩, rfl⟩
    · simpa using he₀
    · simpa using hxM
  constructor
  · intro a ha b hb hab hadj
    simp only [Finset.mem_coe] at ha hb
    have haM := hπM a ha
    have hbM := hπM b hb
    rcases hadj.2 with heq | hadjG
    · -- 投影相同而 a ≠ b 只可能是一对孪生，但 some e₀ 不在此集中。
      apply hab
      rcases a with - | x <;> rcases b with - | y
      · rfl
      · simp only [seπ_none, seπ_some] at heq
        simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_erase] at hb
        rcases hb with h | ⟨z, ⟨hz, -⟩, hzy⟩
        · simp at h
        · exact absurd ((Option.some.inj hzy).trans heq.symm) hz
      · simp only [seπ_none, seπ_some] at heq
        simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_erase] at ha
        rcases ha with h | ⟨z, ⟨hz, -⟩, hzx⟩
        · simp at h
        · exact absurd ((Option.some.inj hzx).trans heq) hz
      · simp only [seπ_some] at heq
        rw [heq]
    · exact hM.1 (by simpa using haM) (by simpa using hbM)
        (fun h => hadjG.ne h) hadjG
  · intro v hv
    rcases v with - | x
    · exact absurd (Finset.mem_insert_self none _) hv
    · by_cases hx : x = e₀
      · rw [hx]
        exact ⟨none, Finset.mem_insert_self none _, ⟨by simp, Or.inl rfl⟩⟩
      · have hxM : x ∉ M := fun h => hv (Finset.mem_insert_of_mem
          (Finset.mem_image.mpr ⟨x, Finset.mem_erase.mpr ⟨hx, h⟩, rfl⟩))
        obtain ⟨u, huM, hadj⟩ := hM.2 x hxM
        by_cases hu : u = e₀
        · rw [hu] at hadj
          exact ⟨none, Finset.mem_insert_self none _,
            ⟨by simp, Or.inr hadj⟩⟩
        · exact ⟨some u, Finset.mem_insert_of_mem
            (Finset.mem_image.mpr ⟨u, Finset.mem_erase.mpr ⟨hu, huM⟩, rfl⟩),
            se_subst_adj_some_some.mpr ⟨hadj.ne, hadj⟩⟩

/-- 代入图的 normal weighting：两孪生权重相等，收缩得 G 的 normal weighting。 -/
theorem se_subst_contract {e₀ : W} {M : Finset W}
    (hM : Maximal G.IsIndepSet (M : Set W)) (he₀ : e₀ ∈ M)
    {x' : Option W → ℝ} (hx' : SeNormal (SeSubst G e₀) x') :
    ∃ x : W → ℝ, SeNormal G x ∧ x e₀ = x' none ∧ x' (some e₀) = x e₀ ∧
      ∀ w ≠ e₀, x w = x' (some w) := by
  classical
  have hsum1 : ∑ a ∈ M.image some, x' a = 1 := hx'.2 _ (se_subst_maximal_some hM)
  have hsum2 : ∑ a ∈ insert none ((M.erase e₀).image some), x' a = 1 :=
    hx'.2 _ (se_subst_maximal_none hM he₀)
  rw [Finset.sum_image (fun x _ y _ h => Option.some.inj h)] at hsum1
  have hnone : none ∉ (M.erase e₀).image some := by
    simp
  rw [Finset.sum_insert hnone,
    Finset.sum_image (fun x _ y _ h => Option.some.inj h)] at hsum2
  have hsplit : ∑ w ∈ M, x' (some w) =
      x' (some e₀) + ∑ w ∈ M.erase e₀, x' (some w) :=
    (Finset.add_sum_erase M (fun w => x' (some w)) he₀).symm
  have htwin : x' (some e₀) = x' none := by linarith
  refine ⟨fun w => if w = e₀ then x' none else x' (some w), ⟨?_, ?_⟩,
    by simp, by simp [htwin], fun w hw => by simp [hw]⟩
  · intro w
    by_cases hw : w = e₀ <;> simp [hw, hx'.1]
  · intro N hN
    have hterm : ∀ w ∈ N, (if w = e₀ then x' none else x' (some w)) = x' (some w) := by
      intro w _
      by_cases hw : w = e₀
      · simp [hw, htwin]
      · simp [hw]
    rw [Finset.sum_congr rfl hterm,
      ← Finset.sum_image (fun x _ y _ h => Option.some.inj h)]
    exact hx'.2 _ (se_subst_maximal_some hN)

universe uV

variable {V : Type uV} [Fintype V] [DecidableEq V] {H : SimpleGraph V}
  [DecidableRel H.Adj]

/-- 原文 §3：代入图不等稳定（在 heq 接口假设下）。
{e', e'', f} 非独立集，但每个 normal weighting 下权重恒为 1。 -/
theorem se_subst_not_equistable (hcubic : ∀ v, H.degree v = 3)
    {e f : Sym2 V} (he : e ∈ H.edgeFinset) (hf : f ∈ H.edgeFinset) (hef : e ≠ f)
    (heq : ∀ x : Sym2 V → ℝ,
      (∀ v, ∑ u ∈ H.neighborFinset v, x s(v, u) = 1) → 2 * x e + x f = 1) :
    ¬ SeEquistable (SeSubst (SeG H) ⟨e, he⟩) := by
  classical
  rintro ⟨x', hx'normal, hx'eq⟩
  set e₀ : SeEdge H := ⟨e, he⟩ with he₀def
  set f₀ : SeEdge H := ⟨f, hf⟩ with hf₀def
  have hef₀ : f₀ ≠ e₀ := fun h => hef (congrArg Subtype.val h).symm
  -- 含 e₀ 的极大独立集：e 的一个端点处的星。
  obtain ⟨a, b, hadj, heq_e⟩ := se_edge_exists (e := e₀)
  have he₀star : e₀ ∈ SeStar H a := se_mem_star.mpr (heq_e ▸ Sym2.mem_mk_left a b)
  obtain ⟨x, hxnormal, hxe₀, htwin, hxother⟩ :=
    se_subst_contract (se_star_maximal hcubic a) he₀star hx'normal
  -- 把 x 延拓到所有 Sym2 V，验证 heq 的星和条件。
  set xt : Sym2 V → ℝ := fun s => if h : s ∈ H.edgeFinset then x ⟨s, h⟩ else 0 with hxtdef
  have hxtedge : ∀ g : SeEdge H, xt g.1 = x g := by
    intro g
    show (if h : g.1 ∈ H.edgeFinset then x ⟨g.1, h⟩ else 0) = x g
    rw [dif_pos g.2]
  have hstar : ∀ v, ∑ u ∈ H.neighborFinset v, xt s(v, u) = 1 := by
    intro v
    rw [← se_star_sum_eq_neighbor_sum v xt]
    have hterm : ∀ g ∈ SeStar H v, xt g.1 = x g := fun g _ => hxtedge g
    rw [Finset.sum_congr rfl hterm]
    exact hxnormal.2 _ (se_star_maximal hcubic v)
  have hweight : 2 * x e₀ + x f₀ = 1 := by
    have h := heq xt hstar
    rwa [hxtedge e₀, hxtedge f₀] at h
  -- {e', e'', f} 权重为 1 却非独立集，与等稳定矛盾。
  set T : Finset (Option (SeEdge H)) := {none, some e₀, some f₀} with hTdef
  have hTsum : ∑ t ∈ T, x' t = 1 := by
    have h1 : (none : Option (SeEdge H)) ∉ ({some e₀, some f₀} : Finset _) := by simp
    have h2 : (some e₀ : Option (SeEdge H)) ∉ ({some f₀} : Finset _) := by
      simp [hef₀.symm]
    rw [hTdef, Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_singleton,
      ← hxe₀, htwin, ← hxother f₀ hef₀]
    linarith
  have hTmax := hx'eq T hTsum
  have hadjT : (SeSubst (SeG H) e₀).Adj none (some e₀) :=
    se_subst_adj_none_some.mpr (Or.inl rfl)
  exact hTmax.1 (by simp [hTdef]) (by simp [hTdef]) (by simp) hadjT

/-- 主定理组装（接口假设下）：存在强等稳定图 G 与 K₂，
把 K₂ 代入 G 的一个顶点后所得图不等稳定。 -/
theorem se_main (hcubic : ∀ v, H.degree v = 3)
    (htri : ∀ a b c, H.Adj a b → H.Adj b c → H.Adj a c → False)
    (hconn : H.Connected)
    (hcut : ∀ U : Finset V, U.Nonempty → U ≠ Finset.univ →
      (H.induce (U : Set V)).Connected →
      (∃ col : V → Bool, ∀ u ∈ U, ∀ v ∈ U, H.Adj u v → col u ≠ col v) →
      StrongEquistability.cutCount H U ≤ 3 → ∃ a, U = {a})
    (hzero : ∀ φ : V → ℝ, ∀ S : Finset (Sym2 V), #S ≤ 3 →
      (∀ u v, H.Adj u v → φ u + φ v = if s(u, v) ∈ S then 1 else 0) →
      ∃ z, φ z = 0)
    {e f : Sym2 V} (he : e ∈ H.edgeFinset) (hf : f ∈ H.edgeFinset) (hef : e ≠ f)
    (heq : ∀ x : Sym2 V → ℝ,
      (∀ v, ∑ u ∈ H.neighborFinset v, x s(v, u) = 1) → 2 * x e + x f = 1) :
    ∃ (W : Type uV) (_ : Fintype W) (_ : DecidableEq W) (G : SimpleGraph W) (e₀ : W),
      SeStronglyEquistable G ∧
      SeStronglyEquistable (⊤ : SimpleGraph Bool) ∧
      ¬ SeEquistable (SeSubst G e₀) :=
  ⟨SeEdge H, inferInstance, inferInstance, SeG H, ⟨e, he⟩,
    se_strongly hcubic htri hconn hcut hzero, se_k2_strongly,
    se_subst_not_equistable hcubic he hf hef heq⟩

end Se
