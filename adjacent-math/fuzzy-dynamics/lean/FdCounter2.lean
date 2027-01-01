import FdCounter

/-! Problem 6.1(b) 反例续：紧集超空间敏感（原文 §2）。 -/
namespace FdCounter
open Set Metric
open EndographStrongSensitivity
noncomputable section

theorem dist_le_two (p q : Pt) : dist p q ≤ 2 := by
  rw [dist_eq]; unfold fdDist
  have h := rho_le_add p q
  split <;> linarith [a_le p.t, a_le q.t]

theorem bounded_univ : Bornology.IsBounded (univ : Set Pt) :=
  Metric.isBounded_iff.mpr ⟨2, fun p _ q _ => dist_le_two p q⟩

theorem haus_fin {s t : Set Pt} (hs : s.Nonempty) (ht : t.Nonempty) :
    hausdorffEDist s t ≠ ⊤ :=
  hausdorffEDist_ne_top_of_nonempty_of_bounded hs ht
    (bounded_univ.subset (subset_univ s)) (bounded_univ.subset (subset_univ t))

/-- 扰动：活跃的类型 M 点把坐标 n+t 改为 v。 -/
def pert (M n : ℕ) (v : Bool) (p : Pt) : Pt :=
  if p.i + 1 = M ∧ r (n + p.t) = M then
    ⟨p.i, p.b, p.t, Function.update p.x (n + p.t) v⟩
  else p

theorem pert_dist {M n : ℕ} (hn : 1 ≤ n) (v : Bool) (p : Pt) :
    dist p (pert M n v p) ≤ a p.t * (1/2) ^ (n + p.t + 1) := by
  unfold pert
  split
  · have hsym : sym p = sym ⟨p.i, p.b, p.t, Function.update p.x (n + p.t) v⟩ := by
      unfold sym
      by_cases h1 : r p.t > p.i + 1
      · rw [if_pos h1, if_pos h1]
      · by_cases h2 : r p.t < p.i + 1
        · rw [if_neg h1, if_pos h2, if_neg h1, if_pos h2]
        · rw [if_neg h1, if_neg h2, if_neg h1, if_neg h2]
          have hne : n + p.t ≠ p.t := by omega
          dsimp only
          by_cases hx : p.x p.t <;> simp [hx, Function.update, Ne.symm hne, show n ≠ 0 by omega]
    rw [dist_eq]; unfold fdDist
    rw [if_pos hsym, zero_add]
    have hr : rho p ⟨p.i, p.b, p.t, Function.update p.x (n + p.t) v⟩
        = a p.t * D p.x (Function.update p.x (n + p.t) v) :=
      rho_of_same ⟨rfl, rfl, rfl⟩
    rw [hr]
    exact mul_le_mul_of_nonneg_left (D_update_le p.x (n + p.t) v) (a_pos _).le
  · rw [dist_self]
    exact mul_nonneg (a_pos _).le (by positivity)

/-- 原文 §2：(K(X), f̄) 敏感，敏感常数 1/4。 -/
theorem hyperspace_sensitive :
    ∃ η : ℝ, 0 < η ∧ ∀ K : Set Pt, K.Nonempty → IsCompact K → ∀ δ > 0,
      ∃ L : Set Pt, L.Nonempty ∧ IsCompact L ∧ hausdorffDist K L < δ ∧
        ∃ n : ℕ, η < hausdorffDist (f^[n] '' K) (f^[n] '' L) := by
  refine ⟨1/4, by norm_num, ?_⟩
  intro K hKne hK δ hδ
  -- 有限 δ/3 网 H ⊆ K
  obtain ⟨t, htcover⟩ := hK.elim_finite_subcover
    (fun x : K => Metric.ball x.1 (δ / 3))
    (fun x => Metric.isOpen_ball)
    (fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (by linarith)⟩)
  set H : Set Pt := (fun x : K => x.1) '' ↑t with hHdef
  have hHfin : H.Finite := t.finite_toSet.image _
  have hHK : H ⊆ K := by rintro p ⟨x, _, rfl⟩; exact x.2
  have hHne : H.Nonempty := by
    obtain ⟨x, hx⟩ := hKne
    obtain ⟨y, hy⟩ := mem_iUnion.mp (htcover hx)
    obtain ⟨hyt, -⟩ := mem_iUnion.mp hy
    exact ⟨y.1, ⟨y, hyt, rfl⟩⟩
  have hHdist : hausdorffDist H K ≤ δ / 3 := by
    apply hausdorffDist_le_of_mem_dist (by linarith)
    · intro p hp; exact ⟨p, hHK hp, by rw [dist_self]; linarith⟩
    · intro p hp
      obtain ⟨y, hy⟩ := mem_iUnion.mp (htcover hp)
      obtain ⟨hyt, hyd⟩ := mem_iUnion.mp hy
      exact ⟨y.1, ⟨y, hyt, rfl⟩, (Metric.mem_ball.mp hyd).le⟩
  -- 最大类型点 p*
  obtain ⟨pstar, hpstarH, hpstar_max⟩ :=
    hHfin.toFinset.exists_max_image (fun p : Pt => p.i)
      (by simpa [Set.Finite.toFinset] using hHne)
  rw [Set.Finite.mem_toFinset] at hpstarH
  set M := pstar.i + 1 with hMdef
  -- 选 n：n + pstar.t ∈ A_M 且扰动 < δ/3
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (show (0:ℝ) < δ / 3 by linarith)
    (show (1/2 : ℝ) < 1 by norm_num)
  set s := Nat.pair pstar.i (pstar.t + N + 1) with hsdef
  have hs_ge : pstar.t + N + 1 ≤ s := Nat.right_le_pair _ _
  set n := s - pstar.t with hndef
  have hn1 : 1 ≤ n := by omega
  have hns : n + pstar.t = s := by omega
  have hrM : r (n + pstar.t) = M := by rw [hns, hsdef, r_pair]
  have hpert_small : ∀ p : Pt, dist p (pert M n false p) < δ / 3 ∧
      dist p (pert M n true p) < δ / 3 := by
    intro p
    have hbound : a p.t * (1/2 : ℝ) ^ (n + p.t + 1) < δ / 3 := by
      calc a p.t * (1/2 : ℝ) ^ (n + p.t + 1)
          ≤ 1 * (1/2) ^ (N + 1) := by
            apply mul_le_mul (by linarith [a_le p.t]) _ (by positivity) (by norm_num)
            apply pow_le_pow_of_le_one (by norm_num) (by norm_num)
            omega
        _ < δ / 3 := by
            have : (1/2 : ℝ) ^ (N + 1) ≤ (1/2) ^ N :=
              pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
            linarith
    exact ⟨(pert_dist hn1 false p).trans_lt hbound,
      (pert_dist hn1 true p).trans_lt hbound⟩
  set H0 : Set Pt := pert M n false '' H with hH0def
  set H1 : Set Pt := insert (pert M n true pstar) H0 with hH1def
  have hH0ne : H0.Nonempty := hHne.image _
  have hH1ne : H1.Nonempty := ⟨_, mem_insert _ _⟩
  have hH0dist : hausdorffDist H0 H ≤ δ / 3 := by
    apply hausdorffDist_le_of_mem_dist (by linarith)
    · rintro q ⟨p, hp, rfl⟩
      exact ⟨p, hp, by rw [dist_comm]; exact (hpert_small p).1.le⟩
    · intro p hp
      exact ⟨pert M n false p, ⟨p, hp, rfl⟩, (hpert_small p).1.le⟩
  have hH1dist : hausdorffDist H1 H ≤ δ / 3 := by
    apply hausdorffDist_le_of_mem_dist (by linarith)
    · intro q hq
      rcases hq with rfl | hq
      · exact ⟨pstar, hpstarH, by rw [dist_comm]; exact (hpert_small pstar).2.le⟩
      · obtain ⟨p, hp, rfl⟩ := hq
        exact ⟨p, hp, by rw [dist_comm]; exact (hpert_small p).1.le⟩
    · intro p hp
      refine ⟨pert M n false p, ?_, (hpert_small p).1.le⟩
      show pert M n false p ∈ insert (pert M n true pstar) H0
      exact mem_insert_of_mem _ ⟨p, hp, rfl⟩
  -- f^n H0 无符号 M，f^n H1 有符号 M
  have hnoM : ∀ q ∈ f^[n] '' H0, sym q ≠ M := by
    rintro q ⟨q0, ⟨p, hp, rfl⟩, rfl⟩ hsym
    rw [f_iter] at hsym
    have hple : p.i ≤ pstar.i := hpstar_max p (by
      rw [Set.Finite.mem_toFinset]; exact hp)
    have hpert_i : (pert M n false p).i = p.i := by unfold pert; split <;> rfl
    have hpert_t : (pert M n false p).t = p.t := by unfold pert; split <;> rfl
    rw [hpert_i, hpert_t] at hsym
    have hsymle : sym ⟨p.i, (pert M n false p).b, p.t + n, (pert M n false p).x⟩
        ≤ p.i + 1 := sym_le _
    have hM : M = pstar.i + 1 := rfl
    have hpeq : p.i = pstar.i := by omega
    obtain ⟨hr, hx⟩ := sym_eq_self
      (p := ⟨p.i, (pert M n false p).b, p.t + n, (pert M n false p).x⟩)
      (hsym.trans (show M = p.i + 1 by omega))
    have hr' : r (p.t + n) = p.i + 1 := hr
    have hx' : (pert M n false p).x (p.t + n) = true := hx
    have hact : p.i + 1 = M ∧ r (n + p.t) = M :=
      ⟨by omega, by rw [add_comm n p.t]; omega⟩
    have hx2 : (pert M n false p).x (p.t + n) = false := by
      unfold pert; rw [if_pos hact]
      simp [Function.update, add_comm]
    rw [hx2] at hx'; exact absurd hx' (by simp)
  have hyesM : ∃ q ∈ f^[n] '' H1, sym q = M := by
    refine ⟨f^[n] (pert M n true pstar), ⟨pert M n true pstar, ?_, rfl⟩, ?_⟩
    · show pert M n true pstar ∈ insert (pert M n true pstar) H0
      exact mem_insert _ _
    have hact : pstar.i + 1 = M ∧ r (n + pstar.t) = M := ⟨rfl, hrM⟩
    have hpert_eq : pert M n true pstar
        = ⟨pstar.i, pstar.b, pstar.t, Function.update pstar.x (n + pstar.t) true⟩ := by
      unfold pert; rw [if_pos hact]
    rw [hpert_eq, f_iter]
    have hr : r (pstar.t + n) = pstar.i + 1 := by
      rw [add_comm]; exact hrM
    show sym ⟨pstar.i, pstar.b, pstar.t + n,
      Function.update pstar.x (n + pstar.t) true⟩ = M
    unfold sym
    dsimp only
    rw [if_neg (by omega), if_neg (by omega)]
    show (if Function.update pstar.x (n + pstar.t) true (pstar.t + n) = true
      then pstar.i + 1 else 0) = M
    have hupd : Function.update pstar.x (n + pstar.t) true (pstar.t + n) = true := by
      rw [add_comm pstar.t n]
      exact Function.update_self _ _ _
    simp [hupd, hMdef]
  have hsep : 1 ≤ hausdorffDist (f^[n] '' H0) (f^[n] '' H1) := by
    obtain ⟨q, hq, hqsym⟩ := hyesM
    have hinf : 1 ≤ infDist q (f^[n] '' H0) := by
      apply (le_infDist (hH0ne.image _)).mpr
      intro y hy
      rw [dist_eq]; unfold fdDist
      rw [if_neg (fun h => hnoM y hy (h.symm.trans hqsym))]
      linarith [rho_nonneg q y]
    calc (1:ℝ) ≤ infDist q (f^[n] '' H0) := hinf
      _ ≤ hausdorffDist (f^[n] '' H1) (f^[n] '' H0) :=
          infDist_le_hausdorffDist_of_mem hq (haus_fin (hH1ne.image _) (hH0ne.image _))
      _ = hausdorffDist (f^[n] '' H0) (f^[n] '' H1) := hausdorffDist_comm
  -- 选 H0/H1 中离 f^n K 远者
  have htri : hausdorffDist (f^[n] '' H0) (f^[n] '' H1)
      ≤ hausdorffDist (f^[n] '' H0) (f^[n] '' K)
        + hausdorffDist (f^[n] '' K) (f^[n] '' H1) :=
    hausdorffDist_triangle (haus_fin (hH0ne.image _) (hKne.image _))
  have hclose : ∀ L : Set Pt, hausdorffDist L H ≤ δ / 3 →
      hausdorffDist K L < δ := by
    intro L hL
    have h1 : hausdorffDist K L ≤ hausdorffDist K H + hausdorffDist H L :=
      hausdorffDist_triangle (haus_fin hKne hHne)
    rw [@hausdorffDist_comm _ _ K H, @hausdorffDist_comm _ _ H L] at h1
    linarith
  by_cases hfar : 1/2 ≤ hausdorffDist (f^[n] '' K) (f^[n] '' H0)
  · refine ⟨H0, hH0ne, hHfin.image _ |>.isCompact, hclose H0 hH0dist, n, ?_⟩
    linarith
  · refine ⟨H1, hH1ne, (hHfin.image _ |>.insert _).isCompact, hclose H1 hH1dist, n, ?_⟩
    have h0 : hausdorffDist (f^[n] '' H0) (f^[n] '' K) < 1/2 := by
      rw [hausdorffDist_comm]; linarith [not_le.mp hfar]
    linarith

end
end FdCounter
