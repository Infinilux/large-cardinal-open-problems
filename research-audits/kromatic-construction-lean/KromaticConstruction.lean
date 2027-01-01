module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Operations
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Fin.Basic
public import Mathlib.Logic.Equiv.Bool
import Mathlib.Tactic.FinCases

@[expose] public section
open scoped BigOperators
open Finset SimpleGraph

namespace KromaticConstruction

section
variable {V C : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]

def kt_G (H : SimpleGraph V) (w z : V) := H ⊔ SimpleGraph.edge w z

instance (H : SimpleGraph V) [DecidableRel H.Adj] (w z : V) : DecidableRel (kt_G H w z).Adj := by
  intro a b; unfold kt_G; infer_instance

/-- 补图中的团是原图上每个颜色的载色集；覆盖全部顶点等价于非空着色。 -/
def kt_good (G : SimpleGraph V) (f : C → Finset V) : Prop :=
  (∀ c, G.IsClique (f c : Set V)) ∧ ∀ v, ∃ c, v ∈ f c
instance (G : SimpleGraph V) [DecidableRel G.Adj] (f : C → Finset V) : Decidable (kt_good G f) := by
  unfold kt_good; infer_instance

noncomputable def kt_K (G : SimpleGraph V) [DecidableRel G.Adj] (x : C → MvPolynomial C ℤ) :
    MvPolynomial C ℤ :=
  ∑ f ∈ (univ : Finset (C → Finset V)).filter (kt_good G), ∏ c, x c ^ (f c).card

variable {H : SimpleGraph V} [DecidableRel H.Adj] {w z a : V}

omit [Fintype V] [DecidableRel H.Adj] in
private theorem kt_clique_pair (hw : ∀ v, ¬H.Adj w v) (hz : w ≠ z) (T : Finset V) :
    (kt_G H w z).IsClique (T : Set V) ↔ H.IsClique (T : Set V) ∨ T = {w,z} := by
  constructor
  · intro h
    by_cases hW : w ∈ T ∧ z ∈ T
    · right
      apply Subset.antisymm ?_ ((Finset.insert_subset_iff).mpr ⟨hW.1, Finset.singleton_subset_iff.mpr hW.2⟩)
      intro v hv
      by_cases he : w = v
      · simp [he]
      · have ha := h hW.1 hv he
        rw [kt_G, sup_adj, edge_adj] at ha
        rcases ha with hh | ⟨h'|h',_⟩
        · exact (hw _ hh).elim
        · simp [h'.2]
        · exact (hz h'.1).elim
    · left
      intro u hu v hv hne
      have ha := h hu hv hne
      rw [kt_G,sup_adj,edge_adj] at ha
      rcases ha with hh | ⟨ha|ha,_⟩
      · exact hh
      · exact (hW ⟨ha.1 ▸ hu,ha.2 ▸ hv⟩).elim
      · exact (hW ⟨ha.2 ▸ hv,ha.1 ▸ hu⟩).elim
  · rintro (h|rfl)
    · exact h.mono le_sup_left
    · rw [coe_insert, coe_singleton, isClique_pair]
      intro _
      exact Or.inr ((edge_adj _ _ _ _).mpr ⟨.inl ⟨rfl,rfl⟩,hz⟩)

omit [Fintype V] [DecidableRel H.Adj] in
private theorem kt_not_pair (hw : ∀ v, ¬H.Adj w v) (hz : w ≠ z) {T : Finset V}
    (h : H.IsClique (T : Set V)) : T ≠ {w,z} := by
  rintro rfl
  exact hw z (h (by simp) (by simp) hz)

def kt_rest (w z : V) (f : C → Finset V) : Prop := ∃ c, f c ≠ {w,z} ∧ z ∈ f c
instance (w z : V) (f : C → Finset V) : Decidable (kt_rest w z f) := by
  unfold kt_rest; infer_instance

/-- 共同颜色对应二顶点载色集，余下颜色按 z 是否仍有颜色选择恒等或删点卡同构。 -/
def kt_move (w z a : V) (P : V ≃ V) (f : C → Finset V) (c : C) : Finset V :=
  if f c = {w,z} then {w,a} else if kt_rest w z f then f c else (f c).map P.toEmbedding

omit [DecidableEq C] [Fintype V] [DecidableRel H.Adj] in
private theorem kt_move_properties (hw : ∀ v, ¬H.Adj w v) (hz : w ≠ z) (ha : w ≠ a) (hza : z ≠ a)
    (P : V ≃ V) (hPw : P w=w) (hPz : P z=a)
    (hP : ∀ u v, u ≠ z → v ≠ z → (H.Adj u v ↔ H.Adj (P u) (P v)))
    {f : C → Finset V} (hf : kt_good (kt_G H w z) f) :
    let g := kt_move w z a P f
    kt_good (kt_G H w a) g ∧ (∀ c, g c = {w,a} ↔ f c = {w,z}) ∧
      (kt_rest w a g ↔ kt_rest w z f) := by
  let g := kt_move w z a P f
  have hcl (c : C) (hc : f c ≠ {w,z}) : H.IsClique (f c : Set V) :=
    ((kt_clique_pair hw hz _).mp (hf.1 c)).resolve_right hc
  have hmap (T : Finset V) (hT : H.IsClique (T : Set V)) (hzT : z ∉ T) :
      H.IsClique ((T.map P.toEmbedding : Finset V) : Set V) := by
    intro u hu v hv hne
    obtain ⟨u',hu',rfl⟩ := Finset.mem_map.mp hu
    obtain ⟨v',hv',rfl⟩ := Finset.mem_map.mp hv
    exact (hP _ _ (fun e => hzT (e ▸ hu')) (fun e => hzT (e ▸ hv'))).mp
      (hT hu' hv' (fun e => hne (congrArg P e)))
  have hpair (c : C) : g c = {w,a} ↔ f c = {w,z} := by
    by_cases hc : f c = {w,z}
    · simp [g,kt_move,hc]
    · by_cases hr : kt_rest w z f
      · simp [g,kt_move,hc,hr,kt_not_pair hw ha (hcl c hc)]
      · have hn : z ∉ f c := fun h => hr ⟨c,hc,h⟩
        simp [g,kt_move,hc,hr,kt_not_pair hw ha (hmap _ (hcl c hc) hn)]
  have hr' : kt_rest w a g ↔ kt_rest w z f := by
    by_cases hr : kt_rest w z f
    · obtain ⟨c,hc⟩ := hf.2 a
      have hn : f c ≠ {w,z} := by intro h; rw [h] at hc; simp at hc; exact hc.elim ha.symm hza.symm
      exact iff_of_true ⟨c,(hpair c).not.mpr hn,by simpa [g,kt_move,hn,hr] using hc⟩ hr
    · refine iff_of_false ?_ hr
      rintro ⟨c,hc,hmem⟩
      have hn := (hpair c).not.mp hc
      simp only [g,kt_move,hn,ite_false,hr] at hmem
      obtain ⟨v,hv,hav⟩ := Finset.mem_map.mp hmem
      have he : v=z := P.injective (hav.trans hPz.symm)
      exact hr ⟨c,hn,he ▸ hv⟩
  refine ⟨⟨?_,?_⟩,hpair,hr'⟩
  · intro c
    apply (kt_clique_pair hw ha _).mpr
    by_cases hc : f c={w,z}
    · exact .inr ((hpair c).mpr hc)
    · left
      by_cases hr : kt_rest w z f
      · simpa [g,kt_move,hc,hr] using hcl c hc
      · have hn : z ∉ f c := fun h => hr ⟨c,hc,h⟩
        simpa [g,kt_move,hc,hr] using hmap _ (hcl c hc) hn
  · intro v
    by_cases hr : kt_rest w z f
    · by_cases hv : v=z
      · subst v
        obtain ⟨c,hc,hm⟩ := (show kt_rest w z f from hr)
        exact ⟨c,by simpa [g,kt_move,hc,hr] using hm⟩
      · obtain ⟨c,hc⟩ := hf.2 v
        by_cases he : f c={w,z}
        · rw [he] at hc
          have hwv : v=w := (Finset.mem_insert.mp hc).resolve_right (by simpa using hv)
          exact ⟨c,by simp [kt_move,he,hwv]⟩
        · exact ⟨c,by simpa [g,kt_move,he,hr] using hc⟩
    · obtain ⟨c,hc⟩ := hf.2 (P.symm v)
      by_cases he : f c={w,z}
      · rw [he] at hc
        have hv : v=w ∨ v=a := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hc
          rcases hc with h|h
          · exact .inl (by rw [← hPw,← h,P.apply_symm_apply])
          · exact .inr (by rw [← hPz,← h,P.apply_symm_apply])
        exact ⟨c,by simpa [g,kt_move,he] using hv⟩
      · exact ⟨c,by simp [kt_move,he,hr,hc]⟩

omit [DecidableEq C] [Fintype V] [DecidableRel H.Adj] in
private theorem kt_move_inverse (hw : ∀ v, ¬H.Adj w v) (hz : w ≠ z) (ha : w ≠ a) (hza : z ≠ a)
    (P : V ≃ V) (hPw : P w=w) (hPz : P z=a)
    (hP : ∀ u v, u ≠ z → v ≠ z → (H.Adj u v ↔ H.Adj (P u) (P v)))
    {f : C → Finset V} (hf : kt_good (kt_G H w z) f) :
    kt_move w a z P.symm (kt_move w z a P f) = f := by
  obtain ⟨_,hp,hr⟩ := kt_move_properties hw hz ha hza P hPw hPz hP hf
  funext c
  by_cases hc : f c={w,z}
  · simp [kt_move, hc]
  · have hn := (hp c).not.mpr hc
    rw [kt_move, ite_eq_right hn]
    by_cases hrest : kt_rest w z f
    · rw [ite_eq_left (hr.mpr hrest)]
      simp [kt_move,hc,hrest]
    · rw [ite_eq_right (hr.not.mpr hrest)]
      simp [kt_move,hc,hrest,Finset.map_map]

/-- 通用单步删缩：删点卡同构足以推出任意有限颜色的完整 KSF 相等。 -/
theorem kt_card_equal (hw : ∀ v, ¬H.Adj w v) (hz : w ≠ z) (ha : w ≠ a) (hza : z ≠ a)
    (P : V ≃ V) (hPw : P w=w) (hPz : P z=a)
    (hP : ∀ u v, u ≠ z → v ≠ z → (H.Adj u v ↔ H.Adj (P u) (P v)))
    (x : C → MvPolynomial C ℤ) : kt_K (kt_G H w z) x = kt_K (kt_G H w a) x := by
  have hPw' : P.symm w = w := P.symm_apply_eq.mpr hPw.symm
  have hPz' : P.symm a = z := P.symm_apply_eq.mpr hPz.symm
  have hP' (u v : V) (hu : u≠a) (hv : v≠a) :
      H.Adj u v ↔ H.Adj (P.symm u) (P.symm v) := by
    have hu' : P.symm u ≠ z := fun e => hu (by rw [← hPz,← e,P.apply_symm_apply])
    have hv' : P.symm v ≠ z := fun e => hv (by rw [← hPz,← e,P.apply_symm_apply])
    simpa using (hP _ _ hu' hv').symm
  unfold kt_K
  apply Finset.sum_bij (fun f _ => kt_move w z a P f)
  · intro f hf
    exact mem_filter.mpr ⟨mem_univ _,(kt_move_properties hw hz ha hza P hPw hPz hP (mem_filter.mp hf).2).1⟩
  · intro f hf g hg e
    have h := congrArg (kt_move w a z P.symm) e
    rwa [kt_move_inverse hw hz ha hza P hPw hPz hP (mem_filter.mp hf).2,
      kt_move_inverse hw hz ha hza P hPw hPz hP (mem_filter.mp hg).2] at h
  · intro g hg
    refine ⟨kt_move w a z P.symm g,mem_filter.mpr ⟨mem_univ _,(kt_move_properties hw ha hz hza.symm P.symm hPw' hPz' hP' (mem_filter.mp hg).2).1⟩,?_⟩
    exact kt_move_inverse hw ha hz hza.symm P.symm hPw' hPz' hP' (mem_filter.mp hg).2
  · intro f _
    apply Finset.prod_congr rfl
    intro c _
    by_cases hc : f c = {w,z}
    · simp [kt_move,hc,hz,ha]
    · by_cases hr : kt_rest w z f <;> simp [kt_move,hc,hr]

end

/-! 九环的三种核心顶点及两类叶子，额外叶点 w 在基图中孤立。 -/
abbrev kt_V (m : ℕ) := ((Fin 3 × Fin 4) ⊕ (Fin 3 × Fin m)) ⊕ (Bool ⊕ Unit)
def kt_r {m : ℕ} (i : Fin 3) : kt_V m := .inl (.inl (i,0))
def kt_a {m : ℕ} (i : Fin 3) : kt_V m := .inl (.inl (i,1))
def kt_b {m : ℕ} (i : Fin 3) : kt_V m := .inl (.inl (i,2))
def kt_e {m : ℕ} (z : Bool) : kt_V m := .inr (.inl z)
def kt_w {m : ℕ} : kt_V m := .inr (.inr ())

def kt_adj {m : ℕ} : kt_V m → kt_V m → Prop
  | .inl (.inl (i,k)), .inl (.inl (j,l)) =>
    (i=j ∧ ((k=0 ∧ l=1) ∨ (k=1 ∧ l=0) ∨ (k=1 ∧ l=2) ∨ (k=2 ∧ l=1) ∨
      (k=1 ∧ l=3) ∨ (k=3 ∧ l=1))) ∨
    (j=i+1 ∧ k=2 ∧ l=0) ∨ (i=j+1 ∧ k=0 ∧ l=2)
  | .inl (.inl (i,k)), .inl (.inr (j,_))
  | .inl (.inr (j,_)), .inl (.inl (i,k)) => i=j ∧ k=0
  | .inl (.inl (i,k)), .inr (.inl z)
  | .inr (.inl z), .inl (.inl (i,k)) => k=0 ∧ i=(if z then 1 else 0)
  | _,_ => False

def kt_H (m : ℕ) : SimpleGraph (kt_V m) where
  Adj := kt_adj
  symm := ⟨by
    rintro (⟨i,k⟩|⟨i,k⟩|z|_) (⟨j,l⟩|⟨j,l⟩|a|_) h <;>
      simp only [kt_adj,eq_comm, and_comm, or_left_comm,or_comm] at h ⊢ <;> exact h⟩
  loopless := ⟨by
    rintro (⟨i,k⟩|⟨i,k⟩|z|_) <;> simp [kt_adj]
    fin_cases k <;> decide⟩

instance (m : ℕ) : DecidableRel (kt_H m).Adj := by
  rintro ((⟨i,k⟩|⟨i,k⟩)|(z|_)) ((⟨j,l⟩|⟨j,l⟩)|(a|_)) <;>
    simp only [kt_H,kt_adj] <;> infer_instance

/-- 将三个重复块旋转一次，交换两片特殊叶子；在删点卡上这是同构。 -/
def kt_P (m : ℕ) : kt_V m ≃ kt_V m :=
  Equiv.sumCongr (Equiv.sumCongr
    (Equiv.prodCongr (Equiv.addRight (2 : Fin 3)) (Equiv.refl _))
    (Equiv.prodCongr (Equiv.addRight (2 : Fin 3)) (Equiv.refl _)))
    (Equiv.sumCongr Equiv.boolNot (Equiv.refl _))

private theorem kt_P_adj (m : ℕ) (u v : kt_V m) (hu : u ≠ kt_e false) (hv : v ≠ kt_e false) :
    (kt_H m).Adj u v ↔ (kt_H m).Adj (kt_P m u) (kt_P m v) := by
  rcases u with ((⟨i,k⟩|⟨i,k⟩)|(z|_)) <;> rcases v with ((⟨j,l⟩|⟨j,l⟩)|(a|_)) <;>
    simp [kt_H,kt_adj,kt_P,kt_e] at hu hv ⊢
  all_goals try (fin_cases i <;> fin_cases j <;> simp)
  all_goals first | (subst a; fin_cases i <;> simp) | (subst z; fin_cases j <;> simp)

def kt_B (m : ℕ) (z : Bool) := kt_G (kt_H m) (kt_w (m := m)) (kt_e z)

instance (m : ℕ) (z : Bool) : DecidableRel (kt_B m z).Adj := inferInstanceAs (DecidableRel (kt_G (kt_H m) kt_w (kt_e z)).Adj)

theorem kt_family_equal {C : Type*} [Fintype C] [DecidableEq C] (m : ℕ) :
    kt_K (kt_B m false) (MvPolynomial.X : C → MvPolynomial C ℤ) =
    kt_K (kt_B m true) (MvPolynomial.X : C → MvPolynomial C ℤ) := by
  exact kt_card_equal (H := kt_H m) (w := kt_w) (z := kt_e false) (a := kt_e true)
    (by intro v; rcases v with (_|_|_|_) <;> exact id)
    (by simp [kt_w,kt_e]) (by simp [kt_w,kt_e]) (by simp [kt_e]) (kt_P m) rfl rfl (kt_P_adj m) _

def kt_dval {m : ℕ} (z : Bool) : kt_V m → ℕ
  | .inl (.inl (i,k)) => if k=0 then m+2+(if i=0 ∨ i=1 then 1 else 0) else
      if k=1 then 3 else if k=2 then 2 else 1
  | .inl (.inr _) => 1
  | .inr (.inl b) => if b=z then 2 else 1
  | .inr (.inr _) => 1

private theorem kt_degree (m : ℕ) (z : Bool) (v : kt_V m) :
    (kt_B m z).degree v = kt_dval z v := by
  rw [degree,neighborFinset_eq_filter,Finset.card_eq_sum_ones,Finset.sum_filter]
  simp_rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_bool, Fin.sum_univ_three, Fin.sum_univ_four]
  rcases v with ((⟨i,k⟩|⟨i,k⟩)|(b|_)) 
  · fin_cases i <;> fin_cases k <;> cases z <;>
      simp [kt_dval,kt_B,kt_G,kt_H,kt_adj,kt_w,kt_e,edge_adj,sup_adj] <;> omega
  · fin_cases i <;> cases z <;>
      simp [kt_dval,kt_B,kt_G,kt_H,kt_adj,kt_w,kt_e,edge_adj,sup_adj] 
  · cases b <;> cases z <;>
      simp [kt_dval,kt_B,kt_G,kt_H,kt_adj,kt_w,kt_e,edge_adj,sup_adj]
  · cases z <;> simp [kt_dval,kt_B,kt_G,kt_H,kt_adj,kt_w,kt_e,edge_adj,sup_adj]

variable {m : ℕ}

private theorem kt_root_detect {z : Bool} {v : kt_V m} (h : 5 ≤ kt_dval z v) :
    ∃ i, v=kt_r i := by
  rcases v with ((⟨i,k⟩|⟨i,j⟩)|(b|_))
  · fin_cases k <;> simp [kt_dval,kt_r] at h ⊢
  · simp [kt_dval] at h
  · cases b <;> cases z <;> simp [kt_dval] at h
  · simp [kt_dval] at h

private theorem kt_neighbor_a {z : Bool} (i : Fin 3) {v : kt_V m}
    (ha : (kt_B m z).Adj (kt_r i) v) (hd : kt_dval z v=3) : v=kt_a i := by
  rcases v with ((⟨j,k⟩|⟨j,l⟩)|(b|_))
  · fin_cases k <;> simp [kt_dval,kt_B,kt_G,kt_H,kt_adj,kt_r,kt_a,kt_w,kt_e,sup_adj,edge_adj] at ha hd ⊢
    omega
  · simp [kt_dval] at hd
  · cases b <;> cases z <;> simp [kt_dval] at hd
  · simp [kt_dval] at hd

private theorem kt_neighbor_b (hm : 0<m) {z : Bool} (i : Fin 3) {v : kt_V m}
    (ha : (kt_B m z).Adj (kt_a i) v) (hd : kt_dval z v=2) : v=kt_b i := by
  rcases v with ((⟨j,k⟩|⟨j,l⟩)|(b|_))
  · fin_cases k <;> simp [kt_dval,kt_B,kt_G,kt_H,kt_adj,kt_b,kt_a,kt_w,kt_e,sup_adj,edge_adj] at ha hd ⊢ <;> omega
  · simp [kt_dval] at hd
  · simp [kt_B,kt_G,kt_H,kt_adj,kt_a,kt_w,kt_e,sup_adj,edge_adj] at ha
  · simp [kt_dval] at hd

private theorem kt_neighbor_root {z : Bool} (i : Fin 3) {v : kt_V m}
    (ha : (kt_B m z).Adj (kt_b i) v) (hd : 5≤kt_dval z v) : v=kt_r (i+1) := by
  obtain ⟨j,rfl⟩ := kt_root_detect hd
  simpa [kt_B,kt_G,kt_H,kt_adj,kt_r,kt_b,kt_w,kt_e,sup_adj,edge_adj] using ha

private theorem kt_iso_dval (e : kt_B m false ≃g kt_B m true) (v : kt_V m) :
    kt_dval true (e v) = kt_dval false v := by rw [← kt_degree,← kt_degree,e.degree_eq]

/-- 有向的 r-a-b-r 模式由度数识别，任何同构保持其循环方向。 -/
private theorem kt_next_root (hm : 3≤m) (e : kt_B m false ≃g kt_B m true) (i : Fin 3)
    (h : e (kt_r i) = kt_r i) : e (kt_r (i+1)) = kt_r (i+1) := by
  have hA : (kt_B m true).Adj (kt_r i) (e (kt_a i)) := by
    rw [← h,e.map_adj_iff]
    simp [kt_B,kt_G,kt_H,kt_adj,kt_r,kt_a,sup_adj]
  have hA' := kt_neighbor_a i hA (by simpa [kt_dval,kt_a] using kt_iso_dval e (kt_a i))
  have hB : (kt_B m true).Adj (kt_a i) (e (kt_b i)) := by
    rw [← hA',e.map_adj_iff]
    simp [kt_B,kt_G,kt_H,kt_adj,kt_a,kt_b,sup_adj]
  have hB' := kt_neighbor_b (by omega : 0<m) i hB (by simpa [kt_dval,kt_b] using kt_iso_dval e (kt_b i))
  have hR : (kt_B m true).Adj (kt_b i) (e (kt_r (i+1))) := by
    rw [← hB',e.map_adj_iff]
    simp [kt_B,kt_G,kt_H,kt_adj,kt_b,kt_r,sup_adj]
  apply kt_neighbor_root i hR
  rw [kt_iso_dval]
  simp [kt_dval,kt_r]
  omega

private theorem kt_root_zero_deg2 {v : kt_V m}
    (ha : (kt_B m true).Adj (kt_r 0) v) (hd : kt_dval true v=2) : v=kt_b 2 := by
  rcases v with ((⟨i,k⟩|⟨i,j⟩)|(b|_))
  · fin_cases i <;> fin_cases k <;> simp [kt_dval,kt_B,kt_G,kt_H,kt_adj,kt_r,kt_b,kt_w,kt_e,sup_adj,edge_adj] at ha hd ⊢
  · simp [kt_dval] at hd
  · cases b <;> simp [kt_dval,kt_B,kt_G,kt_H,kt_adj,kt_r,kt_w,kt_e,sup_adj,edge_adj] at ha hd
  · simp [kt_dval] at hd

private theorem kt_b_no_leaf {v : kt_V m} (i : Fin 3)
    (ha : (kt_B m true).Adj (kt_b i) v) : kt_dval true v ≠ 1 := by
  rcases v with ((⟨j,k⟩|⟨j,l⟩)|(b|_))
  · fin_cases k <;> simp [kt_dval,kt_B,kt_G,kt_H,kt_adj,kt_b,kt_w,kt_e,sup_adj,edge_adj] at ha ⊢
    omega
  · simp [kt_B,kt_G,kt_H,kt_adj,kt_b,kt_w,kt_e,sup_adj,edge_adj] at ha
  · simp [kt_B,kt_G,kt_H,kt_adj,kt_b,kt_w,kt_e,sup_adj,edge_adj] at ha
  · simp [kt_B,kt_G,kt_H,kt_adj,kt_b,kt_w,kt_e,sup_adj,edge_adj] at ha

theorem kt_complements_noniso (m : ℕ) (hm : 3≤m) : ¬Nonempty (kt_B m false ≃g kt_B m true) := by
  rintro ⟨e⟩
  have hd := kt_iso_dval e (kt_r 2)
  have hr : 5 ≤ kt_dval true (e (kt_r 2)) := by rw [hd]; simp [kt_dval,kt_r]; omega
  obtain ⟨j,hj⟩ := kt_root_detect hr
  have hfix : e (kt_r 2)=kt_r 2 := by
    rw [hj] at hd ⊢
    fin_cases j <;> simp [kt_r,kt_dval] at hd ⊢
  have h0 : e (kt_r 0)=kt_r 0 := kt_next_root hm e 2 hfix
  have hx : (kt_B m true).Adj (kt_r 0) (e (kt_e false)) := by
    rw [← h0,e.map_adj_iff]
    simp [kt_B,kt_G,kt_H,kt_adj,kt_r,kt_e,sup_adj]
  have hx' := kt_root_zero_deg2 hx (by simpa [kt_e,kt_dval] using kt_iso_dval e (kt_e false))
  have hW : (kt_B m true).Adj (kt_b 2) (e kt_w) := by
    rw [← hx', e.map_adj_iff]
    simp [kt_B,kt_G,kt_H,kt_adj,kt_w,kt_e,sup_adj,edge_adj]
  exact kt_b_no_leaf 2 hW (by simpa [kt_w,kt_dval] using kt_iso_dval e kt_w)

/-- 真实原图（上述补图的补图）亦不等构。 -/
theorem kt_family_noniso (m : ℕ) (hm : 3≤m) : ¬Nonempty ((kt_B m false)ᶜ ≃g (kt_B m true)ᶜ) := by
  rintro ⟨e⟩
  apply kt_complements_noniso m hm
  refine ⟨⟨e.toEquiv,?_⟩⟩
  intro u v
  obtain rfl | hn := eq_or_ne u v
  · simp
  · simpa [hn, e.injective.ne hn, not_iff_not] using e.map_adj_iff (v := u) (w := v)

/-- 图的阶为 3m+15，m 任意大，故给出无穷多对不同阶的见证。 -/
theorem kt_family_order (m : ℕ) : Fintype.card (kt_V m) = 3*m+15 := by
  simp [kt_V,Fintype.card_prod,Fintype.card_sum]; omega

/-- 不同参数的原图具有不同阶，因此各对见证两两有别。 -/
theorem kt_family_order_distinct {m n : ℕ} (b c : Bool) (e : (kt_B m b)ᶜ ≃g (kt_B n c)ᶜ) : m = n := by
  have h := Fintype.card_congr e.toEquiv
  rw [kt_family_order,kt_family_order] at h
  omega

/-- Question 2.24 构造分问：任意 m≥3 给出一对非同构而完整 KSF 相同的图。 -/
theorem kt_infinite_pairs (m : ℕ) (hm : 3≤m) :
    (∀ (C : Type) [Fintype C] [DecidableEq C],
      kt_K (kt_B m false) (MvPolynomial.X : C → MvPolynomial C ℤ) =
      kt_K (kt_B m true) (MvPolynomial.X : C → MvPolynomial C ℤ)) ∧
      ¬Nonempty ((kt_B m false)ᶜ ≃g (kt_B m true)ᶜ) :=
  ⟨fun _ _ _ => kt_family_equal m, kt_family_noniso m hm⟩

end KromaticConstruction
