module
public import InfiniteIsolationFamilies
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Tactic

@[expose] public section
open Finset
namespace TotalCliqueIsolation

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

def ia_N (v : V) := univ.filter (G.Adj v)
def ia_I (A : Finset V) := A.filter (fun v => Disjoint A (ia_N G v))
def ia_U (A : Finset V) := univ.filter (fun v => Disjoint A (insert v (ia_N G v)))

omit [DecidableEq V] in
theorem ia_N_card (v : V) : (ia_N G v).card=G.degree v := by
  rw [ia_N,←G.neighborFinset_eq_filter, G.card_neighborFinset_eq_degree]

theorem ia_U_mem (A : Finset V) (v : V) : v∈ia_U G A ↔ ¬Dominated G A v := by
  rw [ia_U,mem_filter]
  simp only [mem_univ,true_and]
  constructor
  · intro h hd
    rw [disjoint_left] at h
    rcases hd with hv|⟨a,ha,he⟩
    · exact h hv (mem_insert_self _ _)
    · exact h ha (mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _,(G.adj_comm _ _).mp he⟩))
  · intro h
    rw [disjoint_left]
    intro a ha hd
    rcases mem_insert.mp hd with rfl|he
    · exact h (Or.inl ha)
    · exact h (Or.inr ⟨a,ha,(G.adj_comm _ _).mp (mem_filter.mp he).2⟩)

theorem ia_U_anti {A D : Finset V} (h : A⊆D) : ia_U G D⊆ia_U G A := by
  intro v hv
  apply (ia_U_mem G A v).mpr
  intro h'
  apply (ia_U_mem G D v).mp hv
  rcases h' with h'|⟨a,ha,he⟩
  · exact Or.inl (h h')
  · exact Or.inr ⟨a,h ha,he⟩

/-- 先给选中孤立点各添一个邻点；总性修补至多多用孤立点数。 -/
theorem ia_repair (l : ℕ) (hl : 1 ≤ l) (hG : ∀ v, l ≤ G.degree v) (A : Finset V) :
    ∃ D : Finset V, A⊆D ∧ D.card ≤ A.card+(ia_I G A).card ∧
      ∀ x∈D, ∃ y∈D, G.Adj x y := by
  classical
  have hn (v : V) : ∃ y, G.Adj v y := by
    have hcard : 0<(ia_N G v).card := by rw [ia_N_card]; have := hG v; omega
    obtain ⟨y,hy⟩ := card_pos.mp hcard
    exact ⟨y,(mem_filter.mp hy).2⟩
  let f : V → V := fun v => Classical.choose (hn v)
  have hf (v : V) : G.Adj v (f v) := Classical.choose_spec (hn v)
  let D := A∪(ia_I G A).image f
  refine ⟨D,subset_union_left, (card_union_le _ _).trans (Nat.add_le_add_left card_image_le _),?_⟩
  intro x hx
  rcases mem_union.mp hx with hA|hI
  · by_cases h : x∈ia_I G A
    · exact ⟨f x,mem_union_right _ (mem_image.mpr ⟨x,h,rfl⟩),hf x⟩
    · have h' : ¬Disjoint A (ia_N G x) := fun e => h (mem_filter.mpr ⟨hA,e⟩)
      obtain ⟨y,hy,hyn⟩ := not_disjoint_iff.mp h'
      exact ⟨y,mem_union_left _ hy,(mem_filter.mp hyn).2⟩
  · obtain ⟨v,hv,rfl⟩ := mem_image.mp hI
    exact ⟨v,mem_union_left _ (mem_filter.mp hv).1,(G.adj_comm _ _).mp (hf v)⟩

/-- 逐次消除剩余团：每添一条边的两个端点，至少新支配 k 点。 -/
theorem ia_finish (k : ℕ) (hk : 2 ≤ k) (D : Finset V)
    (hD : ∀ x∈D, ∃ y∈D, G.Adj x y) :
    ∃ E : Finset V, TotalIsolating G k E ∧ k*E.card ≤ k*D.card+2*(ia_U G D).card := by
  classical
  induction h : (ia_U G D).card using Nat.strong_induction_on generalizing D with
  | ind n ih =>
    by_cases hc : ∀ A : Finset V, Clique G k A → ∃ x∈A, Dominated G D x
    · exact ⟨D,⟨hD,hc⟩,by omega⟩
    · push Not at hc
      obtain ⟨A,hA,hund⟩ := hc
      have hsub : A⊆ia_U G D := fun v hv => (ia_U_mem G D v).mpr (hund v hv)
      obtain ⟨x,hx,y,hy,hxy⟩ := one_lt_card.mp (by rw [hA.1]; omega : 1<A.card)
      have he := hA.2 x hx y hy hxy
      let F := D∪{x,y}
      have hF : ∀ v∈F, ∃ w∈F, G.Adj v w := by
        intro v hv
        rcases mem_union.mp hv with h|h
        · obtain ⟨w,hw,ha⟩ := hD v h
          exact ⟨w,mem_union_left _ hw,ha⟩
        · rcases mem_insert.mp h with rfl|h
          · exact ⟨y,mem_union_right _ (by simp),he⟩
          · obtain rfl := mem_singleton.mp h
            exact ⟨x,mem_union_right _ (by simp),(G.adj_comm _ _).mp he⟩
      have hA' : Disjoint A (ia_U G F) := by
        rw [disjoint_left]
        intro v hv hv'
        apply (ia_U_mem G F v).mp hv'
        by_cases h' : v=x
        · exact Or.inl (mem_union_right _ (by simp [h']))
        · exact Or.inr ⟨x,mem_union_right _ (by simp),hA.2 _ hx _ hv (Ne.symm h')⟩
      have hu : (ia_U G F).card+k ≤ (ia_U G D).card := by
        have h' := card_le_card (union_subset hsub (ia_U_anti G (show D⊆F from subset_union_left)))
        rw [card_union_of_disjoint hA',hA.1] at h'
        omega
      have hcard : F.card ≤ D.card+2 := by
        have h' := card_union_le D {x,y}
        simpa [F,card_pair hxy] using h'
      obtain ⟨E,hE,hbound⟩ := ih (ia_U G F).card (by omega) F hF rfl
      have hm := Nat.mul_le_mul_left k hcard
      refine ⟨E,hE,?_⟩
      rw [Nat.mul_add] at hm
      omega

theorem ia_alter (k l : ℕ) (hk : 2 ≤ k) (hl : 1 ≤ l) (hG : ∀ v, l ≤ G.degree v)
    (A : Finset V) : ∃ E : Finset V, TotalIsolating G k E ∧
      (E.card:ℝ) ≤ A.card+(ia_I G A).card+(2/(k:ℝ))*(ia_U G A).card := by
  obtain ⟨D,hsub,hcard,hD⟩ := ia_repair G l hl hG A
  obtain ⟨E,hE,hb⟩ := ia_finish G k hk D hD
  have hu := card_le_card (ia_U_anti G hsub)
  have hm := Nat.mul_le_mul_left k hcard
  have hh : k*E.card ≤ k*(A.card+(ia_I G A).card)+2*(ia_U G A).card := by omega
  refine ⟨E, hE,?_⟩
  have hpos : 0 < (k:ℝ) := by positivity
  have hh' : (k:ℝ)*E.card ≤ k*(A.card+(ia_I G A).card)+2*(ia_U G A).card := by exact_mod_cast hh
  apply (mul_le_mul_iff_right₀ hpos).mp
  -- 将除法移回两侧，避免任何舍入约定。
  have hEq : (k:ℝ)*(A.card+(ia_I G A).card+2/k*(ia_U G A).card) =
      k*(A.card+(ia_I G A).card)+2*(ia_U G A).card := by field_simp
  rw [hEq]
  exact hh'

/-- 实际独立 Bernoulli 选取的概率质量，所有和都在有限幂集内。 -/
def ia_mass (p : ℝ) (A : Finset V) : ℝ :=
  p^A.card*(1-p)^(Fintype.card V-A.card)

omit [DecidableEq V] in
theorem ia_mass_nonneg (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) (A : Finset V) :
    0 ≤ ia_mass p A := by unfold ia_mass; positivity

/-- 指定选入 I、避开 J 的事件权重恰为 p^|I|(1−p)^|J|。 -/
theorem ia_event (p : ℝ) (I J : Finset V) (hIJ : Disjoint I J) :
    ∑ A∈((univ : Finset V).powerset.filter (fun A => I⊆A ∧ Disjoint A J)), ia_mass p A =
      p^I.card*(1-p)^J.card := by
  classical
  let W := univ\(I∪J)
  have hW : ∑ B∈W.powerset, p^B.card*(1-p)^(W\B).card=1 := by
    simpa [prod_const] using (prod_add (fun _ : V => p) (fun _ => 1-p) W).symm
  have he : ((univ : Finset V).powerset.filter (fun A => I⊆A ∧ Disjoint A J))=
      W.powerset.image (fun B => I∪B) := by
    ext A
    constructor
    · intro h
      obtain ⟨_,hI,hJ⟩ := mem_filter.mp h
      have hsub : A\I⊆W := by
        intro v hv
        obtain ⟨ha,hi⟩ := mem_sdiff.mp hv
        exact mem_sdiff.mpr ⟨mem_univ _,by simp [hi,disjoint_left.mp hJ ha]⟩
      exact mem_image.mpr ⟨A\I,mem_powerset.mpr hsub,by ext v; simp only [mem_union,mem_sdiff]; exact ⟨by tauto,fun ha => by by_cases hi : v∈I <;> tauto⟩⟩
    · intro h
      obtain ⟨B,hB,rfl⟩ := mem_image.mp h
      have hsub := mem_powerset.mp hB
      refine mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),subset_union_left,?_⟩
      rw [disjoint_union_left]
      exact ⟨hIJ,by rw [disjoint_left]; intro v hv hv'; exact (mem_sdiff.mp (hsub hv)).2 (mem_union_right _ hv')⟩
  have hinj : Set.InjOn (fun B : Finset V => I∪B) W.powerset := by
    intro A hA B hB e
    change I∪A=I∪B at e
    ext v
    have hA' : v∈A → v∉I := fun h => fun hi => (mem_sdiff.mp ((mem_powerset.mp hA) h)).2 (mem_union_left _ hi)
    have hB' : v∈B → v∉I := fun h => fun hi => (mem_sdiff.mp ((mem_powerset.mp hB) h)).2 (mem_union_left _ hi)
    constructor
    · intro h
      have he : v∈I∪B := e ▸ mem_union_right _ h
      exact (mem_union.mp he).resolve_left (hA' h)
    · intro h
      have he : v∈I∪A := e.symm ▸ mem_union_right _ h
      exact (mem_union.mp he).resolve_left (hB' h)
  have htotal : Fintype.card V=I.card+J.card+W.card := by
    have h := card_sdiff_add_card_inter (univ : Finset V) (I∪J)
    rw [univ_inter,card_union_of_disjoint hIJ,card_univ] at h
    change W.card+(I.card+J.card)=Fintype.card V at h
    omega
  rw [he,sum_image hinj]
  calc
    _ = ∑ B∈W.powerset, (p^I.card*(1-p)^J.card)*(p^B.card*(1-p)^(W\B).card) := by
      apply sum_congr rfl
      intro B hB
      have hsub := mem_powerset.mp hB
      have hdis : Disjoint I B := by
        rw [disjoint_left]
        intro x hx hy
        exact (mem_sdiff.mp (hsub hy)).2 (mem_union_left _ hx)
      have hb := card_sdiff_of_subset hsub
      have hb' := card_le_card hsub
      rw [ia_mass,card_union_of_disjoint hdis,show Fintype.card V-(I.card+B.card)=J.card+(W\B).card by omega,pow_add,pow_add]
      ring
    _ = _ := by rw [←mul_sum,hW,mul_one]

/-- 将集合计数的期望转换为每个顶点的事件概率之和。 -/
theorem ia_card_expect (p : ℝ) (f : Finset V → Finset V) :
    ∑ A∈(univ : Finset V).powerset, ia_mass p A*(f A).card =
      ∑ v : V, ∑ A∈((univ : Finset V).powerset.filter (fun A => v∈f A)), ia_mass p A := by
  classical
  calc
    _ = ∑ A∈(univ : Finset V).powerset, ∑ v : V, if v∈f A then ia_mass p A else 0 := by
      apply sum_congr rfl
      intro A _
      rw [←sum_filter,show univ.filter (fun v => v∈f A)=f A by ext; simp,sum_const,nsmul_eq_mul,mul_comm]
    _ = _ := by rw [sum_comm]; exact sum_congr rfl (fun _ _ => (sum_filter _ _).symm)

theorem ia_select_mean (p : ℝ) :
    ∑ A∈(univ : Finset V).powerset, ia_mass p A*(A.card:ℝ)=(Fintype.card V:ℝ)*p := by
  have hh := ia_card_expect p (fun A : Finset V => A)
  rw [hh]
  have he (v : V) : ((univ : Finset V).powerset.filter (fun A => v∈A))=
      (univ.powerset.filter (fun A => ({v}:Finset V)⊆A ∧ Disjoint A ∅)) := by ext A; simp
  have hv (v : V) : (∑ A∈((univ : Finset V).powerset.filter (fun A => v∈A)), ia_mass p A)=p := by
    rw [he,ia_event p _ _ (by simp)]
    simp
  simp_rw [hv]
  simp [nsmul_eq_mul]

theorem ia_iso_mean (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) (l : ℕ) (hG : ∀ v, l ≤ G.degree v) :
    ∑ A∈(univ : Finset V).powerset, ia_mass p A*((ia_I G A).card:ℝ) ≤ (Fintype.card V:ℝ)*(p*(1-p)^l) := by
  rw [ia_card_expect p (ia_I G)]
  have he (v : V) : ((univ : Finset V).powerset.filter (fun A => v∈ia_I G A))=
      (univ.powerset.filter (fun A => ({v}:Finset V)⊆A ∧ Disjoint A (ia_N G v))) := by ext A; simp [ia_I]
  have hdis (v : V) : Disjoint ({v}:Finset V) (ia_N G v) := by simp [ia_N]
  have hv (v : V) : (∑ A∈((univ : Finset V).powerset.filter (fun A => v∈ia_I G A)), ia_mass p A)=p*(1-p)^G.degree v := by
    rw [he,ia_event p _ _ (hdis v),card_singleton,pow_one,ia_N_card]
  simp_rw [hv]
  calc
    _ ≤ ∑ _v : V, p*(1-p)^l := sum_le_sum (fun v _ => mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (by linarith) (by linarith) (hG v)) hp)
    _ = _ := by simp [nsmul_eq_mul]

theorem ia_undom_mean (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) (l : ℕ) (hG : ∀ v, l ≤ G.degree v) :
    ∑ A∈(univ : Finset V).powerset, ia_mass p A*((ia_U G A).card:ℝ) ≤ (Fintype.card V:ℝ)*(1-p)^(l+1) := by
  rw [ia_card_expect p (ia_U G)]
  have he (v : V) : ((univ : Finset V).powerset.filter (fun A => v∈ia_U G A))=
      (univ.powerset.filter (fun A => (∅:Finset V)⊆A ∧ Disjoint A (insert v (ia_N G v)))) := by ext A; simp [ia_U]
  have hc (v : V) : (insert v (ia_N G v)).card=G.degree v+1 := by rw [card_insert_of_notMem (by simp [ia_N]),ia_N_card]
  have hv (v : V) : (∑ A∈((univ : Finset V).powerset.filter (fun A => v∈ia_U G A)), ia_mass p A)=(1-p)^(G.degree v+1) := by
    rw [he,ia_event p _ _ (by simp),card_empty,pow_zero,one_mul,hc]
  simp_rw [hv]
  calc
    _ ≤ ∑ _v : V, (1-p)^(l+1) := sum_le_sum (fun v _ => pow_le_pow_of_le_one (by linarith) (by linarith) (by have := hG v; omega))
    _ = _ := by simp [nsmul_eq_mul]

/-- 任意有限图的统一高连通上界；直接在真实选集上取最小代价。 -/
theorem ia_bound (k l : ℕ) (hk : 2 ≤ k) (hl : 2 ≤ l) (hG : ∀ v, l ≤ G.degree v)
    (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) :
    ∃ D : Finset V, TotalIsolating G k D ∧
      (D.card:ℝ) ≤ (Fintype.card V:ℝ)*(p+p*(1-p)^l+2/(k:ℝ)*(1-p)^(l+1)) := by
  classical
  let P := (univ : Finset V).powerset
  let cost (A : Finset V) : ℝ := A.card+(ia_I G A).card+(2/(k:ℝ))*(ia_U G A).card
  obtain ⟨A,hA,hmin⟩ := exists_min_image P cost ⟨∅,mem_powerset.mpr (empty_subset _)⟩
  obtain ⟨D,hD,hd⟩ := ia_alter G k l hk (by omega) hG A
  have hw : ∑ B∈P, ia_mass p B=1 := by
    simpa [P] using ia_event p (∅:Finset V) ∅ (by simp)
  have hb : cost A ≤ ∑ B∈P, ia_mass p B*cost B := by
    calc
      _ = (∑ B∈P, ia_mass p B)*cost A := by rw [hw,one_mul]
      _ ≤ _ := by rw [sum_mul]; exact sum_le_sum (fun B hB => mul_le_mul_of_nonneg_left (hmin B hB) (ia_mass_nonneg p hp hp' B))
  have hsum : ∑ B∈P, ia_mass p B*cost B ≤ (Fintype.card V:ℝ)*(p+p*(1-p)^l+2/(k:ℝ)*(1-p)^(l+1)) := by
    have h₁ := ia_select_mean (V:=V) p
    have h₂ := ia_iso_mean G p hp hp' l hG
    have h₃ := mul_le_mul_of_nonneg_left (ia_undom_mean G p hp hp' l hG) (show 0 ≤ 2/(k:ℝ) by positivity)
    simp only [cost,mul_add,sum_add_distrib]
    simp_rw [mul_left_comm (ia_mass p _) (2/(k:ℝ)),←mul_sum]
    change (∑ B∈(univ : Finset V).powerset, ia_mass p B*(B.card:ℝ))+
      (∑ B∈(univ : Finset V).powerset, ia_mass p B*((ia_I G B).card:ℝ))+
      2/(k:ℝ)*(∑ B∈(univ : Finset V).powerset, ia_mass p B*((ia_U G B).card:ℝ)) ≤ _
    rw [h₁]
    nlinarith only [h₂,h₃]
  exact ⟨D,hD,(show (D.card:ℝ) ≤ cost A from hd).trans (hb.trans hsum)⟩

/-- 目标关于 p 是连续多项式，因此闭区间上的最小值确能取到。 -/
theorem ia_min_bound (k l : ℕ) (hk : 2 ≤ k) (hl : 2 ≤ l) (hG : ∀ v, l ≤ G.degree v) :
    ∃ p∈Set.Icc (0:ℝ) 1, IsMinOn (fun p : ℝ => p+p*(1-p)^l+2/(k:ℝ)*(1-p)^(l+1)) (Set.Icc 0 1) p ∧
      ∃ D : Finset V, TotalIsolating G k D ∧
        (D.card:ℝ) ≤ (Fintype.card V:ℝ)*(p+p*(1-p)^l+2/(k:ℝ)*(1-p)^(l+1)) := by
  have hc : ContinuousOn (fun p : ℝ => p+p*(1-p)^l+2/(k:ℝ)*(1-p)^(l+1)) (Set.Icc 0 1) := by fun_prop
  obtain ⟨p,hp,hmin⟩ := isCompact_Icc.exists_isMinOn ⟨(0:ℝ),by simp⟩ hc
  exact ⟨p,hp,hmin,ia_bound G k l hk hl hG p hp.1 hp.2⟩

/-- 代入纸稿所选概率，得到显式对数上界。 -/
theorem ia_log_bound (k l : ℕ) (hk : 2 ≤ k) (hl : 2 ≤ l) (hkl : k ≤ l+1)
    (hG : ∀ v, l ≤ G.degree v) :
    ∃ D : Finset V, TotalIsolating G k D ∧
      (D.card:ℝ) ≤ 2*(Fintype.card V:ℝ)/((l:ℝ)+1)*(1+Real.log (((l:ℝ)+1)/k)) := by
  let t : ℝ := Real.log (((l:ℝ)+1)/k)/((l:ℝ)+1)
  let b := Real.exp (-t)
  let p := 1-b
  have hk' : 0 < (k:ℝ) := by positivity
  have hl' : 0 < (l:ℝ)+1 := by positivity
  have hr : 1 ≤ ((l:ℝ)+1)/k := (le_div_iff₀ hk').mpr (by rw [one_mul]; exact_mod_cast hkl)
  have ht : 0 ≤ t := div_nonneg (Real.log_nonneg hr) hl'.le
  have hb₀ : 0 < b := Real.exp_pos _
  have hb₁ : b ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hp : 0 ≤ p := by dsimp [p]; linarith
  have hp' : p ≤ 1 := by dsimp [p]; linarith
  have hpt : p ≤ t := by have := Real.add_one_le_exp (-t); dsimp [p,b]; linarith
  have he : b^(l+1)=(k:ℝ)/((l:ℝ)+1) := by
    rw [show b=Real.exp (-t) from rfl,←Real.exp_nat_mul]
    have h : ((l+1:ℕ):ℝ)*(-t)=-Real.log (((l:ℝ)+1)/k) := by
      push_cast
      unfold t
      field_simp
    rw [h,Real.exp_neg,Real.exp_log (by linarith)]
    field_simp
  obtain ⟨D,hD,hd⟩ := ia_bound G k l hk hl hG p hp hp'
  have hbpow : b^l ≤ 1 := pow_le_one₀ hb₀.le hb₁
  have hpb := mul_le_mul_of_nonneg_left hbpow hp
  have hcost : p+p*(1-p)^l+2/(k:ℝ)*(1-p)^(l+1) ≤
      2/((l:ℝ)+1)*(1+Real.log (((l:ℝ)+1)/k)) := by
    rw [show 1-p=b by dsimp [p]; ring,he]
    have ht' : 2/(k:ℝ)*(k/((l:ℝ)+1))=2/((l:ℝ)+1) := by field_simp
    rw [ht']
    calc
      _ ≤ 2*t+2/((l:ℝ)+1) := by linarith
      _ = _ := by unfold t; ring
  refine ⟨D,hD,hd.trans ?_⟩
  calc
    _ ≤ (Fintype.card V:ℝ)*(2/((l:ℝ)+1)*(1+Real.log (((l:ℝ)+1)/k))) :=
      mul_le_mul_of_nonneg_left hcost (by positivity)
    _ = _ := by ring

/-- 顶点连通度下界蕴含真实最小度数下界：删除一个顶点的全部邻点会孤立它。 -/
theorem ia_degree_vertex (l : ℕ) (h : VertexConnected G l) (x : V) : l ≤ G.degree x := by
  classical
  by_contra! hn
  let D := ia_N G x
  have hD : D.card < l := by rw [show D.card=G.degree x from ia_N_card G x]; exact hn
  have hx : x∉D := by simp [D,ia_N]
  have hsize : (insert x D).card < Fintype.card V := by
    rw [card_insert_of_notMem hx]
    have := h.1
    omega
  have he : ∃ y, y∉insert x D := by
    by_contra! hu
    have he : insert x D=univ := eq_univ_iff_forall.mpr hu
    rw [he,card_univ] at hsize
    omega
  obtain ⟨y,hy⟩ := he
  have hy' : y∉D := fun h => hy (mem_insert_of_mem h)
  have stay {v : V} (p : Via G (·∉D) x v) : v=x := by
    induction p with
    | refl _ => rfl
    | @tail a b p hab hb ih =>
      subst a
      exact (hb (mem_filter.mpr ⟨mem_univ _,hab⟩)).elim
  exact hy (mem_insert.mpr (Or.inl (stay (h.2 D hD x y hx hy'))))

/-- 边连通度下界同样蕴含度数下界：单点割正好列出该点的邻边。 -/
theorem ia_degree_edge (l : ℕ) (hV : 1 < Fintype.card V) (h : ic_edgeConnected G l) (x : V) :
    l ≤ G.degree x := by
  let f : V ↪ (V × V) := ⟨fun y => (x,y),fun _ _ e => (Prod.mk.inj e).2⟩
  have he : ic_cut G {x}=(ia_N G x).map f := by
    ext ⟨a,b⟩
    constructor
    · intro h
      obtain ⟨hmem,hadj⟩ := mem_filter.mp h
      obtain ⟨ha,hb⟩ := mem_product.mp hmem
      obtain rfl := mem_singleton.mp ha
      exact mem_map.mpr ⟨b,mem_filter.mpr ⟨mem_univ _,hadj⟩,rfl⟩
    · intro h
      obtain ⟨y,hy,h'⟩ := mem_map.mp h
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj h'
      have ha := (mem_filter.mp hy).2
      exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_singleton_self _,mem_sdiff.mpr ⟨mem_univ _,fun h => G.irrefl (mem_singleton.mp h ▸ ha)⟩⟩,ha⟩
  have hn : ({x}:Finset V)≠univ := by
    intro h; have he := congrArg Finset.card h; simp at he; omega
  have h' := h {x} (singleton_nonempty _) hn
  rw [he,card_map,ia_N_card] at h'
  exact h'

/-- 对顶点连通或边连通的图，显式对数上界直接适用。 -/
theorem ia_connected_log_bound (k l : ℕ) (hk : 2 ≤ k) (hl : 2 ≤ l) (hkl : k ≤ l+1)
    (h : VertexConnected G l ∨ (1 < Fintype.card V ∧ ic_edgeConnected G l)) :
    ∃ D : Finset V, TotalIsolating G k D ∧
      (D.card:ℝ) ≤ 2*(Fintype.card V:ℝ)/((l:ℝ)+1)*(1+Real.log (((l:ℝ)+1)/k)) :=
  ia_log_bound G k l hk hl hkl (fun v => h.elim (fun hv => ia_degree_vertex G l hv v)
    (fun he => ia_degree_edge G l he.1 he.2 v))

end TotalCliqueIsolation
