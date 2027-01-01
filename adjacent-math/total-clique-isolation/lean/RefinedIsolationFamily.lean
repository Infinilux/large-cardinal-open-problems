module
public import InfiniteIsolationFamilies

@[expose] public section
open Finset
namespace TotalCliqueIsolation

/-- 每组 l+1 个核心点；每个支持只漏掉本组对应的一个核心点。 -/
abbrev ir_V (m k l : ℕ) := Fin m × Fin (l+1) × Fin (k+2)

def ir_G (m k l : ℕ) : SimpleGraph (ir_V m k l) where
  Adj x y := x≠y ∧
    ((x.2.2.val=k+1 ∧ y.2.2.val=k+1) ∨
      (x.1=y.1 ∧ x.2.1=y.2.1 ∧ x.2.2.val ≤ k ∧ y.2.2.val ≤ k) ∨
      (x.1=y.1 ∧ x.2.1≠y.2.1 ∧
        ((x.2.2.val=k ∧ y.2.2.val=k+1) ∨ (x.2.2.val=k+1 ∧ y.2.2.val=k))))
  symm := ⟨by intro x y h; simpa [ne_comm,eq_comm,and_comm,and_left_comm,and_assoc,or_comm,or_left_comm,or_assoc] using h⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance ir_decAdj (m k l : ℕ) : DecidableRel (ir_G m k l).Adj := by
  intro x y
  change Decidable (_ ∧ (_ ∨ _))
  infer_instance

def ir_support {m k l : ℕ} (i : Fin m) (j : Fin (l+1)) : ir_V m k l := (i,j,⟨k,by omega⟩)
def ir_core {m k l : ℕ} (i : Fin m) (j : Fin (l+1)) : ir_V m k l := (i,j,⟨k+1,by omega⟩)

theorem ir_adj_attach {m k l : ℕ} (i : Fin m) (j b : Fin (l+1)) (h : j≠b) :
    (ir_G m k l).Adj (ir_support i j) (ir_core i b) := by
  exact ⟨by intro e; have he : j=b := congrArg (fun x : ir_V m k l => x.2.1) e; exact h he,
    Or.inr (Or.inr ⟨rfl,h,Or.inl ⟨rfl,rfl⟩⟩)⟩

/-- 附属原团、原团与支持的合体，以及公共核心。 -/
def ir_Q (m k l : ℕ) (i : Fin m) (j : Fin (l+1)) : Finset (ir_V m k l) :=
  univ.map ⟨fun a : Fin k => (i,j,⟨a.val,by omega⟩),
    fun a b h => Fin.ext (congrArg (fun z => z.2.2.val) h)⟩

def ir_piece (m k l : ℕ) (i : Fin m) (j : Fin (l+1)) : Finset (ir_V m k l) :=
  univ.map ⟨fun a : Fin (k+1) => (i,j,⟨a.val,by omega⟩),
    fun a b h => Fin.ext (congrArg (fun z => z.2.2.val) h)⟩

def ir_allcore (m k l : ℕ) : Finset (ir_V m k l) :=
  univ.map ⟨fun z : Fin m × Fin (l+1) => ir_core z.1 z.2,
    fun _ _ h => Prod.ext (congrArg (fun z : ir_V m k l => z.1) h) (congrArg (fun v : ir_V m k l => v.2.1) h)⟩

theorem ir_Q_mem {m k l : ℕ} (i : Fin m) (j : Fin (l+1)) (v : ir_V m k l) :
    v∈ir_Q m k l i j ↔ v.1=i ∧ v.2.1=j ∧ v.2.2.val<k := by
  constructor
  · intro h
    obtain ⟨a,_,rfl⟩ := mem_map.mp h
    exact ⟨rfl,rfl,a.isLt⟩
  · rintro ⟨h₁,h₂,h₃⟩
    exact mem_map.mpr ⟨⟨v.2.2.val,h₃⟩,mem_univ _,Prod.ext h₁.symm (Prod.ext h₂.symm (Fin.ext rfl))⟩

theorem ir_piece_mem {m k l : ℕ} (i : Fin m) (j : Fin (l+1)) (v : ir_V m k l) :
    v∈ir_piece m k l i j ↔ v.1=i ∧ v.2.1=j ∧ v.2.2.val ≤ k := by
  constructor
  · intro h
    obtain ⟨a,_,rfl⟩ := mem_map.mp h
    exact ⟨rfl,rfl,by change a.val ≤ k; omega⟩
  · rintro ⟨h₁,h₂,h₃⟩
    exact mem_map.mpr ⟨⟨v.2.2.val,by omega⟩,mem_univ _,Prod.ext h₁.symm (Prod.ext h₂.symm (Fin.ext rfl))⟩

theorem ir_allcore_mem {m k l : ℕ} (v : ir_V m k l) :
    v∈ir_allcore m k l ↔ v.2.2.val=k+1 := by
  constructor
  · intro h; obtain ⟨⟨i,j⟩,_,rfl⟩ := mem_map.mp h; rfl
  · intro h
    exact mem_map.mpr ⟨(v.1,v.2.1),mem_univ _,Prod.ext rfl (Prod.ext rfl (Fin.ext h.symm))⟩

theorem ir_piece_clique {m k l : ℕ} (i : Fin m) (j : Fin (l+1)) :
    Clique (ir_G m k l) (k+1) (ir_piece m k l i j) := by
  refine ⟨by simp [ir_piece],?_⟩
  intro x hx y hy hne
  obtain ⟨h₁,h₂,h₃⟩ := (ir_piece_mem i j x).mp hx
  obtain ⟨h₄,h₅,h₆⟩ := (ir_piece_mem i j y).mp hy
  exact ⟨hne,Or.inr (Or.inl ⟨h₁.trans h₄.symm,h₂.trans h₅.symm,h₃,h₆⟩)⟩

theorem ir_Q_clique {m k l : ℕ} (i : Fin m) (j : Fin (l+1)) :
    Clique (ir_G m k l) k (ir_Q m k l i j) := by
  refine ⟨by simp [ir_Q],?_⟩
  intro x hx y hy hne
  obtain ⟨h₁,h₂,h₃⟩ := (ir_Q_mem i j x).mp hx
  obtain ⟨h₄,h₅,h₆⟩ := (ir_Q_mem i j y).mp hy
  exact (ir_piece_clique i j).2 _ ((ir_piece_mem i j x).mpr ⟨h₁,h₂,h₃.le⟩) _
    ((ir_piece_mem i j y).mpr ⟨h₄,h₅,h₆.le⟩) hne

def ir_PD {m k l : ℕ} (D : Finset (ir_V m k l)) (i : Fin m) (j : Fin (l+1)) :=
  D.filter (fun v => v.1=i ∧ v.2.1=j ∧ v.2.2.val ≤ k)

def ir_CD {m k l : ℕ} (D : Finset (ir_V m k l)) (i : Fin m) :=
  D.filter (fun v => v.1=i ∧ v.2.2.val=k+1)

/-- 原团仅能由本合体支配，每个合体必须有一个选中顶点。 -/
theorem ir_piece_pos {m k l : ℕ} (D : Finset (ir_V m k l))
    (hD : TotalIsolating (ir_G m k l) k D) (i : Fin m) (j : Fin (l+1)) :
    0<(ir_PD D i j).card := by
  obtain ⟨x,hx,hdom⟩ := hD.2 _ (ir_Q_clique i j)
  obtain ⟨h₁,h₂,h₃⟩ := (ir_Q_mem _ _ _).mp hx
  apply card_pos.mpr
  rcases hdom with h|⟨v,hv,he⟩
  · exact ⟨x,mem_filter.mpr ⟨h,h₁,h₂,h₃.le⟩⟩
  · rcases he.2 with h|h|h
    · omega
    · exact ⟨v,mem_filter.mpr ⟨hv,h.1.trans h₁,h.2.1.trans h₂,h.2.2.1⟩⟩
    · have := h.2.2; omega

/-- 仅取一个顶点的合体只能借助同组、非遗漏的核心邻点满足总性。 -/
theorem ir_one_piece {m k l : ℕ} (D : Finset (ir_V m k l))
    (hD : TotalIsolating (ir_G m k l) k D) (i : Fin m) (j : Fin (l+1))
    (h : (ir_PD D i j).card<2) : ∃ v∈ir_CD D i, v.2.1≠j := by
  obtain ⟨u,hu⟩ := card_pos.mp (ir_piece_pos D hD i j)
  obtain ⟨huD,hu₁,hu₂,hu₃⟩ := mem_filter.mp hu
  obtain ⟨v,hv,he⟩ := hD.1 u huD
  rcases he.2 with h'|h'|h'
  · omega
  · have hv' : v∈ir_PD D i j := mem_filter.mpr ⟨hv,h'.1.symm.trans hu₁,h'.2.1.symm.trans hu₂,h'.2.2.2⟩
    have := card_le_one.mp (show (ir_PD D i j).card ≤ 1 by omega) u hu v hv'
    exact (he.1 this).elim
  · rcases h'.2.2 with h''|h''
    · exact ⟨v,mem_filter.mpr ⟨hv,h'.1.symm.trans hu₁,h''.2⟩,fun e => h'.2.1 (hu₂.trans e.symm)⟩
    · omega

theorem ir_group_count {m k l : ℕ} (D : Finset (ir_V m k l)) (i : Fin m) :
    (D.filter (fun v => v.1=i)).card=(ir_CD D i).card+∑ j : Fin (l+1), (ir_PD D i j).card := by
  let N := D.filter (fun v => v.1=i ∧ v.2.2.val ≤ k)
  have hpart : D.filter (fun v => v.1=i)=ir_CD D i∪N := by
    ext v
    simp only [ir_CD,N,mem_filter,mem_union]
    have ht : v.2.2.val=k+1 ∨ v.2.2.val ≤ k := by omega
    tauto
  have hdis : Disjoint (ir_CD D i) N := by
    rw [disjoint_left]
    intro v hv hw
    have := (mem_filter.mp hv).2.2
    have := (mem_filter.mp hw).2.2
    omega
  have hN : N.card=∑ j : Fin (l+1), (ir_PD D i j).card := by
    rw [card_eq_sum_card_fiberwise (f:=fun v => v.2.1) (t:=univ) (fun v hv => mem_univ _)]
    apply sum_congr rfl
    intro j _
    congr 1
    ext v
    simp only [N,ir_PD,mem_filter]
    tauto
  rw [hpart,card_union_of_disjoint hdis,hN]

/-- 核心取 0、1、至少 2 个点的三种情形都至少需 l+3 点。 -/
theorem ir_group_lower {m k l : ℕ} (hl : 1 ≤ l) (D : Finset (ir_V m k l))
    (hD : TotalIsolating (ir_G m k l) k D) (i : Fin m) :
    l+3 ≤ (D.filter (fun v => v.1=i)).card := by
  rw [ir_group_count]
  have hp (j : Fin (l+1)) := ir_piece_pos D hD i j
  have hsum : l+1 ≤ ∑ j : Fin (l+1), (ir_PD D i j).card := by
    calc
      l+1 = ∑ _j : Fin (l+1), (1:ℕ) := by simp
      _ ≤ _ := sum_le_sum (fun j _ => hp j)
  by_cases h : 2 ≤ (ir_CD D i).card
  · omega
  · rcases (show (ir_CD D i).card=0 ∨ (ir_CD D i).card=1 by omega) with hz|ho
    · have hh (j : Fin (l+1)) : 2 ≤ (ir_PD D i j).card := by
        by_contra! h
        obtain ⟨v,hv,_⟩ := ir_one_piece D hD i j h
        have := card_pos.mpr ⟨v,hv⟩
        omega
      have hs : 2*(l+1) ≤ ∑ j : Fin (l+1), (ir_PD D i j).card := by
        simpa [mul_comm] using (sum_le_sum (s:=univ) (f:=fun _ : Fin (l+1) => 2) (fun j _ => hh j))
      omega
    · obtain ⟨v,hv⟩ := card_eq_one.mp ho
      have hh : 2 ≤ (ir_PD D i v.2.1).card := by
        by_contra! h
        obtain ⟨w,hw,hne⟩ := ir_one_piece D hD i v.2.1 h
        rw [hv,mem_singleton] at hw
        exact hne (congrArg (fun z : ir_V m k l => z.2.1) hw)
      have hs := sum_le_sum (s:=(univ : Finset (Fin (l+1))).erase v.2.1)
        (f:=fun _ => 1) (fun j _ => hp j)
      have he := sum_erase_add (s:=univ) (f:=fun j => (ir_PD D i j).card) (mem_univ v.2.1)
      simp [card_erase_of_mem (mem_univ v.2.1)] at hs
      omega

theorem ir_lower {m k l : ℕ} (hl : 1 ≤ l) (D : Finset (ir_V m k l))
    (hD : TotalIsolating (ir_G m k l) k D) : m*(l+3) ≤ D.card := by
  rw [card_eq_sum_card_fiberwise (f:=Prod.fst) (t:=univ) (fun v hv => mem_univ _)]
  simpa using (sum_le_sum (s:=univ) (f:=fun _ : Fin m => l+3) (fun i _ => ir_group_lower hl D hD i))

/-- 每组全取支持，再取两个不同核心点，达到下界并支配全图。 -/
theorem ir_exact (m k l : ℕ) (hk : 0<k) (hl : 1 ≤ l) :
    ExactNumber (ir_G m k l) k (m*(l+3)) := by
  let S : Finset (ir_V m k l) := univ.map ⟨fun z : Fin m × Fin (l+1) => ir_support z.1 z.2,
    fun a b h => Prod.ext (congrArg (fun z : ir_V m k l => z.1) h) (congrArg (fun z : ir_V m k l => z.2.1) h)⟩
  let C : Finset (ir_V m k l) := univ.map ⟨fun z : Fin m × Fin 2 => ir_core z.1 ⟨z.2.val,by omega⟩,
    fun a b h => Prod.ext (congrArg (fun z : ir_V m k l => z.1) h) (Fin.ext (congrArg (fun z : ir_V m k l => z.2.1.val) h))⟩
  let D := S∪C
  let o : Fin (l+1) := ⟨0,by omega⟩
  let e : Fin (l+1) := ⟨1,by omega⟩
  have hS (i : Fin m) (j : Fin (l+1)) : ir_support i j∈D := mem_union_left _ (mem_map.mpr ⟨(i,j),mem_univ _,rfl⟩)
  have hC₀ (i : Fin m) : ir_core i o∈D := mem_union_right _ (mem_map.mpr ⟨(i,0),mem_univ _,rfl⟩)
  have hC₁ (i : Fin m) : ir_core i e∈D := mem_union_right _ (mem_map.mpr ⟨(i,1),mem_univ _,rfl⟩)
  have hne : o≠e := by intro h; have he := congrArg Fin.val h; change 0=1 at he; omega
  have hs (i : Fin m) (j : Fin (l+1)) : ∃ v∈D, (ir_G m k l).Adj (ir_support i j) v := by
    by_cases h : j=o
    · exact ⟨_,hC₁ i,ir_adj_attach i j e (h ▸ hne)⟩
    · exact ⟨_,hC₀ i,ir_adj_attach i j o h⟩
  have hc (i : Fin m) (j : Fin (l+1)) : ∃ v∈D, (ir_G m k l).Adj (ir_core i j) v := by
    by_cases h : j=o
    · exact ⟨_,hS i e,((ir_G m k l).adj_comm _ _).mp (ir_adj_attach i e j (fun h' => hne (h.symm.trans h'.symm)))⟩
    · exact ⟨_,hS i o,((ir_G m k l).adj_comm _ _).mp (ir_adj_attach i o j (Ne.symm h))⟩
  have hd : Disjoint S C := by
    rw [disjoint_left]
    intro x hx hy
    obtain ⟨⟨i,j⟩,_,rfl⟩ := mem_map.mp hx
    obtain ⟨⟨u,v⟩,_,he⟩ := mem_map.mp hy
    have h := congrArg (fun z : ir_V m k l => z.2.2.val) he
    change k+1=k at h
    omega
  refine ⟨⟨D,⟨?_,?_⟩,?_⟩,fun D h => ir_lower hl D h⟩
  · intro v hv
    rcases mem_union.mp hv with h|h
    · obtain ⟨⟨i,j⟩,_,rfl⟩ := mem_map.mp h
      exact hs i j
    · obtain ⟨⟨i,j⟩,_,rfl⟩ := mem_map.mp h
      exact hc i _
  · intro A hA
    obtain ⟨v,hv⟩ := card_pos.mp (by rw [hA.1]; exact hk)
    refine ⟨v,hv,?_⟩
    by_cases h : v.2.2.val=k+1
    · have e' : v=ir_core v.1 v.2.1 := Prod.ext rfl (Prod.ext rfl (Fin.ext h))
      obtain ⟨u,hu,he⟩ := hc v.1 v.2.1
      exact Or.inr ⟨u,hu,((ir_G m k l).adj_comm _ _).mp (e' ▸ he)⟩
    · by_cases h' : v=ir_support v.1 v.2.1
      · exact Or.inl (h' ▸ hS v.1 v.2.1)
      · exact Or.inr ⟨_,hS v.1 v.2.1,⟨Ne.symm h',Or.inr (Or.inl ⟨rfl,rfl,le_rfl,by omega⟩)⟩⟩
  · change (S∪C).card=_
    rw [card_union_of_disjoint hd]
    simp [S,C]
    ring

/-- 若团未被二分，则它整个在割的一侧。 -/
theorem ir_unsplit {V : Type*} [DecidableEq V] (A B : Finset V)
    (h : ¬((B∩A).Nonempty ∧ (B\A).Nonempty)) : B⊆A ∨ Disjoint B A := by
  by_cases h' : B⊆A
  · exact Or.inl h'
  · right
    rw [disjoint_left]
    intro x hx hxA
    apply h
    rw [←sdiff_eq_empty_iff_subset,←not_nonempty_iff_eq_empty] at h'
    push Not at h'
    exact ⟨⟨x,mem_inter.mpr ⟨hx,hxA⟩⟩,h'⟩

/-- 单个支持的关联核心恰有 l 个；两者处于割的异侧时给出 l 条不同割边。 -/
theorem ir_attach_cut {m k l : ℕ} (A : Finset (ir_V m k l)) (i : Fin m) (j : Fin (l+1))
    (h : (ir_support i j∈A ∧ Disjoint (ir_allcore m k l) A) ∨
      (ir_support i j∉A ∧ ir_allcore m k l⊆A)) :
    l ≤ (ic_cut (ir_G m k l) A).card := by
  let f : Fin (l+1) ↪ (ir_V m k l × ir_V m k l) :=
    ⟨fun b => if ir_support i j∈A then (ir_support i j,ir_core i b) else (ir_core i b,ir_support i j),by
      intro b c e
      split_ifs at e
      · exact congrArg (fun v => v.2.1) (Prod.mk.inj e).2
      · exact congrArg (fun v => v.2.1) (Prod.mk.inj e).1⟩
  have he : ((univ.erase j).map f)⊆ic_cut (ir_G m k l) A := by
    intro z hz
    obtain ⟨b,hb,rfl⟩ := mem_map.mp hz
    have hbj := (mem_erase.mp hb).1
    have hc : ir_core i b∈ir_allcore m k l := (ir_allcore_mem _).mpr rfl
    have he := ir_adj_attach (k:=k) i j b hbj.symm
    rcases h with ⟨hs,hC⟩|⟨hs,hC⟩
    · change (if _ then _ else _)∈ic_cut (ir_G m k l) A
      rw [ite_eq_left hs]
      exact mem_filter.mpr ⟨mem_product.mpr ⟨hs,mem_sdiff.mpr ⟨mem_univ _,disjoint_left.mp hC hc⟩⟩,he⟩
    · change (if _ then _ else _)∈ic_cut (ir_G m k l) A
      rw [ite_eq_right hs]
      exact mem_filter.mpr ⟨mem_product.mpr ⟨hC hc,mem_sdiff.mpr ⟨mem_univ _,hs⟩⟩,((ir_G m k l).adj_comm _ _).mp he⟩
  simpa [card_erase_of_mem (mem_univ j)] using card_le_card he

theorem ir_edge_connected (m k l : ℕ) (hm : 1 ≤ m) (hl : 1 ≤ l) (hk : l ≤ k) :
    ic_edgeConnected (ir_G m k l) l := by
  intro A hA hn
  let C := ir_allcore m k l
  let K := ir_piece m k l
  by_cases hC : (C∩A).Nonempty ∧ (C\A).Nonempty
  · have he := ic_cut_clique (ir_G m k l) A C (by
      intro x hx y hy hne
      exact ⟨hne,Or.inl ⟨(ir_allcore_mem _).mp hx,(ir_allcore_mem _).mp hy⟩⟩) hC.1 hC.2
    have hc : C.card=m*(l+1) := by simp [C,ir_allcore]
    have := Nat.mul_le_mul_right (l+1) hm
    omega
  by_cases hK : ∃ i j, (K i j∩A).Nonempty ∧ (K i j\A).Nonempty
  · obtain ⟨i,j,hi,hj⟩ := hK
    have he := ic_cut_clique (ir_G m k l) A (K i j) (ir_piece_clique i j).2 hi hj
    rw [(ir_piece_clique i j).1] at he
    omega
  have hCA := ir_unsplit A C hC
  have hKA (i : Fin m) (j : Fin (l+1)) := ir_unsplit A (K i j) (fun h => hK ⟨i,j,h⟩)
  rcases hCA with hC'|hC'
  · have hx : ∃ x, x∉A := by by_contra! hx; exact hn (eq_univ_iff_forall.mpr hx)
    obtain ⟨x,hx⟩ := hx
    have hxK : x∈K x.1 x.2.1 := (ir_piece_mem _ _ _).mpr ⟨rfl,rfl,by
      by_contra! h; exact hx (hC' ((ir_allcore_mem _).mpr (by omega)))⟩
    have hS : ir_support x.1 x.2.1∈K x.1 x.2.1 := (ir_piece_mem _ _ _).mpr ⟨rfl,rfl,le_rfl⟩
    rcases hKA x.1 x.2.1 with h|h
    · exact (hx (h hxK)).elim
    · exact ir_attach_cut A x.1 x.2.1 (Or.inr ⟨fun h' => disjoint_left.mp h hS h',hC'⟩)
  · obtain ⟨x,hx⟩ := hA
    have hxK : x∈K x.1 x.2.1 := (ir_piece_mem _ _ _).mpr ⟨rfl,rfl,by
      by_contra! h; exact disjoint_left.mp hC' ((ir_allcore_mem _).mpr (by omega)) hx⟩
    have hS : ir_support x.1 x.2.1∈K x.1 x.2.1 := (ir_piece_mem _ _ _).mpr ⟨rfl,rfl,le_rfl⟩
    rcases hKA x.1 x.2.1 with h|h
    · exact ir_attach_cut A x.1 x.2.1 (Or.inl ⟨h hS,hC'⟩)
    · exact (disjoint_left.mp h hxK hx).elim

/-- 取一个完整附属合体为割的一侧，割边恰是支持的 l 个核心邻接；连通度也达到 l。 -/
theorem ir_cut_exact {m k l : ℕ} (i : Fin m) (j : Fin (l+1)) :
    (ic_cut (ir_G m k l) (ir_piece m k l i j)).card=l := by
  let A := ir_piece m k l i j
  let f : Fin (l+1) ↪ (ir_V m k l × ir_V m k l) :=
    ⟨fun b => (ir_support i j,ir_core i b),fun _ _ h => congrArg (fun v => v.2.2.1) h⟩
  have he : ic_cut (ir_G m k l) A=(univ.erase j).map f := by
    ext z
    constructor
    · intro hz
      obtain ⟨hxy,hadj⟩ := mem_filter.mp hz
      obtain ⟨hx,hy⟩ := mem_product.mp hxy
      obtain ⟨hx₁,hx₂,hx₃⟩ := (ir_piece_mem i j z.1).mp hx
      have hy' := (mem_sdiff.mp hy).2
      rcases hadj.2 with ⟨h,_⟩|⟨h₁,h₂,h₃,h₄⟩|⟨h₁,h₂,h₃⟩
      · omega
      · exact (hy' ((ir_piece_mem i j z.2).mpr ⟨h₁.symm.trans hx₁,h₂.symm.trans hx₂,h₄⟩)).elim
      · rcases h₃ with ⟨ha,hb⟩|⟨ha,hb⟩
        · have hne : z.2.2.1≠j := fun h => h₂ (hx₂.trans h.symm)
          exact mem_map.mpr ⟨z.2.2.1,mem_erase.mpr ⟨hne,mem_univ _⟩,
            Prod.ext (Prod.ext hx₁.symm (Prod.ext hx₂.symm (Fin.ext ha.symm)))
              (Prod.ext (h₁.symm.trans hx₁).symm (Prod.ext rfl (Fin.ext hb.symm)))⟩
        · omega
    · rintro hz
      obtain ⟨b,hb,rfl⟩ := mem_map.mp hz
      have hbj := (mem_erase.mp hb).1
      have hS : ir_support i j∈A := (ir_piece_mem _ _ _).mpr ⟨rfl,rfl,le_rfl⟩
      have hC : ir_core i b∉A := by
        intro h
        have he := ((ir_piece_mem _ _ _).mp h).2.2
        change k+1 ≤ k at he
        omega
      exact mem_filter.mpr ⟨mem_product.mpr ⟨hS,mem_sdiff.mpr ⟨mem_univ _,hC⟩⟩,ir_adj_attach i j b hbj.symm⟩
  change (ic_cut (ir_G m k l) A).card=l
  rw [he,card_map,card_erase_of_mem (mem_univ j),card_univ,Fintype.card_fin]
  omega

/-- 第三个无限族：阶数 m(l+1)(k+2)，隔离数 m(l+3)，边连通度至少 l。 -/
theorem ir_family (m k l : ℕ) (hm : 2 ≤ m) (hl : 2 ≤ l) (hk : l ≤ k) :
    Fintype.card (ir_V m k l)=m*(l+1)*(k+2) ∧
      (∃ A : Finset (ir_V m k l), A.Nonempty ∧ A≠univ ∧ (ic_cut (ir_G m k l) A).card=l) ∧
      (∀ T : Finset (Sym2 (ir_V m k l)), T.card<l → Connected (ic_remove (ir_G m k l) T)) ∧
      ExactNumber (ir_G m k l) k (m*(l+3)) := by
  refine ⟨by simp [mul_assoc],?_,ic_edge_delete _ _ (ir_edge_connected m k l (by omega) (by omega) hk),
    ir_exact _ _ _ (by omega) (by omega)⟩
  let i : Fin m := ⟨0,by omega⟩
  let j : Fin (l+1) := 0
  refine ⟨ir_piece m k l i j,⟨ir_support i j,(ir_piece_mem _ _ _).mpr ⟨rfl,rfl,le_rfl⟩⟩,?_,ir_cut_exact i j⟩
  intro h
  have hC : ir_core (k:=k) i j∈ir_piece m k l i j := h ▸ mem_univ _
  have he := ((ir_piece_mem _ _ _).mp hC).2.2
  change k+1 ≤ k at he
  omega

end TotalCliqueIsolation
