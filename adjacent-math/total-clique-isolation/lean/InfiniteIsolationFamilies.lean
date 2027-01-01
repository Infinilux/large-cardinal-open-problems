module
public import ConnectivitySmallOrder
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Tactic

@[expose] public section
open Finset
namespace TotalCliqueIsolation

/-- 每组包含 k 个原团顶点、s 个支持顶点和 l 个核心顶点。 -/
abbrev ic_V (m k s l : ℕ) := Fin m × Fin (k+s+l)

/-- 核心整体成团，每组内部除原团到核心外均连边。 -/
def ic_G (m k s l : ℕ) : SimpleGraph (ic_V m k s l) where
  Adj u v := u≠v ∧ ((k+s ≤ u.2.val ∧ k+s ≤ v.2.val) ∨
    (u.1=v.1 ∧ ¬(u.2.val < k ∧ k+s ≤ v.2.val) ∧ ¬(v.2.val < k ∧ k+s ≤ u.2.val)))
  symm := ⟨by intro u v h; simpa [ne_comm,eq_comm,and_comm,and_left_comm,and_assoc] using h⟩
  loopless := ⟨by intro u h; exact h.1 rfl⟩

instance ic_decAdj (m k s l : ℕ) : DecidableRel (ic_G m k s l).Adj := by
  intro u v
  change Decidable (_ ∧ (_ ∨ _))
  infer_instance

def ic_Q (m k s l : ℕ) (i : Fin m) : Fin k ↪ ic_V m k s l :=
  ⟨fun j => (i,⟨j.val,by omega⟩),fun a b h => Fin.ext (congrArg (fun z => z.2.val) h)⟩

def ic_S (m k s l : ℕ) (i : Fin m) : Fin s ↪ ic_V m k s l :=
  ⟨fun j => (i,⟨k+j.val,by omega⟩),by
    intro a b h
    have h' := congrArg (fun z : ic_V m k s l => z.2.val) h
    apply Fin.ext; change k+a.val=k+b.val at h'; omega⟩

def ic_C (m k s l : ℕ) (i : Fin m) : Fin l ↪ ic_V m k s l :=
  ⟨fun j => (i,⟨k+s+j.val,by omega⟩),by
    intro a b h
    have h' := congrArg (fun z : ic_V m k s l => z.2.val) h
    apply Fin.ext; change k+s+a.val=k+s+b.val at h'; omega⟩

theorem ic_adj (m k s l : ℕ) (u v : ic_V m k s l) :
    (ic_G m k s l).Adj u v ↔ u≠v ∧ ((k+s ≤ u.2.val ∧ k+s ≤ v.2.val) ∨
      (u.1=v.1 ∧ ¬(u.2.val < k ∧ k+s ≤ v.2.val) ∧ ¬(v.2.val < k ∧ k+s ≤ u.2.val))) := Iff.rfl

theorem ic_support_adj (m k s l : ℕ) (i : Fin m) (a : Fin s) (x : ic_V m k s l)
    (hg : x.1=i) (hne : x≠ic_S m k s l i a) : (ic_G m k s l).Adj x (ic_S m k s l i a) := by
  rw [ic_adj]
  refine ⟨hne,Or.inr ⟨hg,?_,?_⟩⟩ <;> simp [ic_S]

theorem ic_core_adj (m k s l : ℕ) (i j : Fin m) (a b : Fin l)
    (hne : ic_C m k s l i a≠ic_C m k s l j b) :
    (ic_G m k s l).Adj (ic_C m k s l i a) (ic_C m k s l j b) :=
  ⟨hne,Or.inl ⟨by simp [ic_C],by simp [ic_C]⟩⟩

theorem ic_Q_clique (m k s l : ℕ) (i : Fin m) :
    Clique (ic_G m k s l) k (univ.map (ic_Q m k s l i)) := by
  refine ⟨by simp,?_⟩
  intro u hu v hv hn
  obtain ⟨a,_,rfl⟩ := mem_map.mp hu
  obtain ⟨b,_,rfl⟩ := mem_map.mp hv
  refine ⟨hn,Or.inr ⟨rfl,?_,?_⟩⟩
  · change ¬(a.val < k ∧ k+s ≤ b.val); omega
  · change ¬(b.val < k ∧ k+s ≤ a.val); omega

/-- 任一原团若被隔离，则本组必须选中原团或支持顶点，邻接的伙伴也必在本组。 -/
theorem ic_lower (m k s l : ℕ) (D : Finset (ic_V m k s l))
    (hD : TotalIsolating (ic_G m k s l) k D) : 2*m ≤ D.card := by
  have hlocal (i : Fin m) : 2 ≤ (D.filter (fun v => v.1=i)).card := by
    obtain ⟨u,hu,hd⟩ := hD.2 _ (ic_Q_clique m k s l i)
    obtain ⟨a,_,rfl⟩ := mem_map.mp hu
    have hex : ∃ v∈D, v.1=i ∧ v.2.val < k+s := by
      rcases hd with h|⟨v,hv,h⟩
      · exact ⟨_,h,rfl,by change a.val < k+s; omega⟩
      · obtain ⟨_,h⟩ := (ic_adj _ _ _ _ _ _).mp h
        change (k+s ≤ v.2.val ∧ k+s ≤ a.val) ∨
          (v.1=i ∧ ¬(v.2.val < k ∧ k+s ≤ a.val) ∧ ¬(a.val < k ∧ k+s ≤ v.2.val)) at h
        rcases h with ⟨_,h⟩|⟨hi,_,hc⟩
        · omega
        · exact ⟨v,hv,hi,by omega⟩
    obtain ⟨v,hv,hi,hv'⟩ := hex
    obtain ⟨w,hw,hvw⟩ := hD.1 v hv
    obtain ⟨hne,he⟩ := (ic_adj _ _ _ _ _ _).mp hvw
    have hw' : w.1=i := by
      rcases he with ⟨h,_⟩|⟨h,_,_⟩
      · omega
      · exact h.symm.trans hi
    have hsub : ({v,w} : Finset (ic_V m k s l))⊆D.filter (fun v => v.1=i) := by
      intro z hz
      simp only [mem_insert,mem_singleton] at hz
      rcases hz with rfl|rfl
      · exact mem_filter.mpr ⟨hv,hi⟩
      · exact mem_filter.mpr ⟨hw,hw'⟩
    simpa [card_pair hne] using card_le_card hsub
  rw [card_eq_sum_card_fiberwise (f:=Prod.fst) (t:=univ) (fun x hx => mem_univ _)]
  calc
    _ = ∑ i : Fin m, (2:ℕ) := by simp [mul_comm]
    _ ≤ _ := sum_le_sum (fun i _ => hlocal i)

/-- 每组各取一对相邻的支持和核心顶点，直接支配全图。 -/
theorem ic_exact (m k s l : ℕ) (hk : 0 < k) (hs : 0 < s) (hl : 0 < l) :
    ExactNumber (ic_G m k s l) k (2*m) := by
  let f : (Fin m × Bool) ↪ ic_V m k s l :=
    ⟨fun (i,b) => if b then ic_S m k s l i ⟨0,hs⟩ else ic_C m k s l i ⟨0,hl⟩,by
      rintro ⟨i,b⟩ ⟨j,c⟩ h
      cases b <;> cases c <;> simp [ic_S,ic_C] at h
      all_goals first | omega | exact congrArg (fun z => (z,Bool.false)) h | exact congrArg (fun z => (z,Bool.true)) h⟩
  let D := univ.map f
  have hS (i : Fin m) : ic_S m k s l i ⟨0,hs⟩∈D := mem_map.mpr ⟨(i,true),mem_univ _,rfl⟩
  have hC (i : Fin m) : ic_C m k s l i ⟨0,hl⟩∈D := mem_map.mpr ⟨(i,false),mem_univ _,rfl⟩
  have hne (i : Fin m) : ic_S m k s l i ⟨0,hs⟩≠ic_C m k s l i ⟨0,hl⟩ := by
    intro h; have he := congrArg (fun z : ic_V m k s l => z.2.val) h; change k=k+s at he; omega
  have hSC (i : Fin m) : (ic_G m k s l).Adj (ic_C m k s l i ⟨0,hl⟩) (ic_S m k s l i ⟨0,hs⟩) :=
    ic_support_adj _ _ _ _ i _ _ rfl (hne i).symm
  refine ⟨⟨D,⟨?_,?_⟩,by simp [D,mul_comm]⟩,ic_lower m k s l⟩
  · intro v hv
    obtain ⟨⟨i,b⟩,_,rfl⟩ := mem_map.mp hv
    cases b
    · exact ⟨_,hS i,hSC i⟩
    · exact ⟨_,hC i,(ic_G m k s l).adj_comm _ _ |>.mp (hSC i)⟩
  · intro A hA
    by_cases h : A.Nonempty
    · obtain ⟨v,hv⟩ := h
      refine ⟨v,hv,?_⟩
      by_cases h' : v=ic_S m k s l v.1 ⟨0,hs⟩
      · exact Or.inl (h' ▸ hS v.1)
      · exact Or.inr ⟨_,hS v.1,(ic_G m k s l).adj_comm _ _ |>.mp (ic_support_adj _ _ _ _ _ _ _ rfl h')⟩
    · have hAk : A.card=k := hA.1
      exfalso
      have : k=0 := by simpa [not_nonempty_iff_eq_empty.mp h] using hAk.symm
      omega

/-- 任意长度 l 的单射顶点族不能被不足 l 个删除顶点耗尽。 -/
theorem ic_survives {V : Type*} [DecidableEq V] (l : ℕ) (D : Finset V)
    (hD : D.card < l) (f : Fin l ↪ V) : ∃ j, f j∉D := by
  by_contra! hn
  have he : univ.map f⊆D := by
    intro v hv; obtain ⟨j,_,rfl⟩ := mem_map.mp hv; exact hn j
  have h' : l ≤ D.card := by simpa using card_le_card he
  exact (not_le_of_gt hD) h'

theorem ic_via_step {V : Type*} (G : SimpleGraph V) (P : V → Prop) {a b c : V}
    (h : Via G P a b) (hc : P c) (he : b≠c → G.Adj b c) : Via G P a c := by
  by_cases h' : b=c
  · simpa [h'] using h
  · exact Via.tail h (he h') hc

/-- 支持与核心各剩至少一顶点，故删去任意不足 l 个顶点仍连通。 -/
theorem ic_vertex_connected (m k l : ℕ) (hm : 0 < m) (hk : 0 < k) (hl : 0 < l) :
    VertexConnected (ic_G m k l l) l := by
  constructor
  · simp only [Fintype.card_prod,Fintype.card_fin]
    have h₀ : k+l+l ≤ m*(k+l+l) := by simpa using Nat.mul_le_mul_right (k+l+l) hm
    omega
  · intro D hD x y hx hy
    obtain ⟨a,ha⟩ := ic_survives l D hD (ic_S m k l l x.1)
    obtain ⟨b,hb⟩ := ic_survives l D hD (ic_C m k l l x.1)
    obtain ⟨c,hc⟩ := ic_survives l D hD (ic_C m k l l y.1)
    obtain ⟨d,hd⟩ := ic_survives l D hD (ic_S m k l l y.1)
    let G := ic_G m k l l
    have h₁ : Via G (·∉D) x (ic_S m k l l x.1 a) :=
      ic_via_step G _ (Via.refl hx) ha (ic_support_adj _ _ _ _ _ _ _ rfl)
    have h₂ : Via G (·∉D) x (ic_C m k l l x.1 b) :=
      ic_via_step G _ h₁ hb (fun h => (G.adj_comm _ _).mp (ic_support_adj _ _ _ _ _ _ _ rfl h.symm))
    have h₃ : Via G (·∉D) x (ic_C m k l l y.1 c) :=
      ic_via_step G _ h₂ hc (ic_core_adj _ _ _ _ _ _ _ _)
    have h₄ : Via G (·∉D) x (ic_S m k l l y.1 d) :=
      ic_via_step G _ h₃ hd (ic_support_adj _ _ _ _ _ _ _ rfl)
    exact ic_via_step G _ h₄ hy (fun h => (G.adj_comm _ _).mp (ic_support_adj _ _ _ _ _ _ _ rfl h.symm))

/-- 割边按从 A 到补集的唯一方向计数，所以每条无向边只计一次。 -/
def ic_cut {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (A : Finset V) : Finset (V × V) := (A.product (univ\A)).filter (fun p => G.Adj p.1 p.2)

def ic_edgeConnected {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (l : ℕ) : Prop := ∀ A : Finset V, A.Nonempty → A≠univ → l ≤ (ic_cut G A).card

/-- 删除的是无向边集合；由割条件推出删少于 l 条边仍连通。 -/
def ic_remove {V : Type*} (G : SimpleGraph V) (T : Finset (Sym2 V)) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ s(x,y)∉T
  symm := ⟨by intro x y h; exact ⟨(G.adj_comm _ _).mp h.1,by rw [Sym2.eq_swap]; exact h.2⟩⟩
  loopless := ⟨fun x h => G.irrefl h.1⟩

theorem ic_edge_delete {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (l : ℕ) (hG : ic_edgeConnected G l) (T : Finset (Sym2 V)) (hT : T.card < l) :
    Connected (ic_remove G T) := by
  classical
  intro x y
  by_contra hn
  let A := univ.filter (fun v => Via (ic_remove G T) (fun _ => True) x v)
  have hx : x∈A := mem_filter.mpr ⟨mem_univ _,Via.refl trivial⟩
  have hy : y∉A := fun h => hn (mem_filter.mp h).2
  let f (p : V × V) : Sym2 V := s(p.1,p.2)
  have hsub : (ic_cut G A).image f⊆T := by
    intro e he
    obtain ⟨⟨u,v⟩,hu,rfl⟩ := mem_image.mp he
    obtain ⟨huv,hadj⟩ := mem_filter.mp hu
    obtain ⟨hu,hv⟩ := mem_product.mp huv
    obtain ⟨_,hpath⟩ := mem_filter.mp hu
    by_contra ht
    exact (mem_sdiff.mp hv).2 (mem_filter.mpr ⟨mem_univ _,Via.tail hpath ⟨hadj,ht⟩ trivial⟩)
  have hinj : Set.InjOn f (ic_cut G A) := by
    rintro ⟨a,b⟩ ha ⟨c,d⟩ hc e
    obtain ⟨ha',hb⟩ := mem_product.mp (mem_filter.mp ha).1
    obtain ⟨hc',hd⟩ := mem_product.mp (mem_filter.mp hc).1
    rcases Sym2.eq_iff.mp e with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
    · exact Prod.ext h₁ h₂
    · exact ((mem_sdiff.mp hd).2 (h₁ ▸ ha')).elim
  have hcard := card_le_card hsub
  rw [card_image_of_injOn hinj] at hcard
  have hne : A≠univ := fun e => hy (e ▸ mem_univ y)
  exact (not_le_of_gt hT) ((hG A ⟨x,hx⟩ hne).trans hcard)

/-- 被割开的 t 点团自身已贡献至少 t−1 条割边。 -/
theorem ic_cut_clique {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (A K : Finset V) (hK : ∀ x∈K, ∀ y∈K, x≠y → G.Adj x y)
    (h₁ : (K∩A).Nonempty) (h₂ : (K\A).Nonempty) :
    K.card-1 ≤ (ic_cut G A).card := by
  have hs : (K∩A).product (K\A)⊆ic_cut G A := by
    rintro ⟨x,y⟩ h
    obtain ⟨hx,hy⟩ := mem_product.mp h
    obtain ⟨hxK,hxA⟩ := mem_inter.mp hx
    obtain ⟨hyK,hyA⟩ := mem_sdiff.mp hy
    exact mem_filter.mpr ⟨mem_product.mpr ⟨hxA,mem_sdiff.mpr ⟨mem_univ _,hyA⟩⟩,
      hK _ hxK _ hyK (fun e => hyA (e ▸ hxA))⟩
  have hc := card_le_card hs
  change #((K∩A) ×ˢ (K\A)) ≤ _ at hc
  rw [card_product] at hc
  have he := card_sdiff_add_card_inter K A
  have hp := card_pos.mpr h₁
  have hq := card_pos.mpr h₂
  have hn : 0 ≤ ((#(K∩A):ℤ)-1)*((#(K\A):ℤ)-1) := mul_nonneg (by omega) (by omega)
  zify [show 1 ≤ K.card by omega] at hc he ⊢
  nlinarith only [hc,he,hn]

/-- 单支持的每个原团连同支持是一个 k+1 点团。 -/
def ic_piece (m k l : ℕ) (i : Fin m) : Finset (ic_V m k 1 l) :=
  univ.map ⟨fun j : Fin (k+1) => (i,⟨j.val,by omega⟩),fun a b h => Fin.ext (congrArg (fun z => z.2.val) h)⟩

def ic_core (m k l : ℕ) : Finset (ic_V m k 1 l) :=
  univ.map ⟨fun (p : Fin m × Fin l) => ic_C m k 1 l p.1 p.2,by
    rintro ⟨i,a⟩ ⟨j,b⟩ h
    have hi : i=j := congrArg Prod.fst h
    subst j
    exact Prod.ext rfl ((ic_C m k 1 l i).injective h)⟩

theorem ic_piece_mem (m k l : ℕ) (i : Fin m) (v : ic_V m k 1 l) :
    v∈ic_piece m k l i ↔ v.1=i ∧ v.2.val < k+1 := by
  constructor
  · rintro h
    obtain ⟨a,_,rfl⟩ := mem_map.mp h
    exact ⟨rfl,a.isLt⟩
  · rintro ⟨h₁,h₂⟩
    exact mem_map.mpr ⟨⟨v.2.val,h₂⟩,mem_univ _,Prod.ext h₁.symm (Fin.ext rfl)⟩

theorem ic_core_mem (m k l : ℕ) (v : ic_V m k 1 l) :
    v∈ic_core m k l ↔ k+1 ≤ v.2.val := by
  constructor
  · rintro h; obtain ⟨⟨i,j⟩,_,rfl⟩ := mem_map.mp h; simp [ic_C]
  · intro h
    exact mem_map.mpr ⟨(v.1,⟨v.2.val-(k+1),by omega⟩),mem_univ _,Prod.ext rfl (Fin.ext (by simp [ic_C]; omega))⟩

theorem ic_piece_card (m k l : ℕ) (i : Fin m) : (ic_piece m k l i).card=k+1 := by simp [ic_piece]
theorem ic_core_card (m k l : ℕ) : (ic_core m k l).card=m*l := by simp [ic_core]

theorem ic_edge_connected (m k l : ℕ) (hm : 2 ≤ m) (hl : 1 ≤ l) (hk : l ≤ k) :
    ic_edgeConnected (ic_G m k 1 l) l := by
  intro A hA hn
  let G := ic_G m k 1 l
  let C := ic_core m k l
  let K := ic_piece m k l
  change l ≤ (ic_cut G A).card
  by_cases hC : (C∩A).Nonempty ∧ (C\A).Nonempty
  · have he := ic_cut_clique G A C (by
      intro x hx y hy hne
      exact ⟨hne,Or.inl ⟨(ic_core_mem _ _ _ _).mp hx,(ic_core_mem _ _ _ _).mp hy⟩⟩) hC.1 hC.2
    have hc : C.card=m*l := ic_core_card _ _ _
    have := Nat.mul_le_mul_right l hm
    omega
  by_cases hK : ∃ i, (K i∩A).Nonempty ∧ (K i\A).Nonempty
  · obtain ⟨i,hi,hj⟩ := hK
    have he := ic_cut_clique G A (K i) (by
      intro x hx y hy hne
      obtain ⟨h₁,h₂⟩ := (ic_piece_mem _ _ _ _ _).mp hx
      obtain ⟨h₃,h₄⟩ := (ic_piece_mem _ _ _ _ _).mp hy
      exact ⟨hne,Or.inr ⟨h₁.trans h₃.symm,by omega,by omega⟩⟩) hi hj
    have hc : (K i).card=k+1 := ic_piece_card _ _ _ _
    omega
  have hun (B : Finset (ic_V m k 1 l)) (h : ¬((B∩A).Nonempty ∧ (B\A).Nonempty)) :
      B⊆A ∨ Disjoint B A := by
    by_cases h' : B⊆A
    · exact Or.inl h'
    · right
      rw [disjoint_left]
      intro x hx hxA
      apply h
      rw [←sdiff_eq_empty_iff_subset,←not_nonempty_iff_eq_empty] at h'
      exact ⟨⟨x,mem_inter.mpr ⟨hx,hxA⟩⟩,by push Not at h'; exact h'⟩
  have hCA := hun C hC
  have hKA (i : Fin m) := hun (K i) (fun h => hK ⟨i,h⟩)
  have hattach (i : Fin m) (h : (ic_S m k 1 l i 0 ∈ A ∧ C⊆univ\A) ∨
      (ic_S m k 1 l i 0 ∉ A ∧ C⊆A)) : l ≤ (ic_cut G A).card := by
    let f : Fin l ↪ (ic_V m k 1 l × ic_V m k 1 l) :=
      ⟨fun j => if ic_S m k 1 l i 0 ∈ A then (ic_S m k 1 l i 0,ic_C m k 1 l i j)
        else (ic_C m k 1 l i j,ic_S m k 1 l i 0),by
          intro a b e
          split_ifs at e
          · exact (ic_C m k 1 l i).injective (Prod.mk.inj e).2
          · exact (ic_C m k 1 l i).injective (Prod.mk.inj e).1⟩
    have hs : univ.map f⊆ic_cut G A := by
      rintro p hp
      obtain ⟨j,_,rfl⟩ := mem_map.mp hp
      have hCmem : ic_C m k 1 l i j∈C := (ic_core_mem _ _ _ _).mpr (by simp [ic_C])
      have hne : ic_C m k 1 l i j≠ic_S m k 1 l i 0 := by
        intro e; have h := congrArg (fun v : ic_V m k 1 l => v.2.val) e
        change k+1+j.val=k+0 at h; omega
      have he := ic_support_adj m k 1 l i 0 (ic_C m k 1 l i j) rfl hne
      rcases h with ⟨hs,hC'⟩|⟨hs,hC'⟩
      · change (if _ then _ else _)∈ic_cut G A
        rw [ite_eq_left hs]
        exact mem_filter.mpr ⟨mem_product.mpr ⟨hs,hC' hCmem⟩,(G.adj_comm _ _).mp he⟩
      · change (if _ then _ else _)∈ic_cut G A
        rw [ite_eq_right hs]
        exact mem_filter.mpr ⟨mem_product.mpr ⟨hC' hCmem,mem_sdiff.mpr ⟨mem_univ _,hs⟩⟩,he⟩
    simpa using card_le_card hs
  rcases hCA with hC'|hC'
  · have hx : ∃ x, x∉A := by
      by_contra! hx
      exact hn (eq_univ_iff_forall.mpr hx)
    obtain ⟨x,hx⟩ := hx
    have hxK : x∈K x.1 := (ic_piece_mem _ _ _ _ _).mpr ⟨rfl,by
      by_contra! h; exact hx (hC' ((ic_core_mem _ _ _ _).mpr h))⟩
    have hS : ic_S m k 1 l x.1 0∈K x.1 := (ic_piece_mem _ _ _ _ _).mpr ⟨rfl,by simp [ic_S]⟩
    rcases hKA x.1 with h|h
    · exact (hx (h hxK)).elim
    · exact hattach x.1 (Or.inr ⟨fun h' => disjoint_left.mp h hS h',hC'⟩)
  · obtain ⟨x,hx⟩ := hA
    have hxK : x∈K x.1 := (ic_piece_mem _ _ _ _ _).mpr ⟨rfl,by
      by_contra! h; exact disjoint_left.mp hC' ((ic_core_mem _ _ _ _).mpr h) hx⟩
    have hS : ic_S m k 1 l x.1 0∈K x.1 := (ic_piece_mem _ _ _ _ _).mpr ⟨rfl,by simp [ic_S]⟩
    rcases hKA x.1 with h|h
    · exact hattach x.1 (Or.inl ⟨h hS,fun v hv => mem_sdiff.mpr ⟨mem_univ _,disjoint_left.mp hC' hv⟩⟩)
    · exact (disjoint_left.mp h hxK hx).elim

/-- 纸稿两族无限图的精确值、阶数及相应连通强度。 -/
theorem ic_vertex_family (m k l : ℕ) (hm : 1 ≤ m) (hk : 2 ≤ k) (hl : 2 ≤ l) :
    Fintype.card (ic_V m k l l)=m*(k+2*l) ∧ VertexConnected (ic_G m k l l) l ∧
      ExactNumber (ic_G m k l l) k (2*m) := by
  refine ⟨by simp [two_mul,add_assoc],ic_vertex_connected _ _ _ hm (by omega) (by omega),?_⟩
  exact ic_exact _ _ _ _ (by omega) (by omega) (by omega)

theorem ic_edge_family (m k l : ℕ) (hm : 2 ≤ m) (hl : 2 ≤ l) (hk : l ≤ k) :
    Fintype.card (ic_V m k 1 l)=m*(k+l+1) ∧ ic_edgeConnected (ic_G m k 1 l) l ∧
      (∀ T : Finset (Sym2 (ic_V m k 1 l)), T.card < l → Connected (ic_remove (ic_G m k 1 l) T)) ∧
      ExactNumber (ic_G m k 1 l) k (2*m) := by
  have he := ic_edge_connected m k l hm (by omega) hk
  refine ⟨by simp [add_assoc,add_left_comm,add_comm],he,ic_edge_delete _ _ he,?_⟩
  exact ic_exact _ _ _ _ (by omega) (by omega) (by omega)

end TotalCliqueIsolation
