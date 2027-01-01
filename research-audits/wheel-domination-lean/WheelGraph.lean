module

public import WheelDomination
public import Mathlib.Data.Finset.Option
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
public import Mathlib.Combinatorics.SimpleGraph.CompleteMultipartite
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

@[expose] public section
open Finset SimpleGraph
open scoped BigOperators
namespace WheelDomination

/-- 真正连通支配集：非空，支配所有顶点，诱导子图连通。 -/
def wd_good {V : Type} (G : SimpleGraph V) (S : Finset V) : Prop :=
  S.Nonempty ∧ (∀ v, v ∉ S → ∃ u ∈ S, G.Adj v u) ∧ (G.induce (S : Set V)).Preconnected

abbrev Rim (n : ℕ) := Fin (n+5)
def wd_wheel (n : ℕ) : SimpleGraph (Option (Rim n)) where
  Adj u v := match u,v with
    | none,none => False
    | some _,none | none,some _ => True
    | some a,some b => (cycleGraph (n+5)).Adj a b
  symm := ⟨by intro u v; cases u <;> cases v <;> first | exact id | exact fun h => h.symm⟩
  loopless := ⟨by intro u; cases u <;> first | exact id | exact (cycleGraph _).loopless.irrefl _⟩

theorem wd_adj {n : ℕ} {a b : Rim n} :
    (cycleGraph (n+5)).Adj a b ↔ b=a+1 ∨ a=b+1 := by
  change a-b=1 ∨ b-a=1 ↔ _
  rw [sub_eq_iff_eq_add,sub_eq_iff_eq_add,or_comm]; simp [add_comm]

theorem wd_rotate {n : ℕ} (a u v : Rim n) :
    (cycleGraph (n+5)).Adj u v ↔ (cycleGraph (n+5)).Adj (u-a) (v-a) := by
  simp only [wd_adj]; constructor <;> rintro (h|h)
  · left; rw [h]; abel
  · right; rw [h]; abel
  · left; have := congrArg (·+a) h; simpa [sub_add_cancel,add_right_comm] using this
  · right; have := congrArg (·+a) h; simpa [sub_add_cancel,add_right_comm] using this

theorem wd_succ_val {n : ℕ} (u : Rim n) : (u+1).val = if u.val=n+4 then 0 else u.val+1 := by
  rw [Fin.val_add]
  change (u.val+1)%(n+5)=_
  split_ifs with h
  · rw [h,show n+4+1=n+5 by omega,Nat.mod_self]
  · exact Nat.mod_eq_of_lt (by have := u.isLt; omega)

theorem wd_linear_adj {n : ℕ} {u v : Rim n} (hu : u ≠ 0) (hv : v ≠ 0)
    (h : (cycleGraph (n+5)).Adj u v) :
    u.val+1=v.val ∨ v.val+1=u.val := by
  rw [wd_adj] at h
  have hu' : u.val ≠ 0 := fun h => hu (Fin.ext h)
  have hv' : v.val ≠ 0 := fun h => hv (Fin.ext h)
  rcases h with h|h <;> have H := congrArg Fin.val h <;> rw [wd_succ_val] at H <;> split_ifs at H <;> omega

/-- 去掉圆周上的一个点后，连通集不能跨越第二个缺口。 -/
theorem wd_no_cross {n : ℕ} {S : Finset (Rim n)} (a b : Rim n)
    (ha : a ∉ S) (hb : b ∉ S) (u v : (S : Set (Rim n)))
    (hu : (u.val-a).val < (b-a).val) (hv : (b-a).val < (v.val-a).val) :
    ¬((cycleGraph (n+5)).induce (S : Set (Rim n))).Reachable u v := by
  intro H
  rw [reachable_iff_reflTransGen] at H
  have H' : ∀ t : (S : Set (Rim n)), Relation.ReflTransGen
      ((cycleGraph (n+5)).induce (S : Set (Rim n))).Adj u t → (t.val-a).val < (b-a).val := by
    intro t h
    induction h with
    | refl => exact hu
    | @tail y z h hy ih =>
      have hy0 : y.val-a ≠ 0 := by simpa [sub_eq_zero] using (show y.val ≠ a from fun e => ha (e ▸ y.property))
      have hz0 : z.val-a ≠ 0 := by simpa [sub_eq_zero] using (show z.val ≠ a from fun e => ha (e ▸ z.property))
      have hzb : (z.val-a).val ≠ (b-a).val := by
        intro e; have H := congrArg (·+a) (Fin.ext e); simp at H; exact hb (H ▸ z.property)
      have hE := wd_linear_adj hy0 hz0 ((wd_rotate a y.val z.val).mp hy)
      omega
  exact (not_lt_of_ge hv.le) (H' v H)

/-- 若两缺口不相邻，两段开弧中各有一个入选顶点（支配性）。 -/
theorem wd_gap {n : ℕ} {S : Finset (Rim n)} (h : wd_good (cycleGraph (n+5)) S)
    {a b : Rim n} (ha : a ∉ S) (hb : b ∉ S) (hab : a ≠ b) :
    (cycleGraph (n+5)).Adj a b := by
  by_contra H
  have H' := not_or.mp (wd_adj.not.mp H)
  have hb0 : (b-a).val ≠ 0 := by
    intro e; have E : b-a=0 := Fin.ext e; exact hab (sub_eq_zero.mp E).symm
  have hb1 : (b-a).val ≠ 1 := by
    intro e; have E : b-a=1 := Fin.ext e; exact H'.1 (by have := sub_eq_iff_eq_add.mp E; simpa [add_comm] using this)
  have hbN : (b-a).val ≠ n+4 := by
    intro e
    have E : (b-a)+1=0 := by apply Fin.ext; simp [wd_succ_val,e]
    apply H'.2
    calc a = (b-a)+1+a := by rw [E,zero_add]
         _ = b+1 := by abel
  have hu : ∃ u : (S : Set (Rim n)), (u.val-a).val < (b-a).val := by
    by_cases h1 : a+1 ∈ S
    · refine ⟨⟨a+1,h1⟩,?_⟩; simp [add_sub_cancel_left]; omega
    · obtain ⟨u,hu,hE⟩ := h.2.1 (a+1) h1
      rw [wd_adj] at hE
      rcases hE with E|E
      · refine ⟨⟨u,hu⟩,?_⟩
        have Eu : u-a=2 := by rw [E]; abel
        have hne : (b-a).val ≠ 2 := by
          intro he; have hf : u-a=b-a := Fin.ext (by simp [Eu,he]); have H := congrArg (·+a) hf; simp at H; exact hb (H ▸ hu)
        change (u-a).val < _; rw [Eu]; change 2%(n+5) < _; rw [Nat.mod_eq_of_lt (by omega)]; omega
      · have : u=a := by apply add_right_cancel (b:=1); simp [E]
        exact (ha (this ▸ hu)).elim
  have hv : ∃ v : (S : Set (Rim n)), (b-a).val < (v.val-a).val := by
    by_cases h1 : a-1 ∈ S
    · refine ⟨⟨a-1,h1⟩,?_⟩
      have E : (a-1)-a = -1 := by abel
      change _ < ((a-1)-a).val; rw [E]; simp [Fin.val_neg]; omega
    · obtain ⟨v,hv,hE⟩ := h.2.1 (a-1) h1
      rw [wd_adj] at hE
      rcases hE with E|E
      · have : v=a := by rw [E,sub_add_cancel]
        exact (ha (this ▸ hv)).elim
      · refine ⟨⟨v,hv⟩,?_⟩
        have Ev : v-a= -2 := by have := congrArg (·-1) E; simp at this; rw [← this]; abel
        have hne : (b-a).val ≠ n+3 := by
          intro he; have hf : v-a=b-a := Fin.ext (by simp [Ev,Fin.val_neg,he,Nat.mod_eq_of_lt (show 2<n+5 by omega),show (2:Rim n) ≠ 0 by intro h; have := congrArg Fin.val h; change 2%(n+5)=0 at this; rw [Nat.mod_eq_of_lt (by omega)] at this; omega]); have H := congrArg (·+a) hf; simp at H; exact hb (H ▸ hv)
        change _ < (v-a).val; rw [Ev]; simp [Fin.val_neg,Nat.mod_eq_of_lt (show 2<n+5 by omega),show (2:Rim n) ≠ 0 by intro h; have := congrArg Fin.val h; change 2%(n+5)=0 at this; rw [Nat.mod_eq_of_lt (by omega)] at this; omega]; omega
  obtain ⟨u,hu⟩ := hu; obtain ⟨v,hv⟩ := hv
  exact wd_no_cross a b ha hb u v hu hv (h.2.2 u v)

/-- 缺点集是空、单点或相邻两点。 -/
def wd_missing {n : ℕ} (C : Finset (Rim n)) : Prop :=
  C = ∅ ∨ (∃ a, C = {a}) ∨ ∃ a, C={a,a+1}

theorem wd_missing_of_good {n : ℕ} {S : Finset (Rim n)}
    (h : wd_good (cycleGraph (n+5)) S) : wd_missing Sᶜ := by
  classical
  let C := Sᶜ
  have hpair : ∀ a ∈ C, ∀ b ∈ C, a ≠ b → (cycleGraph (n+5)).Adj a b :=
    fun a ha b hb hn => wd_gap h (mem_compl.mp ha) (mem_compl.mp hb) hn
  by_cases he : C=∅
  · exact Or.inl he
  obtain ⟨a,ha⟩ := nonempty_iff_ne_empty.mpr he
  by_cases hs : C={a}
  · exact Or.inr (Or.inl ⟨a,hs⟩)
  obtain ⟨b,hb,hba⟩ : ∃ b ∈ C, b ≠ a := by
    by_contra! H; apply hs; ext y; simp; exact ⟨H y,fun E => E.symm ▸ ha⟩
  have hadj := hpair a ha b hb hba.symm
  rw [wd_adj] at hadj
  have hp : C={a,b} := by
    ext c; simp only [mem_insert,mem_singleton]
    constructor
    · intro hc
      by_contra! H
      have H1 := wd_adj.mp (hpair a ha c hc H.1.symm)
      have H2 := wd_adj.mp (hpair b hb c hc H.2.symm)
      rcases hadj with e|e <;> rcases H1 with e1|e1 <;> rcases H2 with e2|e2
      all_goals
        have E := congrArg Fin.val e
        have E1 := congrArg Fin.val e1
        have E2 := congrArg Fin.val e2
        rw [wd_succ_val] at E E1 E2
        have hA := a.isLt; have hB := b.isLt; have hC := c.isLt
        have H1 : c.val ≠ a.val := fun he => H.1 (Fin.ext he)
        have H2 : c.val ≠ b.val := fun he => H.2 (Fin.ext he)
        have H3 : b.val ≠ a.val := fun he => hba (Fin.ext he)
        split_ifs at E E1 E2 <;> omega
    · rintro (rfl|rfl) <;> assumption
  exact Or.inr (Or.inr (by rcases hadj with e|e; exact ⟨a,hp.trans (by rw [e])⟩; exact ⟨b,hp.trans (by rw [← e,Finset.pair_comm])⟩))

/-- 一个圆周区间连通；省略其起点的零、一或两列时仍支配整圆。 -/
theorem wd_interval_good {n : ℕ} (a : Rim n) (l : ℕ) (hl : l ≤ 2) (S : Finset (Rim n))
    (hS : ∀ v, v ∈ S ↔ l ≤ (v-a).val) : wd_good (cycleGraph (n+5)) S := by
  let p (k : ℕ) (hk : k<n+5) := a+(⟨k,hk⟩ : Rim n)
  have hp (k : ℕ) (hk : k<n+5) : (p k hk-a).val=k := by simp [p,add_sub_cancel_left]
  let q (k : ℕ) (hk : k<n+5) (hlk : l≤k) : (S : Set (Rim n)) :=
    ⟨p k hk,(hS _).mpr (by rw [hp]; exact hlk)⟩
  let r := q l (by omega) le_rfl
  refine ⟨⟨r.val,r.property⟩,?_,?_⟩
  · intro v hv
    have H := not_le.mp ((hS v).not.mp hv)
    by_cases h0 : (v-a).val=0
    · have E : v=a := sub_eq_zero.mp (Fin.ext h0)
      refine ⟨a-1, (hS _).mpr ?_, wd_adj.mpr (Or.inr (by rw [E,sub_add_cancel]))⟩
      rw [show a-1-a = -1 by abel]; simp [Fin.val_neg]; omega
    · have H1 : (v-a).val=1 := by omega
      refine ⟨v+1,(hS _).mpr ?_,wd_adj.mpr (Or.inl rfl)⟩
      rw [show v+1-a=(v-a)+1 by abel,wd_succ_val,H1]; split_ifs <;> omega
  · have hc : ∀ k (hk : k<n+5) (hlk : l≤k),
        ((cycleGraph (n+5)).induce (S : Set (Rim n))).Reachable r (q k hk hlk) := by
      intro k hk hlk
      induction k, hlk using Nat.le_induction with
      | base => exact Reachable.rfl
      | succ k hk' ih =>
        have he : ((cycleGraph (n+5)).induce (S : Set (Rim n))).Adj
            (q k (by omega) hk') (q (k+1) hk (by omega)) := by
          change (cycleGraph (n+5)).Adj (p k _) (p (k+1) _)
          apply wd_adj.mpr; left
          dsimp [p]; rw [add_assoc]; congr 1
          apply Fin.ext; simp [wd_succ_val]; omega
        exact (ih (by omega)).trans he.reachable
    have hr (u : (S : Set (Rim n))) : ((cycleGraph (n+5)).induce (S : Set (Rim n))).Reachable r u := by
      have h := hc (u.val-a).val (u.val-a).isLt ((hS _).mp u.property)
      convert h using 1
      apply Subtype.ext
      change u.val = a+(u.val-a)
      abel
    exact fun u v => (hr u).symm.trans (hr v)

theorem wd_good_iff_missing {n : ℕ} (S : Finset (Rim n)) :
    wd_good (cycleGraph (n+5)) S ↔ wd_missing Sᶜ := by
  refine ⟨wd_missing_of_good,?_⟩
  intro h
  rcases h with h|⟨a,h⟩|⟨a,h⟩
  · apply wd_interval_good (0:Rim n) 0 (by omega)
    have H : S=univ := by simpa using congrArg (fun (T : Finset (Rim n)) => Tᶜ) h
    simp [H]
  · apply wd_interval_good a 1 (by omega)
    intro v
    have H : v∈S ↔ v≠a := by simpa using congrArg (fun T : Finset (Rim n) => v∉T) h
    rw [H]; constructor
    · intro h; by_contra! hh; exact h (sub_eq_zero.mp (Fin.ext (by change (v-a).val=0; omega)))
    · intro h e; subst v; simp at h
  · apply wd_interval_good a 2 (by omega)
    intro v
    have H : v∈S ↔ v≠a ∧ v≠a+1 := by simpa using congrArg (fun T : Finset (Rim n) => v∉T) h
    rw [H]; constructor
    · rintro ⟨h1,h2⟩; by_contra! hh
      by_cases h0 : (v-a).val=0
      · exact h1 (sub_eq_zero.mp (Fin.ext h0))
      · exact h2 (by have E : v-a=1 := Fin.ext (by simp; omega); simpa [add_comm] using sub_eq_iff_eq_add.mp E)
    · intro h
      refine ⟨fun e => ?_,fun e => ?_⟩ <;> subst v <;> simp at h

theorem wd_wheel_hub {n : ℕ} (S : Finset (Option (Rim n))) (h : none∈S) :
    wd_good (wd_wheel n) S := by
  refine ⟨⟨none,h⟩,?_,?_⟩
  · intro v hv; cases v with
    | none => exact (hv h).elim
    | some v => exact ⟨none,h,trivial⟩
  · let b : (S : Set (Option (Rim n))) := ⟨none,h⟩
    have hr (u : (S : Set (Option (Rim n)))) : ((wd_wheel n).induce (S : Set _)).Reachable u b := by
      rcases u with ⟨(_|v),hu⟩
      · exact Reachable.rfl
      · exact Adj.reachable (show (wd_wheel n).Adj (some v) none from trivial)
    exact fun u v => (hr u).trans (hr v).symm

theorem wd_wheel_rim {n : ℕ} (S : Finset (Option (Rim n))) (h : none∉S) :
    wd_good (wd_wheel n) S ↔ wd_good (cycleGraph (n+5)) S.eraseNone := by
  let e : (cycleGraph (n+5)).induce (S.eraseNone : Set _) ≃g (wd_wheel n).induce (S : Set _) :=
    { toFun := fun v => ⟨some v.val,mem_eraseNone.mp v.property⟩
      invFun := fun v => match v with
        | ⟨none,hv⟩ => (h hv).elim
        | ⟨some u,hu⟩ => ⟨u,mem_eraseNone.mpr hu⟩
      left_inv := fun _ => rfl
      right_inv := by rintro ⟨(_|u),hu⟩; exact (h hu).elim; rfl
      map_rel_iff' := Iff.rfl }
  have hn : S.Nonempty ↔ S.eraseNone.Nonempty := by
    constructor
    · rintro ⟨(_|a),ha⟩; exact (h ha).elim; exact ⟨a,mem_eraseNone.mpr ha⟩
    · rintro ⟨a,ha⟩; exact ⟨some a,mem_eraseNone.mp ha⟩
  rw [wd_good,wd_good,hn,← e.preconnected_iff]
  simp only [and_congr_right_iff]
  intro H
  constructor
  · rintro ⟨H1,H2⟩; refine ⟨fun v hv => ?_,H2⟩
    obtain ⟨(_|u),hu,he⟩ := H1 (some v) (by simpa using hv)
    · exact (h hu).elim
    · exact ⟨u,mem_eraseNone.mpr hu,he⟩
  · rintro ⟨H1,H2⟩; refine ⟨fun v hv => ?_,H2⟩
    cases v with
    | none => obtain ⟨u,hu⟩ := H; exact ⟨some u,mem_eraseNone.mp hu,trivial⟩
    | some v => obtain ⟨u,hu,he⟩ := H1 v (by simpa using hv); exact ⟨some u,mem_eraseNone.mp hu,he⟩

instance (n : ℕ) : DecidableRel (wd_wheel n).Adj := fun u v =>
  match u,v with
  | none,none => isFalse id
  | some _,none | none,some _ => isTrue trivial
  | some a,some b => inferInstanceAs (Decidable ((cycleGraph (n+5)).Adj a b))

instance {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) : Decidable (wd_good G S) := by unfold wd_good; infer_instance

/-- 实际连通支配集的生成函数，可在多项式半环直接实例化。 -/
def wd_gen {V R : Type} [Fintype V] [DecidableEq V] [CommSemiring R]
    (G : SimpleGraph V) [DecidableRel G.Adj] (z : R) : R :=
  ∑ S ∈ (univ : Finset (Finset V)).filter (wd_good G), z^S.card

theorem wd_pair_inj {n : ℕ} : Function.Injective (fun a : Rim n => ({a,a+1} : Finset _)) := by
  intro a b h
  change ({a,a+1}:Finset (Rim n))={b,b+1} at h
  have ha : a∈({b,b+1}:Finset _) := by rw [← h]; simp
  simp at ha
  rcases ha with e|e
  · exact e
  · have hb : a+1∈({b,b+1}:Finset _) := by rw [← h]; simp
    simp only [mem_insert,mem_singleton] at hb
    rcases hb with hb|hb
    · exfalso
      have E := congrArg Fin.val e; have E' := congrArg Fin.val hb
      rw [wd_succ_val] at E E'
      have ha := a.isLt; have hb' := b.isLt
      split_ifs at E E' <;> omega
    · exact add_right_cancel hb

theorem wd_wheel_eval (n : ℕ) (z : ℂ) : wd_gen (wd_wheel n) z = wd_f (n+5) z := by
  let A := (univ : Finset (Finset (Rim n))).image Finset.insertNone
  let B : Finset (Finset (Option (Rim n))) := {((univ : Finset (Rim n)).map Function.Embedding.some)}
  let C := (univ : Finset (Rim n)).image (fun a => ({a}ᶜ : Finset (Rim n)).map Function.Embedding.some)
  let D := (univ : Finset (Rim n)).image (fun a => ({a,a+1}ᶜ : Finset (Rim n)).map Function.Embedding.some)
  have hC (a : Rim n) : (({a}ᶜ : Finset (Rim n)).map Function.Embedding.some).card = n+4 := by simp [card_compl]
  have hD (a : Rim n) : (({a,a+1}ᶜ : Finset (Rim n)).map Function.Embedding.some).card = n+3 := by simp [card_compl,show a≠a+1 by intro h; have H := congrArg Fin.val h; rw [wd_succ_val] at H; split_ifs at H <;> omega]
  have hA : ∀ S ∈ A, none∈S := by simp [A]
  have hB : ∀ S ∈ B, none∉S := by simp [B]
  have hC' : ∀ S ∈ C, none∉S ∧ S.card=n+4 := by simp [C,hC]
  have hD' : ∀ S ∈ D, none∉S ∧ S.card=n+3 := by
    intro S hS; obtain ⟨a,_,rfl⟩ := mem_image.mp hS; exact ⟨by simp,hD a⟩
  have hBC : Disjoint B C := by rw [Finset.disjoint_left]; intro S hS hT; have H := (hC' S hT).2; simp [B] at hS; subst S; simp at H
  have hBCD : Disjoint (B∪C) D := by rw [Finset.disjoint_left]; intro S hS hT; have H := (hD' S hT).2; rcases mem_union.mp hS with hS|hS; simp [B] at hS; subst S; simp at H; have := (hC' S hS).2; omega
  have hAll : Disjoint A (B∪C∪D) := by rw [Finset.disjoint_left]; intro S hS hT; have H := hA S hS; simp only [mem_union] at hT; rcases hT with (hT|hT)|hT; exact hB S hT H; exact (hC' S hT).1 H; exact (hD' S hT).1 H
  have hF : (univ : Finset (Finset (Option (Rim n)))).filter (wd_good (wd_wheel n)) = A∪(B∪C∪D) := by
    ext S
    simp only [mem_filter,mem_univ,true_and,mem_union]
    by_cases h : none∈S
    · exact ⟨fun _ => Or.inl (mem_image.mpr ⟨S.eraseNone,mem_univ _,by rw [insertNone_eraseNone,insert_eq_of_mem h]⟩),fun _ => wd_wheel_hub S h⟩
    · rw [wd_wheel_rim S h,wd_good_iff_missing]
      have he : S.eraseNone.map Function.Embedding.some=S := by rw [map_some_eraseNone,erase_eq_of_notMem h]
      have ha : S∉A := fun H => h (hA S H)
      simp only [ha,false_or,wd_missing,B,C,D,mem_singleton,mem_image,mem_univ,true_and]
      constructor
      · rintro (H|⟨a,H⟩|⟨a,H⟩) <;> have E := congrArg (fun U : Finset (Rim n) => Uᶜ) H <;> simp only [compl_compl,compl_empty] at E
        · exact Or.inl (Or.inl (by rw [← he,E]))
        · exact Or.inl (Or.inr ⟨a,by rw [← he,E]⟩)
        · exact Or.inr ⟨a,by rw [← he,E]⟩
      · rintro ((H|⟨a,H⟩)|⟨a,H⟩)
        · subst S; simp
        · rw [← H]; simp
        · rw [← H,eraseNone_map_some,compl_compl]; exact Or.inr (Or.inr ⟨a,rfl⟩)
  unfold wd_gen
  rw [hF,sum_union hAll,sum_union hBCD,sum_union hBC]
  rw [Finset.sum_image (fun _ _ _ _ eq => insertNone.injective eq)]
  dsimp [C,D]
  rw [Finset.sum_image (fun _ _ _ _ eq => singleton_injective (compl_injective (Finset.map_injective _ eq)))]
  rw [Finset.sum_image (fun _ _ _ _ eq => wd_pair_inj (compl_injective (Finset.map_injective _ eq)))]
  simp only [card_insertNone,pow_succ,hC,hD,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,B,sum_singleton,card_map]
  rw [← sum_mul,← powerset_univ,sum_powerset_apply_card]
  have h : (z+1)^(n+5) = ∑ m ∈ range (n+5+1), (n+5).choose m • z^m := by
    simpa only [one_pow,mul_one,nsmul_eq_mul,mul_comm] using add_pow z 1 (n+5)
  rw [card_univ,Fintype.card_fin,← h]
  simp [wd_f,show n+5-2=n+3 by omega]
  ring

theorem wd_not_multipartite (n : ℕ) : ¬(wd_wheel n).IsCompleteMultipartite := by
  intro h
  have H := h.trans (some (0:Rim n)) (some 3) (some 1)
  exact H (by change ¬(cycleGraph (n+5)).Adj 0 3; rw [wd_adj]; simp [Fin.ext_iff,wd_succ_val,Nat.mod_eq_of_lt (show 3<n+5 by omega),Nat.mod_eq_of_lt (show 1<n+5 by omega)])
    (by change ¬(cycleGraph (n+5)).Adj 3 1; rw [wd_adj]; simp [Fin.ext_iff,wd_succ_val,Nat.mod_eq_of_lt (show 3<n+5 by omega),Nat.mod_eq_of_lt (show 1<n+5 by omega)])
    (wd_adj.mpr (Or.inl rfl))

theorem wd_eval_poly (n : ℕ) (z : ℂ) :
    (wd_gen (wd_wheel n) (Polynomial.X : Polynomial ℕ)).eval₂ (Nat.castRingHom ℂ) z = wd_gen (wd_wheel n) z := by
  change (Polynomial.eval₂RingHom (Nat.castRingHom ℂ) z) _ = _
  simp [wd_gen,map_sum,map_pow]

theorem wd_wheel_limit (x : ℂ) :
    wd_acc (fun m z => (wd_gen (wd_wheel (m-5)) (Polynomial.X : Polynomial ℕ)).eval₂ (Nat.castRingHom ℂ) z) x ↔ x=0 ∨ x= -1 ∨ x.re= -1/2 := by
  simp_rw [wd_eval_poly]; rw [← wd_acc_formula]
  constructor <;> intro h ε hε N <;> obtain ⟨m,hm,z,hz,he⟩ := h ε hε N <;> refine ⟨m,hm,z,hz,?_⟩
  · change wd_gen (wd_wheel (m-5)) z=0 at he; rwa [wd_wheel_eval,show m-5+5=m by omega] at he
  · change wd_gen (wd_wheel (m-5)) z=0; rwa [wd_wheel_eval,show m-5+5=m by omega]
end WheelDomination
