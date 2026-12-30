import WAPLabels

open Set Function
open scoped Classical
namespace HiddenClique
noncomputable section
namespace Condition

/-- Explicit finite code of a condition, used to enumerate all labelled
requests, including every finite hidden color. -/
def codeG (p : Condition) : Finset (ℕ×ℕ) := (p.dom.product p.dom).filter (fun x => p.data.G x.1 x.2)
def codeS (p : Condition) : Finset (ℕ×ℕ) := (p.dom.product p.dom).filter (fun x => p.data.S x.1 x.2)
def codeT (p : Condition) : Finset (ℕ×ℕ) := (p.dom.product p.dom).filter (fun x => p.data.T x.1 x.2)
def codeU (p : Condition) : Finset ℕ := p.dom.filter p.data.U
def codeP (p : Condition) : Finset (Finset ℕ) := p.dom.powerset.filter (fun R => p.data.P ↑R)

theorem mem_codeG (p : Condition) (x y : ℕ) : (x,y)∈codeG p ↔ p.data.G x y := by
  simp only [codeG,Finset.mem_filter]; exact ⟨And.right,fun h => ⟨Finset.mem_product.mpr (p.supported.G h),h⟩⟩
theorem mem_codeS (p : Condition) (x y : ℕ) : (x,y)∈codeS p ↔ p.data.S x y := by
  simp only [codeS,Finset.mem_filter]; exact ⟨And.right,fun h => ⟨Finset.mem_product.mpr (p.supported.S h),h⟩⟩
theorem mem_codeT (p : Condition) (x y : ℕ) : (x,y)∈codeT p ↔ p.data.T x y := by
  simp only [codeT,Finset.mem_filter]; exact ⟨And.right,fun h => ⟨Finset.mem_product.mpr (p.supported.T h),h⟩⟩
theorem mem_codeU (p : Condition) (x : ℕ) : x∈codeU p ↔ p.data.U x := by
  simp only [codeU,Finset.mem_filter]; exact ⟨And.right,fun h => ⟨p.supported.U h,h⟩⟩
theorem mem_codeP (p : Condition) (R : Finset ℕ) : R∈codeP p ↔ p.data.P ↑R := by
  simp only [codeP,Finset.mem_filter,Finset.mem_powerset]; exact ⟨And.right,fun h => ⟨p.supported.P h,h⟩⟩

def code (p : Condition) : Finset ℕ × Finset (ℕ×ℕ) × Finset (ℕ×ℕ) × Finset (ℕ×ℕ) × Finset ℕ × Finset (Finset ℕ) :=
  (p.dom,codeG p,codeS p,codeT p,codeU p,codeP p)

theorem data_ext {d e : Data ℕ} (h1 : d.G=e.G) (h2 : d.S=e.S) (h3 : d.T=e.T) (h4 : d.U=e.U) (h5 : d.P=e.P) : d=e := by
  cases d; cases e; cases h1; cases h2; cases h3; cases h4; cases h5; rfl

theorem code_injective : Function.Injective code := by
  intro p q h
  have hD : p.dom=q.dom := congrArg Prod.fst h
  have hG : codeG p=codeG q := congrArg (fun x => x.2.1) h
  have hS : codeS p=codeS q := congrArg (fun x => x.2.2.1) h
  have hT : codeT p=codeT q := congrArg (fun x => x.2.2.2.1) h
  have hU : codeU p=codeU q := congrArg (fun x => x.2.2.2.2.1) h
  have hP : codeP p=codeP q := congrArg (fun x => x.2.2.2.2.2) h
  have h1 : p.data.G=q.data.G := by funext x y; apply propext; rw [←mem_codeG,←mem_codeG,hG]
  have h2 : p.data.S=q.data.S := by funext x y; apply propext; rw [←mem_codeS,←mem_codeS,hS]
  have h3 : p.data.T=q.data.T := by funext x y; apply propext; rw [←mem_codeT,←mem_codeT,hT]
  have h4 : p.data.U=q.data.U := by funext x; apply propext; rw [←mem_codeU,←mem_codeU,hU]
  have h5 : p.data.P=q.data.P := by
    funext R; apply propext
    by_cases hf : R.Finite
    · have he : (↑hf.toFinset : Set ℕ)=R := hf.coe_toFinset
      rw [←he,←mem_codeP,←mem_codeP,hP]
    · exact iff_of_false (fun h => hf ((p.dom.finite_toSet).subset (p.supported.P h)))
        (fun h => hf ((q.dom.finite_toSet).subset (q.supported.P h)))
  have hdata : p.data=q.data := data_ext h1 h2 h3 h4 h5
  cases p; cases q; cases hD; cases hdata; rfl

instance : Countable Condition := code_injective.countable

/-- A request asks for a copy of q over p, unless p is incompatible
with the eventual finite condition. These requests are dense. -/
def TaskSatisfied (t p q : Condition) : Prop := Extends q p →
  (¬∃ w, Extends w t ∧ Extends w p) ∨ ∃ e, Extends t (perm q e) ∧ ∀ x∈p.dom, e x=x

theorem meet (c p q : Condition) : ∃ t, Extends t c ∧ TaskSatisfied t p q := by
  by_cases hqp : Extends q p
  · by_cases h : ∃ w, Extends w c ∧ Extends w p
    · obtain ⟨w,hwc,hwp⟩ := h
      obtain ⟨t,e,htw,htq,he⟩ := extend_over hqp hwp
      exact ⟨t,extends_trans htw hwc,fun _ => Or.inr ⟨e,htq,he⟩⟩
    · exact ⟨c,extends_refl c,fun _ => Or.inl h⟩
  · exact ⟨c,extends_refl c,fun h => (hqp h).elim⟩

/-- Enumerate every finite labelled request once. -/
def requests : ℕ → Condition×Condition := (exists_surjective_nat (Condition×Condition)).choose

theorem requests_surj : Function.Surjective requests := (exists_surjective_nat (Condition×Condition)).choose_spec

/-- The actual generic chain meets every request and successively
incorporates all natural number labels. -/
def stage : ℕ → Condition
  | 0 => empty
  | n+1 => (meet (enlarge (stage n) n) (requests n).1 (requests n).2).choose

theorem stage_step (n : ℕ) : Extends (stage (n+1)) (enlarge (stage n) n) :=
  (meet (enlarge (stage n) n) (requests n).1 (requests n).2).choose_spec.1

theorem stage_meets (n : ℕ) : TaskSatisfied (stage (n+1)) (requests n).1 (requests n).2 :=
  (meet (enlarge (stage n) n) (requests n).1 (requests n).2).choose_spec.2

theorem stage_mono {i j : ℕ} (h : i≤j) : Extends (stage j) (stage i) := by
  induction h with
  | refl => exact extends_refl _
  | step _ ih => exact extends_trans (extends_trans (stage_step _) (enlarge_extends _ _)) ih

theorem label_present (x : ℕ) : x∈(stage (x+1)).dom := (stage_step x).1 (Finset.mem_insert_self _ _)

theorem cover_finite (D : Finset ℕ) (n : ℕ) : ∃ m≥n, D⊆(stage m).dom := by
  refine ⟨max n (D.sup id + 1),le_max_left ..,?_⟩
  intro x hx
  have h : x+1≤max n (D.sup id+1) := (Nat.succ_le_succ (Finset.le_sup (f:=id) hx)).trans (le_max_right ..)
  exact (stage_mono h).1 (label_present x)

end Condition

/-- Genuine union of the finite chain on its full countably infinite
underlying set ℕ. -/
def H : Data ℕ where
  G := fun x y => ∃ n, (Condition.stage n).data.G x y
  S := fun x y => ∃ n, (Condition.stage n).data.S x y
  T := fun x y => ∃ n, (Condition.stage n).data.T x y
  U := fun x => ∃ n, (Condition.stage n).data.U x
  P := fun R => ∃ n, (Condition.stage n).data.P R

open Condition in
theorem H_agree (n : ℕ) : Agree H (stage n).data ↑(stage n).dom := by
  constructor
  · intro x hx y hy; constructor
    · rintro ⟨m,hm⟩
      let k := max n m
      have hnk := stage_mono (show n≤k from le_max_left ..)
      have hmk := stage_mono (show m≤k from le_max_right ..)
      exact (hnk.2.G x hx y hy).mp ((hmk.2.G x ((stage m).supported.G hm).1 y ((stage m).supported.G hm).2).mpr hm)
    · exact fun h => ⟨n,h⟩
  · intro x hx y hy; constructor
    · rintro ⟨m,hm⟩
      let k := max n m
      have hnk := stage_mono (show n≤k from le_max_left ..)
      have hmk := stage_mono (show m≤k from le_max_right ..)
      exact (hnk.2.S x hx y hy).mp ((hmk.2.S x ((stage m).supported.S hm).1 y ((stage m).supported.S hm).2).mpr hm)
    · exact fun h => ⟨n,h⟩
  · intro x hx y hy; constructor
    · rintro ⟨m,hm⟩
      let k := max n m
      have hnk := stage_mono (show n≤k from le_max_left ..)
      have hmk := stage_mono (show m≤k from le_max_right ..)
      exact (hnk.2.T x hx y hy).mp ((hmk.2.T x ((stage m).supported.T hm).1 y ((stage m).supported.T hm).2).mpr hm)
    · exact fun h => ⟨n,h⟩
  · intro x hx; constructor
    · rintro ⟨m,hm⟩
      let k := max n m
      have hnk := stage_mono (show n≤k from le_max_left ..)
      have hmk := stage_mono (show m≤k from le_max_right ..)
      exact (hnk.2.U x hx).mp ((hmk.2.U x ((stage m).supported.U hm)).mpr hm)
    · exact fun h => ⟨n,h⟩
  · intro R hR; constructor
    · rintro ⟨m,hm⟩
      let k := max n m
      have hnk := stage_mono (show n≤k from le_max_left ..)
      have hmk := stage_mono (show m≤k from le_max_right ..)
      exact (hnk.2.P R hR).mp ((hmk.2.P R ((stage m).supported.P hm)).mpr hm)
    · exact fun h => ⟨n,h⟩

open Condition in
theorem H_valid : Valid H := by
  refine ⟨fun {_ _} ⟨n,h⟩ => ⟨n,(stage n).valid.symm h⟩,fun x ⟨n,h⟩ => (stage n).valid.irrefl x h,?_,?_⟩
  · rintro R ⟨n,h⟩
    obtain ⟨hf,hn,hcl⟩ := (stage n).valid.support R h
    exact ⟨hf,hn,hcl.transfer (H_agree n).symm ((stage n).supported.P h)⟩
  · intro n r z b hc
    let D := Finset.univ.image r ∪ Finset.univ.image z
    obtain ⟨m,_,hm⟩ := cover_finite D 0
    have hD : range r ∪ range z ⊆ (↑(stage m).dom : Set ℕ) := by
      intro x hx
      apply hm
      simpa [D] using hx
    exact ((H_agree m).P _ (subset_union_left.trans hD)).trans ((stage m).valid.rule r z b (hc.transfer (H_agree m) hD))

/-- Every legal finite extension over a realized base is realized in H
by some relabeling fixing the base pointwise. -/
theorem H_extension {p q : Condition} (hqp : Condition.Extends q p) (hp : Agree H p.data p.dom) :
    ∃ e : Equiv.Perm ℕ, Agree H (Condition.perm q e).data (Condition.perm q e).dom ∧ ∀ x∈p.dom,e x=x := by
  obtain ⟨n,hn⟩ := Condition.requests_surj (p,q)
  have ht := Condition.stage_meets n
  rw [hn] at ht
  rcases ht hqp with hbad|⟨e,he,hefix⟩
  · obtain ⟨m,hmn,hm⟩ := Condition.cover_finite p.dom (n+1)
    have hep : Condition.Extends (Condition.stage m) p := ⟨hm,
      ((H_agree m).symm.mono (show (↑p.dom : Set ℕ)⊆(Condition.stage m).dom from hm)).trans hp⟩
    exact (hbad ⟨Condition.stage m,Condition.stage_mono hmn,hep⟩).elim
  · exact ⟨e,((H_agree (n+1)).mono he.1).trans he.2,hefix⟩

/-- Every finite legal structure is present in H up to relabeling. -/
theorem H_universal (q : Condition) : ∃ e : Equiv.Perm ℕ, Agree H (Condition.perm q e).data (Condition.perm q e).dom := by
  have hp : Agree H Condition.empty.data Condition.empty.dom := by
    constructor
    · intro x hx; exact (Finset.notMem_empty x hx).elim
    · intro x hx; exact (Finset.notMem_empty x hx).elim
    · intro x hx; exact (Finset.notMem_empty x hx).elim
    · intro x hx; exact (Finset.notMem_empty x hx).elim
    · intro R hR
      rw [show Condition.empty.dom=(∅ : Finset ℕ) from rfl,Finset.coe_empty] at hR
      have he : R=∅ := Set.subset_empty_iff.mp hR
      subst R
      constructor
      · intro hh; have h := (H_valid.support ∅ hh).2.1; simp at h
      · intro hh; exact hh.2.elim
  have hq : Condition.Extends q Condition.empty := by
    refine ⟨Finset.empty_subset _,?_⟩
    constructor
    · intro x hx; exact (Finset.notMem_empty x hx).elim
    · intro x hx; exact (Finset.notMem_empty x hx).elim
    · intro x hx; exact (Finset.notMem_empty x hx).elim
    · intro x hx; exact (Finset.notMem_empty x hx).elim
    · intro R hR
      rw [show Condition.empty.dom=(∅ : Finset ℕ) from rfl,Finset.coe_empty] at hR
      have he : R=∅ := Set.subset_empty_iff.mp hR
      subst R
      constructor
      · intro hh; have h := (q.valid.support ∅ hh).2.1; simp at h
      · intro hh; exact hh.2.elim
  obtain ⟨e,he,_⟩ := H_extension hq hp
  exact ⟨e,he⟩

#print axioms H_valid
#print axioms H_extension
#print axioms H_universal
end
end HiddenClique
