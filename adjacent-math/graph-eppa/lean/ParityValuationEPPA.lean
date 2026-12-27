import Mathlib.Data.ZMod.Basic
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases

namespace GraphEPPA.Parity

open scoped BigOperators

abbrev Bit := ZMod 2

@[simp] theorem bit_double (a : Bit) : a+a = 0 := by fin_cases a <;> decide

private theorem add_cancel_bit (a b : Bit) : a+b+b=a := by simp [add_assoc]

private theorem four_bits (a b c d : Bit) : (a+b)+(c+d)=(a+c)+(b+d) := by ac_rfl

variable {α : Type*} [Fintype α] [DecidableEq α]

def spike (i : α) (z : Bit) (j : α) : Bit := if j=i then z else 0

@[simp] theorem sum_spike (i : α) (z : Bit) : ∑ j, spike i z j = z := by
  simp [spike, Finset.sum_ite_eq']

def Fiber (p : α → Bit) (i : α) := {f : α → Bit // f i = 0 ∧ ∑ j, f j = p i}

noncomputable instance fiberFintype (p : α → Bit) (i : α) : Fintype (Fiber p i) := by
  classical
  unfold Fiber
  infer_instance

abbrev Vertex (p : α → Bit) := Σ i, Fiber p i

omit [DecidableEq α] in
private theorem vertex_ext {p : α → Bit} (v w : Vertex p)
    (hi : v.1=w.1) (hf : ∀ j, v.2.val j = w.2.val j) : v=w := by
  cases v with
  | mk i f =>
    cases w with
    | mk k g =>
      change i = k at hi
      subst k
      have h : f = g := Subtype.ext (funext hf)
      cases h
      rfl

/-- Removing one diagonal constraint and one sum constraint gives two
independent bits. This explicit bijection proves that count. -/
def freeCoordinates (p : α → Bit) (i c : α) (hic : i ≠ c) :
    (α → Bit) ≃ (Fiber p i × Bit × Bit) where
  toFun f :=
    ⟨⟨fun j => f j + spike i (f i) j + spike c ((∑ k,f k) + f i + p i) j,
       by simp [spike,hic],
       by
         simp only [Finset.sum_add_distrib, sum_spike]
         calc
           _ = p i + ((∑ k, f k)+(∑ k, f k)) + (f i+f i) := by ac_rfl
           _ = p i := by simp⟩,
     f i, ∑ j, f j⟩
  invFun a := fun j => a.1.val j + spike i a.2.1 j + spike c (a.2.2 + a.2.1 + p i) j
  left_inv f := by
    funext j
    change f j + spike i (f i) j + spike c ((∑ k, f k) + f i + p i) j +
      spike i (f i) j + spike c ((∑ k,f k) + f i + p i) j = f j
    have h (a b c : Bit) : a+b+c+b+c=a := by
      calc
        a+b+c+b+c = a+(b+b)+(c+c) := by ac_rfl
        _ = a := by simp
    exact h _ _ _
  right_inv a := by
    rcases a with ⟨⟨f,hf,hs⟩,x,y⟩
    have hdiag : (fun j => f j + spike i x j + spike c (y+x+p i) j) i = x := by
      simp [spike, hic, hf]
    have hsum : (∑ j, (f j + spike i x j + spike c (y+x+p i) j)) = y := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, sum_spike, sum_spike, hs]
      have h (a b c : Bit) : a+b+(c+b+a)=c := by
        calc
          a+b+(c+b+a) = c + (a+a) + (b+b) := by ac_rfl
          _ = c := by simp
      exact h _ _ _
    apply Prod.ext
    · apply Subtype.ext
      funext j
      change f j + spike i x j + spike c (y+x+p i) j +
        spike i ((fun j => f j + spike i x j + spike c (y+x+p i) j) i) j +
        spike c ((∑ k, (f k + spike i x k + spike c (y+x+p i) k)) +
          ((fun j => f j + spike i x j + spike c (y+x+p i) j) i) + p i) j = f j
      rw [hsum,hdiag]
      calc
        _ = f j + (spike i x j+spike i x j) + (spike c (y+x+p i) j+spike c (y+x+p i) j) := by ac_rfl
        _ = f j := by simp
    · exact Prod.ext hdiag hsum

private theorem choose_coordinate {n : Nat} (hn : 2 ≤ n) (i : Fin n) : ∃ c : Fin n, i ≠ c := by
  let a : Fin n := ⟨0, by omega⟩
  let b : Fin n := ⟨1, by omega⟩
  by_cases hi : i=a
  · refine ⟨b, fun hb => ?_⟩
    have h := congrArg Fin.val (hi.symm.trans hb)
    exact Nat.zero_ne_one h
  · exact ⟨a, hi⟩

theorem fiber_card {n : Nat} (hn : 2 ≤ n) (p : Fin n → Bit) (i : Fin n) :
    Fintype.card (Fiber p i) = 2^(n-2) := by
  obtain ⟨c,hc⟩ := choose_coordinate hn i
  have h := Fintype.card_congr (freeCoordinates p i c hc)
  simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin, Fintype.card_prod] at h
  change 2^n = Fintype.card (Fiber p i) * 4 at h
  have hn' : n-2+2=n := by omega
  apply Nat.mul_right_cancel (m := 4) (by decide)
  rw [← h]
  change 2^n = 2^(n-2) * 2^2
  rw [← pow_add,hn']

theorem vertex_card {n : Nat} (hn : 2 ≤ n) (p : Fin n → Bit) :
    Fintype.card (Vertex p) = n*2^(n-2) := by
  simp [Vertex, Fintype.card_sigma, fiber_card hn]

def valuationGraph (p : α → Bit) : SimpleGraph (Vertex p) where
  Adj v w := v.1 ≠ w.1 ∧ v.2.val w.1 + w.2.val v.1 = 1
  symm := ⟨by intro _ _ h; exact ⟨Ne.symm h.1, by simpa [add_comm] using h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

omit [DecidableEq α] in
/-- A symmetric matrix with zero diagonal contributes zero total parity. -/
theorem total_degree_zero [LinearOrder α] (d : α → α → Bit)
    (hs : ∀ i j, d i j = d j i) (hd : ∀ i, d i i = 0) :
    ∑ i, ∑ j, d i j = 0 := by
  let u : α → α → Bit := fun i j => if i<j then d i j else 0
  have h (i j : α) : d i j = u i j + u j i := by
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · simp [u,hlt, not_lt_of_ge hlt.le]
    · simp [u,hd]
    · simp [u,hgt,not_lt_of_ge hgt.le,hs i j]
  simp only [h, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j => u j i)]
  exact bit_double _

def star (r : α → Bit) (c i j : α) : Bit :=
  if i=j then 0 else if i=c then r j else if j=c then r i else 0

omit [Fintype α] in
theorem star_diag (r : α → Bit) (c i : α) : star r c i i = 0 := by simp [star]

omit [Fintype α] in
theorem star_symm (r : α → Bit) (c i j : α) : star r c i j = star r c j i := by
  by_cases h : i=j
  · subst j; rfl
  · have hn : j ≠ i := Ne.symm h
    by_cases hi : i=c <;> by_cases hj : j=c <;> simp only [star,h,hn,hi,hj,ite_true,ite_false]
    all_goals split <;> simp_all

theorem star_sum (r : α → Bit) (c i : α) (ht : ∑ j, r j = 0) :
    ∑ j, star r c i j = r i := by
  by_cases hi : i=c
  · subst i
    have row (j : α) : star r c c j = r j + spike c (r c) j := by
      by_cases h : j=c
      · subst j; simp [star,spike]
      · simp [star,spike,h,Ne.symm h]
    simp [row,Finset.sum_add_distrib,ht]
  · have row (j : α) : star r c i j = spike c (r i) j := by
      by_cases h : j=i
      · subst j; simp [star,spike,hi]
      · simp [star,spike,Ne.symm h,hi]
    simp [row]

section Extension
variable [LinearOrder α]

def row (f : α → α → Bit) (i : α) : Bit := ∑ j, f i j

def prescribed (f : α → α → Bit) (D : Finset α) (π : Equiv.Perm α)
    (i j : α) : Bit :=
  if i ∈ D then f i j + f (π i) (π j)
  else if j ∈ D then f j i + f (π j) (π i) else 0

/-- The free-complete-graph parity correction, including empty/singleton
complements, for an arbitrary extending permutation. -/
theorem exists_flips (f : α → α → Bit) (D : Finset α) (π : Equiv.Perm α)
    (hd : ∀ i, f i i=0)
    (he : ∀ i ∈ D, ∀ j ∈ D, f i j + f j i = f (π i) (π j) + f (π j) (π i)) :
    ∃ d : α → α → Bit, (∀ i, d i i=0) ∧ (∀ i j, d i j=d j i) ∧
      (∀ i, (∑ j,d i j)=row f i + row f (π i)) ∧
      (∀ i ∈ D, ∀ j, d i j=f i j+f (π i) (π j)) := by
  classical
  let B := prescribed f D π
  let target := fun i => row f i + row f (π i)
  let r := fun i => target i + ∑ j, B i j
  have hBdiag (i : α) : B i i=0 := by simp [B,prescribed,hd]
  have hBsym (i j : α) : B i j=B j i := by
    by_cases hi : i∈D <;> by_cases hj : j∈D <;> simp [B,prescribed,hi,hj]
    have h := he i hi j hj
    have alg (a b c d : Bit) (hh : a+b=c+d) : a+c=b+d := by
      have hz : (a+c)+(b+d)=0 := by rw [four_bits,hh,bit_double]
      calc
        a+c = (a+c)+(b+d)+(b+d) := (add_cancel_bit _ _).symm
        _ = b+d := by rw [hz,zero_add]
    exact alg _ _ _ _ h
  have hrow (i : α) (hi : i∈D) : (∑ j,B i j)=target i := by
    simp [B,prescribed,hi,target,row,Finset.sum_add_distrib, π.sum_comp]
  have hr (i : α) (hi : i∈D) : r i=0 := by simp [r,hrow i hi]
  have htarget : ∑ i, target i=0 := by
    simp [target,Finset.sum_add_distrib,π.sum_comp]
  have hrt : ∑ i,r i=0 := by
    simp [r,Finset.sum_add_distrib,htarget,total_degree_zero B hBsym hBdiag]
  by_cases hu : ∃ c : α, c ∉ D
  · obtain ⟨c,hc⟩ := hu
    refine ⟨fun i j => B i j + star r c i j, ?_, ?_, ?_, ?_⟩
    · intro i; simp [hBdiag,star_diag]
    · intro i j
      change B i j + star r c i j = B j i + star r c j i
      rw [hBsym i j, star_symm r c i j]
    · intro i
      rw [Finset.sum_add_distrib,star_sum r c i hrt]
      change (∑ j,B i j) + (target i + ∑ j,B i j) = target i
      rw [add_left_comm,bit_double,add_zero]
    · intro i hi j
      have hic : i≠c := fun e => hc (e ▸ hi)
      simp [B,prescribed,hi,star,hic,hr i hi]
  · have hall (i : α) : i∈D := by
      by_cases h : i∈D
      · exact h
      · exact (hu ⟨i,h⟩).elim
    exact ⟨B,hBdiag,hBsym,fun i => hrow i (hall i),by
      intro i hi j
      simp [B,prescribed,hi]⟩

end Extension


omit [DecidableEq α] in
def push (p : α → Bit) (π : Equiv.Perm α) (d : α → α → Bit)
    (hd : ∀ i, d i i = 0)
    (hs : ∀ i, (∑ j,d i j)=p i+p (π i)) (v : Vertex p) : Vertex p :=
  ⟨π v.1, ⟨fun k => v.2.val (π.symm k) + d v.1 (π.symm k), by
    constructor
    · simpa [hd] using v.2.property.1
    · simp only [Finset.sum_add_distrib,π.symm.sum_comp,hs,v.2.property.2]
      rw [← add_assoc,bit_double,zero_add]⟩⟩

omit [DecidableEq α] in
def permuteValuations (p : α → Bit) (π : Equiv.Perm α) (d : α → α → Bit)
    (hd : ∀ i, d i i = 0)
    (hs : ∀ i, (∑ j,d i j)=p i+p (π i)) : Equiv.Perm (Vertex p) where
  toFun := push p π d hd hs
  invFun := push p π.symm (fun i j => d (π.symm i) (π.symm j))
    (fun i => hd _) (fun i => by
      simp only [π.symm.sum_comp,hs,π.apply_symm_apply]
      exact add_comm _ _)
  left_inv v := by
    apply vertex_ext
    · exact π.symm_apply_apply v.1
    · intro j
      change (v.2.val (π.symm (π j)) + d v.1 (π.symm (π j))) +
        d (π.symm (π v.1)) (π.symm (π j)) = v.2.val j
      simp [add_cancel_bit]
  right_inv v := by
    apply vertex_ext
    · exact π.apply_symm_apply v.1
    · intro j
      change (v.2.val (π (π.symm j)) + d (π.symm v.1) (π.symm (π (π.symm j)))) +
        d (π.symm v.1) (π.symm j) = v.2.val j
      simp [add_cancel_bit]

structure Automorphism (G : SimpleGraph α) where
  toEquiv : Equiv.Perm α
  preserves : ∀ a b, G.Adj (toEquiv a) (toEquiv b) ↔ G.Adj a b

structure InducedEmbedding {β : Type*} (G : SimpleGraph α) (H : SimpleGraph β) where
  toEmbedding : α ↪ β
  preserves : ∀ a b, H.Adj (toEmbedding a) (toEmbedding b) ↔ G.Adj a b

omit [DecidableEq α] in
def valuationAutomorphism (p : α → Bit) (π : Equiv.Perm α) (d : α → α → Bit)
    (hd : ∀ i, d i i=0) (hs : ∀ i, (∑ j,d i j)=p i+p (π i))
    (hy : ∀ i j, d i j=d j i) : Automorphism (valuationGraph p) where
  toEquiv := permuteValuations p π d hd hs
  preserves v w := by
    change
      (π v.1 ≠ π w.1 ∧
         (v.2.val (π.symm (π w.1)) + d v.1 (π.symm (π w.1))) +
         (w.2.val (π.symm (π v.1)) + d w.1 (π.symm (π v.1))) = 1) ↔
      (v.1 ≠ w.1 ∧ v.2.val w.1 + w.2.val v.1 = 1)
    simp only [π.symm_apply_apply,ne_eq,π.apply_eq_iff_eq]
    rw [four_bits,hy v.1 w.1,bit_double,add_zero]

noncomputable def edgeBit (G : SimpleGraph α) (i j : α) : Bit := by
  classical
  exact if G.Adj i j then 1 else 0

noncomputable def baseline [LinearOrder α] (G : SimpleGraph α) (i j : α) : Bit := by
  classical
  exact if i<j then edgeBit G i j else 0

omit [Fintype α] [DecidableEq α] in
@[simp] theorem baseline_diag [LinearOrder α] (G : SimpleGraph α) (i : α) :
    baseline G i i = 0 := by simp [baseline]

omit [Fintype α] [DecidableEq α] in
theorem baseline_pair [LinearOrder α] (G : SimpleGraph α) (i j : α) :
    baseline G i j + baseline G j i = edgeBit G i j := by
  rcases lt_trichotomy i j with h | rfl | h
  · simp [baseline,h,not_lt_of_ge h.le]
  · simp [edgeBit]
  · by_cases hadj : G.Adj i j
    · have hj := (G.adj_comm i j).mp hadj
      simp [baseline,h,not_lt_of_ge h.le,edgeBit,hadj,hj]
    · have hj : ¬G.Adj j i := fun h' => hadj ((G.adj_comm i j).mpr h')
      simp [baseline,h,not_lt_of_ge h.le,edgeBit,hadj,hj]

noncomputable def embedBaseline [LinearOrder α] (G : SimpleGraph α) (i : α) :
    Vertex (row (baseline G)) :=
  ⟨i,⟨baseline G i,baseline_diag G i,rfl⟩⟩

noncomputable def witnessEmbedding [LinearOrder α] (G : SimpleGraph α) :
    InducedEmbedding G (valuationGraph (row (baseline G))) where
  toEmbedding := ⟨embedBaseline G,by intro _ _ h; exact congrArg Sigma.fst h⟩
  preserves i j := by
    change (i≠j ∧ baseline G i j + baseline G j i =1) ↔ G.Adj i j
    rw [baseline_pair]
    classical
    by_cases h : G.Adj i j
    · refine ⟨fun _ => h, fun _ => ⟨?_, by simp [edgeBit,h]⟩⟩
      intro hij
      subst j
      exact G.irrefl h
    · simp [edgeBit,h]

/-- A genuine isomorphism between two induced subgraphs, written on subtypes. -/
structure PartialAut (G : SimpleGraph α) where
  domain : Finset α
  range : Finset α
  bij : {i // i ∈ domain} ≃ {i // i ∈ range}
  preserves : ∀ i j, G.Adj (bij i).val (bij j).val ↔ G.Adj i.val j.val

def Extends {β : Type*} {G : SimpleGraph α} {H : SimpleGraph β}
    (J : InducedEmbedding G H) (e : PartialAut G) (u : Automorphism H) : Prop :=
  ∀ i : {i // i ∈ e.domain}, u.toEquiv (J.toEmbedding i.val) = J.toEmbedding (e.bij i).val

theorem witness_extends [LinearOrder α] (G : SimpleGraph α) (e : PartialAut G) :
    ∃ u : Automorphism (valuationGraph (row (baseline G))), Extends (witnessEmbedding G) e u := by
  classical
  let π : Equiv.Perm α := e.bij.extendSubtype
  have hπ (i : α) (hi : i ∈ e.domain) : π i = (e.bij ⟨i,hi⟩).val :=
    e.bij.extendSubtype_apply_of_mem i hi
  have hedge (i : α) (hi : i ∈ e.domain) (j : α) (hj : j ∈ e.domain) :
      baseline G i j + baseline G j i =
        baseline G (π i) (π j) + baseline G (π j) (π i) := by
    rw [baseline_pair,baseline_pair,hπ i hi,hπ j hj]
    simp only [edgeBit,e.preserves]
  obtain ⟨d,hd,hy,hs,hex⟩ := exists_flips (baseline G) e.domain π (baseline_diag G) hedge
  refine ⟨valuationAutomorphism (row (baseline G)) π d hd hs hy, ?_⟩
  intro i
  apply vertex_ext
  · exact hπ i.val i.property
  · intro k
    change baseline G i.val (π.symm k) + d i.val (π.symm k) = baseline G (e.bij i).val k
    rw [hex _ i.property, π.apply_symm_apply, ← add_assoc,bit_double,zero_add,hπ _ i.property]

/-- The ordinary EPPA answer: the one explicit witness of exactly n·2^(n−2)
vertices extends every partial automorphism of G. -/
theorem parity_eppa {n : Nat} (hn : 2 ≤ n) (G : SimpleGraph (Fin n)) :
    Fintype.card (Vertex (row (baseline G))) = n*2^(n-2) ∧
      ∀ e : PartialAut G,
        ∃ u : Automorphism (valuationGraph (row (baseline G))), Extends (witnessEmbedding G) e u :=
  ⟨vertex_card hn _,witness_extends G⟩

#print axioms parity_eppa

end GraphEPPA.Parity
