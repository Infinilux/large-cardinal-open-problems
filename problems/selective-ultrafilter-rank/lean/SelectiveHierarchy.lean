import SelectiveLimits
import Mathlib.SetTheory.Ordinal.Family

/-! Well-founded countably branching derivation trees implement the
original cumulative hierarchy without a class recursion. Their height
has the exact stage recursion G_{α+1} = p-limits of G_α (α>0).
Rank is the minimal height of an actual generating tree. -/
open Set Filter Ordinal
namespace SelectiveRank

inductive Tree : Type
  | leaf (n : ℕ)
  | node (children : ℕ → Tree)

noncomputable def eval (p : UF) : Tree → UF
  | .leaf n => pure n
  | .node t => p.bind (fun n => eval p (t n))

noncomputable def height : Tree → Ordinal.{0}
  | .leaf _ => 0
  | .node t => ⨆ n, height (t n)+1

def Generated (p u : UF) : Prop := ∃ t, eval p t=u

def Stage (p : UF) (α : Ordinal.{0}) : Set UF :=
  {u | ∃ t, eval p t=u ∧ height t < α}

theorem generated_pure (p : UF) (n : ℕ) : Generated p (pure n) :=
  ⟨Tree.leaf n,rfl⟩

theorem generated_limit {p : UF} {u : ℕ → UF} (h : ∀ n, Generated p (u n)) :
    Generated p (p.bind u) := by
  classical
  choose t ht using h
  exact ⟨Tree.node t,by rw [eval,show (fun n => eval p (t n)) = u from funext ht]⟩

theorem bound_node (t : ℕ → Tree) (n : ℕ) : height (t n) < height (Tree.node t) := by
  rw [height]
  exact Ordinal.lt_iSup_add_one (fun n => height (t n)) n

theorem constant_limit (p : UF) (u : UF) : p.bind (fun _ => u)=u := by
  apply Ultrafilter.ext
  intro A
  rw [mem_limit]
  by_cases h : A∈u <;> simp [h]
  exact Filter.univ_mem

theorem stage_zero (p : UF) : Stage p 0 = ∅ := by ext u; simp [Stage]

theorem stage_one (p : UF) : Stage p 1 = Set.range (pure : ℕ → UF) := by
  ext u
  constructor
  · rintro ⟨t,he,hht⟩
    cases t with
    | leaf n => exact ⟨n,he⟩
    | node t =>
      have hh := bound_node t 0
      have e : height (Tree.node t)=0 := by simpa using hht
      have bad : height (t 0) < 0 := e ▸ hh
      exact (not_lt_zero bad).elim
  · rintro ⟨n,rfl⟩
    exact ⟨Tree.leaf n,rfl,by simp [height]⟩

theorem stage_mono (p : UF) {α β : Ordinal.{0}} (h : α≤β) : Stage p α ⊆ Stage p β :=
  fun _ ⟨t,he,ht⟩ => ⟨t,he,ht.trans_le h⟩

theorem stage_successor (p : UF) {α : Ordinal.{0}} (ha : 0<α) :
    Stage p (α+1) = {u | ∃ f : ℕ → UF, (∀ n, f n ∈ Stage p α) ∧ p.bind f=u} := by
  classical
  ext u
  constructor
  · rintro ⟨t,he,hht⟩
    cases t with
    | leaf n =>
      exact ⟨fun _ => pure n,fun _ => ⟨Tree.leaf n,rfl,ha⟩,(constant_limit p (pure n)).trans he⟩
    | node t =>
      refine ⟨fun n => eval p (t n),fun n => ⟨t n,rfl,?_⟩,he⟩
      exact (bound_node t n).trans_le (by simpa using (Order.lt_succ_iff.mp (by simpa using hht)))
  · rintro ⟨f,hf,he⟩
    choose t ht hh using hf
    refine ⟨Tree.node t,?_,?_⟩
    · rw [eval,show (fun n => eval p (t n)) = f from funext ht]
      exact he
    · rw [height]
      have hle := Ordinal.iSup_add_one_le hh
      exact hle.trans_lt (by simp)

theorem stage_limit (p : UF) {α : Ordinal.{0}} (ha : Order.IsSuccLimit α) :
    Stage p α = ⋃ β : Set.Iio α, Stage p β.val := by
  ext u
  constructor
  · rintro ⟨t,he,ht⟩
    have hsucc : height t + 1 < α := by simpa using ha.succ_lt ht
    exact Set.mem_iUnion.mpr ⟨⟨height t+1,hsucc⟩,⟨t,he,by simp⟩⟩
  · intro hu
    obtain ⟨β,t,he,ht⟩ := Set.mem_iUnion.mp hu
    exact ⟨t,he,ht.trans β.prop⟩

theorem generated_iff_stage (p u : UF) : Generated p u ↔ ∃ α, u∈Stage p α := by
  constructor
  · rintro ⟨t,he⟩
    exact ⟨height t+1,t,he,by simp⟩
  · rintro ⟨_,t,he,_⟩
    exact ⟨t,he⟩

def heights (p u : UF) : Set Ordinal.{0} :=
  {o | ∃ t, eval p t=u ∧ height t=o}

theorem heights_nonempty {p u : UF} (h : Generated p u) : (heights p u).Nonempty := by
  obtain ⟨t,ht⟩ := h
  exact ⟨height t,t,ht,rfl⟩

noncomputable def rank (p u : UF) : Ordinal.{0} := by
  classical
  exact if h : Generated p u then wellFounded_lt.min (heights p u) (heights_nonempty h) else 0

theorem min_tree {p u : UF} (h : Generated p u) :
    ∃ t, eval p t=u ∧ height t=rank p u := by
  classical
  rw [rank, dite_eq_left h]
  exact (wellFounded_lt : WellFounded ((· < ·) : Ordinal.{0} → Ordinal.{0} → Prop)).min_mem (heights p u) (heights_nonempty h)

theorem rank_le_height {p u : UF} {t : Tree} (ht : eval p t=u) : rank p u ≤ height t := by
  classical
  rw [rank, dite_eq_left (show Generated p u from ⟨t,ht⟩)]
  exact le_of_not_gt ((wellFounded_lt : WellFounded ((· < ·) : Ordinal.{0} → Ordinal.{0} → Prop)).not_lt_min (heights p u) (show height t ∈ heights p u from ⟨t,ht,rfl⟩))

theorem rank_stage_iff {p u : UF} (hu : Generated p u) (α : Ordinal.{0}) :
    u∈Stage p α ↔ rank p u < α := by
  constructor
  · rintro ⟨t,he,ht⟩
    exact (rank_le_height he).trans_lt ht
  · intro h
    obtain ⟨t,he,ht⟩ := min_tree hu
    exact ⟨t,he,ht ▸ h⟩

theorem rank_pure (p : UF) (n : ℕ) : rank p (pure n)=0 :=
  le_antisymm (rank_le_height (t:=Tree.leaf n) rfl) (by exact zero_le)

theorem rank_zero_iff {p u : UF} (h : Generated p u) :
    rank p u=0 ↔ ∃ n, u=pure n := by
  constructor
  · intro hr
    obtain ⟨t,he,ht⟩ := min_tree h
    cases t with
    | leaf n => exact ⟨n,he.symm⟩
    | node t =>
      have bad : height (t 0) < 0 := by simpa [ht,hr] using bound_node t 0
      exact (not_lt_zero bad).elim
  · rintro ⟨n,rfl⟩
    exact rank_pure p n

theorem rank_limit_le {p : UF} {f : ℕ → UF} (hf : ∀ n, Generated p (f n)) :
    rank p (p.bind f) ≤ ⨆ n, rank p (f n)+1 := by
  classical
  choose t he ht using fun n => min_tree (hf n)
  have ev : eval p (Tree.node t) = p.bind f := by rw [eval,funext he]
  have h := rank_le_height ev
  rw [height] at h
  simpa only [ht] using h

theorem min_children {p u : UF} (hu : Generated p u) (hpos : 0<rank p u) :
    ∃ f : ℕ → UF, (∀ n, Generated p (f n)) ∧ p.bind f=u ∧ ∀ n, rank p (f n) < rank p u := by
  obtain ⟨t,he,ht⟩ := min_tree hu
  cases t with
  | leaf n =>
    have e : rank p u = 0 := ht.symm
    exact (not_lt_zero (e ▸ hpos)).elim
  | node t =>
    exact ⟨fun n => eval p (t n),fun n => ⟨t n,rfl⟩,he,
      fun n => (rank_le_height (t:=t n) rfl).trans_lt (ht ▸ bound_node t n)⟩

/-- On every p-large set the successor heights of a lower-rank
generating sequence have supremum exactly the rank of the limit. -/
theorem large_sup_eq {p u : UF} {f : ℕ → UF}
    (hf : ∀ n, Generated p (f n)) (he : p.bind f=u)
    (hr : ∀ n, rank p (f n) < rank p u) {X : Set ℕ} (hX : X ∈ p) :
    (⨆ n : X, rank p (f n.val)+1) = rank p u := by
  classical
  apply le_antisymm
  · exact Ordinal.iSup_add_one_le fun n : X => hr n.val
  · let f' n := if n∈X then f n else pure 0
    have hcong : {n | f n=f' n}∈p := Filter.mem_of_superset hX fun n hn => by simp [f',hn]
    have hgen n : Generated p (f' n) := by
      by_cases hn : n∈X
      · simpa [f',hn] using hf n
      · simpa [f',hn] using generated_pure p 0
    have hbound := rank_limit_le hgen
    rw [← limit_congr hcong,he] at hbound
    refine hbound.trans (Ordinal.iSup_le fun n => ?_)
    by_cases hn : n∈X
    · simpa [f',hn] using Ordinal.le_iSup (fun i : X => rank p (f i.val)+1) ⟨n,hn⟩
    · obtain ⟨m,hm⟩ := Filter.nonempty_of_mem hX
      simpa [f',hn,rank_pure] using (show (1:Ordinal.{0}) ≤ ⨆ i : X, rank p (f i.val)+1 from
        le_trans (by simp)
          (Ordinal.le_iSup (fun i : X => rank p (f i.val)+1) ⟨m,hm⟩))

theorem limit_rank_injective {p : UF} (hp : Selective p) {f : ℕ → UF}
    (hf : ∀ n, Generated p (f n)) (hi : LargeInj p f) :
    ∃ X ∈ p, rank p (p.bind f) = ⨆ n : X, rank p (f n.val)+1 := by
  classical
  let u := p.bind f
  have hu : Generated p u := generated_limit hf
  have hpos : 0<rank p u := by
    by_contra hn
    obtain ⟨n,he⟩ := (rank_zero_iff hu).mp (le_antisymm (le_of_not_gt hn) (by exact zero_le))
    have hsingle : {n} ∈ u := by rw [he]; simp
    have large : {i | f i = pure n} ∈ p := by
      refine Filter.mem_of_superset ((mem_limit p f {n}).mp hsingle) ?_
      intro i hi
      obtain ⟨m,hm,he⟩ := Ultrafilter.eq_pure_of_finite_mem (Set.finite_singleton n) hi
      have em : m=n := by simpa using hm
      exact em ▸ he
    obtain ⟨Y,hY,hI⟩ := hi
    have hY' := Filter.inter_mem hY large
    obtain ⟨i,hi⟩ := Filter.nonempty_of_mem hY'
    obtain ⟨j,hj,hij⟩ := exists_later hp hY' i
    exact (ne_of_lt hij) (hI hi.1 hj.1 (hi.2.trans hj.2.symm))
  obtain ⟨g,hg,he,hr⟩ := min_children hu hpos
  have hgi : LargeInj p g := by
    rcases dichotomy hp g with h|⟨w,hw⟩
    · exact h
    · have hew : p.bind g=w := (limit_congr hw).trans (constant_limit p w)
      obtain ⟨n,hn⟩ := Filter.nonempty_of_mem hw
      have neq := hr n
      change g n=w at hn
      rw [hn,← hew,he] at neq
      exact (lt_irrefl _ neq).elim
  have eq : p.bind f = p.bind g := he.symm
  have hX := (selective_limit_unique hp hi hgi).mp eq
  refine ⟨{n | f n=g n},hX,?_⟩
  have h := large_sup_eq hg he hr hX
  rw [←h]
  congr 1
  funext n
  rw [show f n.val = g n.val from n.property]

#print axioms limit_rank_injective
end SelectiveRank
