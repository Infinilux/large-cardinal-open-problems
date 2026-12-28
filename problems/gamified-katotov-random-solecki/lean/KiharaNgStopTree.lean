import KiharaNgPositive

namespace KiharaNg
open Set
open Classical

/-- Successive finite stems determine an actual infinite branch extending
the first stem; arbitrary finite starting length is allowed. -/
theorem chain_pref {β : Type*} (s : ℕ → List β) (b : ℕ→β)
    (hs : ∀ n, s (n+1) = s n ++ [b n]) :
    ∃ x : ℕ→β, ∀ n, pref x ((s 0).length+n) = s n := by
  let x : ℕ→β := fun k => if h : k < (s 0).length then (s 0)[k] else b (k-(s 0).length)
  refine ⟨x,?_⟩
  intro n
  induction n with
  | zero =>
      simp only [Nat.add_zero]
      apply List.ext_getElem (prefix_length _ _)
      intro k hk₁ hk₂
      simp [pref,x]
  | succ n ih =>
      rw [← Nat.add_assoc, prefix_succ, ih, hs]
      have hh : ¬ (s 0).length+n < (s 0).length := by omega
      simp [x,hh]

theorem tree_extend {β : Type*} [Nonempty β] {J : IdealOn β} (T : BranchTree J)
    {s : List β} (hs : s∈T.nodes) :
    ∃ x : ℕ→β, Branch T x ∧ pref x s.length = s := by
  classical
  let choose : List β→β := fun t => if h : t∈T.nodes then
    (big_nonempty (T.branching t h)).choose else Classical.choice inferInstance
  have choose_mem (t : List β) (ht : t∈T.nodes) :
      t++[choose t]∈T.nodes := by
    simpa [choose,ht] using (big_nonempty (T.branching t ht)).choose_spec
  let seq : ℕ→List β := Nat.rec s (fun _ t => t++[choose t])
  have seq_mem n : seq n∈T.nodes := by
    induction n with
    | zero => exact hs
    | succ n ih => exact choose_mem _ ih
  have hseq : ∀ n, seq (n+1) = seq n ++ [choose (seq n)] := fun n => rfl
  obtain ⟨x,hx⟩ := chain_pref seq (fun n => choose (seq n)) hseq
  have hroot : pref x s.length = s := by simpa [seq] using hx 0
  refine ⟨x,?_,hroot⟩
  intro n
  apply tree_pref T (prefix_mono x (show n ≤ (seq 0).length+n from by omega))
  rw [hx]
  exact seq_mem n

/-- Truncate the tree at the first output. -/
def Pruned {β α : Type*} {J : IdealOn β} (C : PrefixCode β α) (T : BranchTree J)
    (s : List β) : Prop :=
  s∈T.nodes ∧ ¬ ∃ d∈C.stop, d <+: s ∧ d≠s

def Down {β α : Type*} {J : IdealOn β} (C : PrefixCode β α) (T : BranchTree J)
    (t s : List β) : Prop :=
  Pruned C T s ∧ Pruned C T t ∧ ∃ b, t=s++[b]

theorem pruned_root {β α : Type*} {J : IdealOn β} (C : PrefixCode β α) (T : BranchTree J) :
    Pruned C T [] := by
  refine ⟨T.root,?_⟩
  rintro ⟨d,_,hd,hn⟩
  exact hn (List.eq_nil_iff_length_eq_zero.mpr (by simpa using hd.length_le))

theorem down_iff {β α : Type*} {J : IdealOn β} {C : PrefixCode β α} {T : BranchTree J}
    {s : List β} (hs : Pruned C T s) (hn : s∉C.stop) (b : β) :
    Down C T (s++[b]) s ↔ s++[b]∈T.nodes := by
  constructor
  · intro h
    exact h.2.1.1
  · intro hb
    refine ⟨hs,⟨hb,?_⟩,b,rfl⟩
    rintro ⟨d,hd,hpref,hneq⟩
    have len : d.length ≤ s.length := by
      have le := hpref.length_le
      have ne : d.length ≠ (s++[b]).length := fun eq => hneq (hpref.eq_of_length eq)
      simp only [List.length_append, List.length_singleton] at le ne
      omega
    have hds := List.prefix_of_prefix_length_le hpref (List.prefix_append _ _) len
    by_cases eq : d=s
    · exact hn (eq ▸ hd)
    · exact hs.2 ⟨d,hd,hds,eq⟩

/-- If every branch of the original tree hits the same fixed stopping
antichain, the truncated tree is genuinely well-founded (no uniform
finite bound on its height is asserted). -/
theorem pruned_wf {β α : Type*} {J : IdealOn β} {C : PrefixCode β α} {T : BranchTree J}
    (halt : ∀ x : ℕ→β, Branch T x → ∃ n, pref x n ∈ C.stop) :
    WellFounded (Down C T) := by
  classical
  rw [wellFounded_iff_isEmpty_descending_chain]
  refine ⟨?_⟩
  rintro ⟨s,hs⟩
  let b : ℕ→β := fun n => (hs n).2.2.choose
  have hb : ∀ n, s (n+1) = s n ++ [b n] := fun n => (hs n).2.2.choose_spec
  obtain ⟨x,hx⟩ := chain_pref s b hb
  have hbranch : Branch T x := by
    intro n
    apply tree_pref T (prefix_mono x (show n ≤ (s 0).length+n from by omega))
    rw [hx]
    exact (hs n).1.1
  obtain ⟨n,hn⟩ := halt x hbranch
  have hp := prefix_mono x (show n ≤ (s 0).length+(n+1) from by omega)
  have hne : pref x n ≠ pref x ((s 0).length+(n+1)) := by
    intro eq
    have := congrArg List.length eq
    simp only [prefix_length] at this
    omega
  rw [hx] at hp hne
  exact (hs (n+1)).1.2 ⟨pref x n,hn,hp,hne⟩

end KiharaNg
