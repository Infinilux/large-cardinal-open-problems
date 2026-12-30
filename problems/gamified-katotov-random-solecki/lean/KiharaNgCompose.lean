import KiharaNgSeparation

/-! Direct composition of an arbitrary game reduction with the fixed
two-query Rado simulation. This preserves the actual prefix-code and
branching-tree semantics, rather than postulating transitivity. -/
namespace KiharaNg
open Set
open Classical
universe u

noncomputable def decodePairs {G : SimpleGraph ℕ} (hG : Rado G) : List ℕ → List ℕ
  | a :: b :: s => rowEmbedding hG (a,b) :: decodePairs hG s
  | _ => []

theorem decode_append_even {G : SimpleGraph ℕ} (hG : Rado G) (s r : List ℕ)
    (he : s.length % 2 = 0) :
    decodePairs hG (s++r) = decodePairs hG s ++ decodePairs hG r := by
  match s with
  | [] => rfl
  | [a] => simp at he
  | a::b::s =>
      have he' : s.length % 2 = 0 := by simp only [List.length_cons] at he; omega
      simp only [List.cons_append,decodePairs]
      rw [decode_append_even hG s r he']
termination_by s.length

theorem decode_length_even {G : SimpleGraph ℕ} (hG : Rado G) (s : List ℕ)
    (he : s.length % 2 = 0) :
    2*(decodePairs hG s).length = s.length := by
  match s with
  | [] => rfl
  | [a] => simp at he
  | a::b::s =>
      have he' : s.length % 2 = 0 := by simp only [List.length_cons] at he; omega
      have ih := decode_length_even hG s he'
      simp only [decodePairs,List.length_cons]
      omega
termination_by s.length

noncomputable def pairRun {G : SimpleGraph ℕ} (hG : Rado G) (x : ℕ→ℕ) : ℕ→ℕ :=
  fun n => rowEmbedding hG (x (2*n),x (2*n+1))

theorem decode_prefix {G : SimpleGraph ℕ} (hG : Rado G) (x : ℕ→ℕ) (n : ℕ) :
    decodePairs hG (pref x (2*n)) = pref (pairRun hG x) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      have eq : 2*(n+1) = (2*n+1)+1 := by omega
      rw [eq,prefix_succ,prefix_succ,List.append_assoc,
        decode_append_even hG _ _ (by simp),prefix_succ,ih]
      rfl

noncomputable def codedStops {α : Type u} {G : SimpleGraph ℕ} (hG : Rado G) (C : PrefixCode ℕ α) :
    PrefixCode ℕ α where
  stop := {s | s.length % 2=0 ∧ decodePairs hG s∈C.stop}
  out := fun s => C.out (decodePairs hG s)
  antichain := by
    intro s hs t ht hp
    obtain ⟨r,rfl⟩ := hp
    have he := hs.1
    have eq := decode_append_even hG s r he
    have hp' : decodePairs hG s <+: decodePairs hG (s++r) := by
      rw [eq]
      exact List.prefix_append _ _
    have same := C.antichain _ hs.2 _ ht.2 hp'
    have len₁ := decode_length_even hG s he
    have len₂ := decode_length_even hG (s++r) ht.1
    rw [← same] at len₂
    exact (List.prefix_append _ _).eq_of_length (len₁.symm.trans len₂)

def goodRows {G : SimpleGraph ℕ} (hG : Rado G) (T : BranchTree (randomIdeal G hG)) (t : List ℕ) : Set ℕ :=
  {i | {j | t++[rowEmbedding hG (i,j)]∉T.nodes}.Finite}

def nextRow {G : SimpleGraph ℕ} (hG : Rado G) (T : BranchTree (randomIdeal G hG)) (t : List ℕ) (i : ℕ) : Set ℕ :=
  {j | t++[rowEmbedding hG (i,j)]∈T.nodes}

theorem goodRows_big {G : SimpleGraph ℕ} (hG : Rado G)
    (T : BranchTree (randomIdeal G hG)) {t : List ℕ} (ht : t∈T.nodes) :
    Big finiteIdeal (goodRows hG T t) := by
  have hsmall : RandomSmall G {v | t++[v]∉T.nodes} := T.branching t ht
  exact random_preimage_rowSmall hG hsmall

theorem nextRow_big {G : SimpleGraph ℕ} (hG : Rado G)
    (T : BranchTree (randomIdeal G hG)) {t : List ℕ} {i : ℕ}
    (hi : i∈goodRows hG T t) : Big finiteIdeal (nextRow hG T t i) :=
  hi

noncomputable def pairPolicy {G : SimpleGraph ℕ} (hG : Rado G)
    (T : BranchTree (randomIdeal G hG)) (s : List ℕ) : Set ℕ :=
  let t := decodePairs hG s
  if t∈T.nodes then
    if s.length % 2=0 then goodRows hG T t
    else if s.getLastD 0 ∈ goodRows hG T t then nextRow hG T t (s.getLastD 0) else univ
  else univ

theorem pairPolicy_big {G : SimpleGraph ℕ} (hG : Rado G)
    (T : BranchTree (randomIdeal G hG)) (s : List ℕ) :
    Big finiteIdeal (pairPolicy hG T s) := by
  classical
  by_cases ht : decodePairs hG s ∈ T.nodes
  · by_cases he : s.length % 2=0
    · simpa [pairPolicy,ht,he] using goodRows_big hG T ht
    · by_cases hi : s.getLastD 0 ∈ goodRows hG T (decodePairs hG s)
      · unfold pairPolicy
        dsimp only
        rw [ite_eq_left ht,ite_eq_right he,ite_eq_left hi]
        exact nextRow_big hG T hi
      · unfold pairPolicy
        dsimp only
        rw [ite_eq_left ht,ite_eq_right he,ite_eq_right hi]
        exact big_univ finiteIdeal
  · simpa [pairPolicy,ht] using big_univ finiteIdeal

theorem pair_policy_branch {G : SimpleGraph ℕ} (hG : Rado G)
    (T : BranchTree (randomIdeal G hG)) {x : ℕ→ℕ}
    (hx : Branch (policyTree finiteIdeal (pairPolicy hG T) (pairPolicy_big hG T)) x) :
    Branch T (pairRun hG x) := by
  intro n
  induction n with
  | zero => exact T.root
  | succ n ih =>
      have hdecode := decode_prefix hG x n
      have ht : decodePairs hG (pref x (2*n))∈T.nodes := hdecode.symm ▸ ih
      have h0 := branch_policy hx (2*n)
      have even : (pref x (2*n)).length % 2=0 := by simp
      have hgood : x (2*n) ∈ goodRows hG T (decodePairs hG (pref x (2*n))) := by
        simpa [pairPolicy,ht,even] using h0
      have h1 := branch_policy hx (2*n+1)
      have hd : decodePairs hG (pref x (2*n+1)) = decodePairs hG (pref x (2*n)) := by
        rw [prefix_succ,decode_append_even hG _ _ even]
        simp [decodePairs]
      have hlast : (pref x (2*n+1)).getLastD 0 = x (2*n) := by
        rw [prefix_succ]
        simp
      have odd : ¬ (pref x (2*n+1)).length % 2=0 := by simp
      have hnext : x (2*n+1) ∈ nextRow hG T (decodePairs hG (pref x (2*n))) (x (2*n)) := by
        unfold pairPolicy at h1
        dsimp only at h1
        rw [hd,ite_eq_left ht,ite_eq_right odd,hlast,ite_eq_left hgood] at h1
        exact h1
      rw [prefix_succ]
      change pref (pairRun hG x) n ++ [rowEmbedding hG (x (2*n),x (2*n+1))] ∈ T.nodes
      rw [← hdecode]
      exact hnext

theorem game_simulate_random {α : Type u} (I : IdealOn α) (G : SimpleGraph ℕ) (hG : Rado G)
    (h : GameReduce I (randomIdeal G hG)) : GameReduce I finiteIdeal := by
  obtain ⟨C,hC⟩ := h
  refine ⟨codedStops hG C,?_⟩
  intro A hA
  obtain ⟨T,hT⟩ := hC A hA
  refine ⟨policyTree finiteIdeal (pairPolicy hG T) (pairPolicy_big hG T),?_⟩
  intro x hx
  obtain ⟨n,hn,hout⟩ := hT (pairRun hG x) (pair_policy_branch hG T hx)
  refine ⟨2*n,?_,?_⟩
  · change (pref x (2*n)).length % 2=0 ∧ decodePairs hG (pref x (2*n))∈C.stop
    exact ⟨by simp,(decode_prefix hG x n).symm ▸ hn⟩
  · change C.out (decodePairs hG (pref x (2*n)))∈A
    rwa [decode_prefix]

/-- The exact strict comparison proved in the paper note: the full
positive source question and its stronger reverse separation. -/
theorem problem5_strict (G : SimpleGraph ℕ) (hG : Rado G) :
    GameReduce (randomIdeal G hG) soleckiIdeal ∧
    ¬ GameReduce soleckiIdeal (randomIdeal G hG) := by
  exact ⟨random_game_below_solecki G hG,
    fun h => solecki_not_game_below_finite (game_simulate_random soleckiIdeal G hG h)⟩

end KiharaNg

#print axioms KiharaNg.problem5_strict
