import StationaryClosureClub

namespace BaireGames
open Set Function Cardinal Order
open scoped Cardinal
noncomputable section

variable {A : Type} [LinearOrder A] [WellFoundedLT A] [IsRegularCardinalOrder A]
  [Nonempty A]

def prefixSequence (S : Set A) (f : A→ℕ→A) (g : ℕ→A) : ℕ→Prefix A
  | 0 => ⟨0,Fin.elim0⟩
  | n+1 => extendPrefix S f (prefixSequence S f g n) (g n)

lemma prefixSequence_invariant (hA : ℵ₀<#A)
    {S : Set A} (hS : IsStationary S) {f : A→ℕ→A} (hf : ∀ a∈S,SeqSup (f a) a)
    {δ : A} (hδ : δ∈closureClub hA S f) {g : ℕ→A} (hg : SeqSup g δ) (n : ℕ) :
    GoodPrefix S f (prefixSequence S f g n) ∧
      ∀ i, (prefixSequence S f g n).2 i<δ := by
  induction n with
  | zero =>
    exact ⟨hS.mono (fun a ha=>⟨ha,fun i =>Fin.elim0 i⟩),fun i=>Fin.elim0 i⟩
  | succ n IH =>
    exact ⟨(extendPrefix_good hA hf IH.1 (g n)).1,
      closed_under_step hA hδ hg IH.2 (seqSup_lt hg n)⟩

lemma prefixSequence_step (hA : ℵ₀<#A)
    {S : Set A} (hS : IsStationary S) {f : A→ℕ→A} (hf : ∀ a∈S,SeqSup (f a) a)
    {δ : A} (hδ : δ∈closureClub hA S f) {g : ℕ→A} (hg : SeqSup g δ) (n : ℕ) :
    Extends (prefixSequence S f g n) (prefixSequence S f g (n+1)) ∧
      (prefixSequence S f g n).1 < (prefixSequence S f g (n+1)).1 ∧
      ∃ i : Fin (prefixSequence S f g (n+1)).1,
        g n < (prefixSequence S f g (n+1)).2 i :=
  (extendPrefix_good hA hf (prefixSequence_invariant hA hS hf hδ hg n).1 (g n)).2

omit [LinearOrder A] [WellFoundedLT A] [IsRegularCardinalOrder A] [Nonempty A] in
lemma chain_extends {p : ℕ→Prefix A} (hp : ∀ n,Extends (p n) (p (n+1))) :
    ∀ n m, n≤m → Extends (p n) (p m) := by
  intro n m hnm
  induction m, hnm using Nat.le_induction with
  | base => exact extends_refl _
  | succ n' hle IH => exact extends_trans IH (hp n')

omit [LinearOrder A] [WellFoundedLT A] [IsRegularCardinalOrder A] [Nonempty A] in
lemma chain_length {p : ℕ→Prefix A} (hp : ∀ n,(p n).1<(p (n+1)).1) :
    ∀ n,n≤(p n).1 := by
  intro n
  induction n with
  | zero => exact Nat.zero_le _
  | succ n IH => exact Nat.succ_le_of_lt (IH.trans_lt (hp n))

def limitBranch (p : ℕ→Prefix A) (hp : ∀ n,(p n).1<(p (n+1)).1) : ℕ→A :=
  fun n => (p (n+1)).2 ⟨n,by
    have := chain_length hp (n+1)
    omega⟩

omit [LinearOrder A] [WellFoundedLT A] [IsRegularCardinalOrder A] [Nonempty A] in
lemma limitBranch_matches {p : ℕ→Prefix A}
    (he : ∀ n,Extends (p n) (p (n+1))) (hp : ∀ n,(p n).1<(p (n+1)).1) (m : ℕ) :
    Matches (p m) (limitBranch p hp) := by
  intro i
  unfold limitBranch
  rcases le_total (i.val+1) m with h | h
  · obtain ⟨hl,hh⟩ := chain_extends he (i.val+1) m h
    have hi : i.val < (p (i.val+1)).1 :=
      lt_of_lt_of_le (Nat.lt_succ_self _) (chain_length hp _)
    exact (hh ⟨i.val,hi⟩).symm
  · obtain ⟨hl,hh⟩ := chain_extends he m (i.val+1) h
    exact hh i

variable [TopologicalSpace A]

omit [LinearOrder A] [WellFoundedLT A] [IsRegularCardinalOrder A] [Nonempty A] in
/-- The conjunction of all finite prefix witnesses forces membership in
the actual closed subset of the countable product. -/
lemma limitBranch_mem_closed {C : Set (ℕ→A)} (hC : IsClosed C)
    {p : ℕ→Prefix A} (he : ∀ n,Extends (p n) (p (n+1))) (hp : ∀ n,(p n).1<(p (n+1)).1)
    (hw : ∀ n,∃ x∈C, Matches (p n) x) :
    limitBranch p hp ∈ C := by
  by_contra hn
  obtain ⟨F,u,hu,hsub⟩ := isOpen_pi_iff.1 hC.isOpen_compl (limitBranch p hp) hn
  let m := F.sup id + 1
  obtain ⟨x,hx,hxm⟩ := hw m
  have hx' : x∈(F : Set ℕ).pi u := by
    intro i hi
    have hlim : i < (p m).1 := by
      have hj : i ≤ F.sup id := Finset.le_sup (f:=id) hi
      exact (Nat.lt_succ_of_le hj).trans_le (chain_length hp m)
    have hxi : x i = limitBranch p hp i :=
      (hxm ⟨i,hlim⟩).trans ((limitBranch_matches he hp m ⟨i,hlim⟩).symm)
    rw [hxi]
    exact (hu i hi).2
  exact (hsub hx') hx

/-- Closed-set reflection to a club of countably cofinal limit ordinals.
This is the main nontrivial mathematical lemma of the paper proof. -/
theorem closed_reflection (hA : ℵ₀<#A) {S : Set A} (hS : IsStationary S)
    {C : Set (ℕ→A)} (hC : IsClosed C) {f : A→ℕ→A}
    (hf : ∀ a∈S,SeqSup (f a) a) (hmem : ∀a∈S,f a∈C) :
    ∃ D : Set A, IsClub D ∧ ∀ δ∈D, δ∈OmegaCofinals A →
      ∃ x∈C,SeqSup x δ := by
  refine ⟨closureClub hA S f,closureClub_club hA S f,?_⟩
  intro δ hδ hω
  obtain ⟨g,hg⟩ := hω
  let p := prefixSequence S f g
  have hstep := prefixSequence_step hA hS hf hδ hg
  have he : ∀ n,Extends (p n) (p (n+1)) := fun n => (hstep n).1
  have hp : ∀ n,(p n).1<(p (n+1)).1 := fun n => (hstep n).2.1
  let x := limitBranch p hp
  have hmatch : ∀ n,Matches (p n) x := limitBranch_matches he hp
  have hw : ∀ n,∃ a∈S,Matches (p n) (f a) := fun n =>
    (prefixSequence_invariant hA hS hf hδ hg n).1.nonempty
  refine ⟨x,limitBranch_mem_closed hC he hp (fun n => by
    obtain ⟨a,ha,ham⟩ := hw n
    exact ⟨f a,hmem a ha,ham⟩),?_⟩
  have hbelow : ∀ i,x i<δ := by
    intro i
    exact (prefixSequence_invariant hA hS hf hδ hg (i+1)).2 _
  refine ⟨?_,?_,?_⟩
  · intro i j hij
    obtain ⟨a,ha,ham⟩ := hw (j+1)
    have hj : j<(p (j+1)).1 := (Nat.lt_succ_self j).trans_le (chain_length hp _)
    have hi : i<(p (j+1)).1 := hij.trans hj
    have h₁ : x i=f a i :=
      (hmatch (j+1) ⟨i,hi⟩).trans (ham ⟨i,hi⟩).symm
    have h₂ : x j=f a j :=
      (hmatch (j+1) ⟨j,hj⟩).trans (ham ⟨j,hj⟩).symm
    rw [h₁,h₂]
    exact (hf a ha).1 hij
  · rintro _ ⟨i,rfl⟩
    exact (hbelow i).le
  · intro a ha
    by_contra hn
    have hlt : a < δ := lt_of_not_ge hn
    obtain ⟨_,⟨n,rfl⟩,hn',_⟩ := hg.2.exists_between hlt
    obtain ⟨i,hi⟩ := (hstep n).2.2
    have hxi : x i.val = (p (n+1)).2 i := hmatch (n+1) i
    exact (hn'.trans (hi.trans_eq hxi.symm)).not_ge (ha ⟨i.val,rfl⟩)

end
end BaireGames
