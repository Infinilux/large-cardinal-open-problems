import Mathlib.Data.List.OfFn
import Mathlib.Data.Fin.Tuple.Take
import Mathlib.Order.WellFounded
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Countable
import Mathlib.Data.Nat.Pairing
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Tactic

/-! The actual finite-prefix/branching-tree presentation used in Kihara--Ng,
Convention 2.5 and Definitions 3.8--3.9. A fixed stopping antichain and
its output labels represent a partial continuous discrete-valued map. -/
namespace KiharaNg
open Set
universe u v w

structure IdealOn (α : Type u) where
  small : Set α → Prop
  finite : ∀ {A : Set α}, A.Finite → small A
  mono : ∀ {A B : Set α}, A ⊆ B → small B → small A
  union : ∀ {A B : Set α}, small A → small B → small (A ∪ B)
  proper : ¬ small univ

def Big {α : Type u} (I : IdealOn α) (A : Set α) : Prop := I.small Aᶜ

theorem big_univ {α : Type u} (I : IdealOn α) : Big I univ := by
  exact I.finite (by simp)

theorem big_mono {α : Type u} {I : IdealOn α} {A B : Set α}
    (h : A ⊆ B) (hA : Big I A) : Big I B :=
  I.mono (compl_subset_compl.mpr h) hA

theorem big_inter {α : Type u} {I : IdealOn α} {A B : Set α}
    (hA : Big I A) (hB : Big I B) : Big I (A ∩ B) := by
  change I.small (A ∩ B)ᶜ
  rw [compl_inter]
  exact I.union hA hB

theorem big_nonempty {α : Type u} {I : IdealOn α} {A : Set α} (hA : Big I A) :
    A.Nonempty := by
  by_contra h
  rw [Set.not_nonempty_iff_eq_empty] at h
  apply I.proper
  simpa [Big,h] using hA

def pref {β : Type v} (x : ℕ → β) (n : ℕ) : List β :=
  List.ofFn (fun i : Fin n => x i)

@[simp] theorem prefix_zero {β : Type v} (x : ℕ → β) : pref x 0 = [] := by
  simp [pref]

@[simp] theorem prefix_length {β : Type v} (x : ℕ → β) (n : ℕ) :
    (pref x n).length = n := by simp [pref]

theorem prefix_succ {β : Type v} (x : ℕ → β) (n : ℕ) :
    pref x (n+1) = pref x n ++ [x n] := by
  unfold pref
  rw [List.ofFn_succ']
  simp only [List.concat_eq_append, Fin.val_castSucc, Fin.val_last]

theorem prefix_mono {β : Type v} (x : ℕ → β) {n m : ℕ} (h : n ≤ m) :
    pref x n <+: pref x m := by
  induction m with
  | zero =>
      have eq : n=0 := by omega
      subst n
      exact List.prefix_refl _
  | succ m ih =>
      by_cases hn : n = m+1
      · subst n; exact List.prefix_refl _
      · rw [prefix_succ]
        exact (ih (by omega)).trans (List.prefix_append _ _)

structure BranchTree {β : Type v} (J : IdealOn β) where
  nodes : Set (List β)
  root : [] ∈ nodes
  parent : ∀ {s b}, s ++ [b] ∈ nodes → s ∈ nodes
  branching : ∀ s ∈ nodes, Big J {b | s ++ [b] ∈ nodes}

def Branch {β : Type v} {J : IdealOn β} (T : BranchTree J) (x : ℕ → β) : Prop :=
  ∀ n, pref x n ∈ T.nodes

theorem tree_pref {β : Type v} {J : IdealOn β} (T : BranchTree J)
    {s t : List β} (h : s <+: t) (ht : t ∈ T.nodes) : s ∈ T.nodes := by
  obtain ⟨r,rfl⟩ := h
  induction r using List.reverseRecOn with
  | nil => simpa using ht
  | append_singleton r b ih =>
      apply ih
      apply T.parent (b:=b)
      simpa [List.append_assoc] using ht

structure PrefixCode (β : Type v) (α : Type u) where
  stop : Set (List β)
  out : List β → α
  antichain : ∀ s ∈ stop, ∀ t ∈ stop, s <+: t → s=t

/-- Exactly the original branching-tree witness, with the fixed partial
continuous map presented by its stopping antichain as in Convention 2.5. -/
def GameReduce {α : Type u} {β : Type v} (I : IdealOn α) (J : IdealOn β) : Prop :=
  ∃ code : PrefixCode β α, ∀ A : Set α, Big I A →
    ∃ T : BranchTree J, ∀ x : ℕ → β, Branch T x →
      ∃ n, pref x n ∈ code.stop ∧ code.out (pref x n) ∈ A

def LegalRev {β : Type v} (p : List β → Set β) : List β → Prop
  | [] => True
  | b :: s => LegalRev p s ∧ b ∈ p s.reverse

def legal {β : Type v} (p : List β → Set β) (s : List β) := LegalRev p s.reverse

@[simp] theorem legal_nil {β : Type v} (p : List β → Set β) : legal p [] := trivial

@[simp] theorem legal_snoc {β : Type v} (p : List β → Set β) (s : List β) (b : β) :
    legal p (s++[b]) ↔ legal p s ∧ b ∈ p s := by
  simp [legal,LegalRev,List.reverse_append]

def policyTree {β : Type v} (J : IdealOn β) (p : List β → Set β)
    (big : ∀ s, Big J (p s)) : BranchTree J where
  nodes := {s | legal p s}
  root := legal_nil p
  parent := fun h => ((legal_snoc p _ _).mp h).1
  branching := by
    intro s hs
    change legal p s at hs
    have eq : {b | s ++ [b] ∈ {s | legal p s}} = p s := by
      ext b
      simp [legal_snoc,hs]
    rw [eq]
    exact big s

theorem branch_policy {β : Type v} {J : IdealOn β} {p : List β → Set β}
    {hbig : ∀ s, Big J (p s)} {x : ℕ → β}
    (hx : Branch (policyTree J p hbig) x) (n : ℕ) :
    x n ∈ p (pref x n) := by
  have h := hx (n+1)
  change legal p (pref x (n+1)) at h
  rw [prefix_succ] at h
  exact ((legal_snoc p _ _).mp h).2

/-- The ordinary (single-query) Katětov relation implies the actual
game-theoretic relation. -/
def Katetov {α : Type u} {β : Type v} (I : IdealOn α) (J : IdealOn β) : Prop :=
  ∃ g : β → α, ∀ A, I.small A → J.small (g ⁻¹' A)

theorem katetov_game {α : Type u} {β : Type v} [Nonempty α]
    {I : IdealOn α} {J : IdealOn β} (h : Katetov I J) : GameReduce I J := by
  classical
  obtain ⟨g,hg⟩ := h
  let code : PrefixCode β α := {
    stop := {s | s.length = 1}
    out := fun s => match s with | [b] => g b | _ => Classical.choice inferInstance
    antichain := by
      intro s hs t ht hp
      exact hp.eq_of_length (hs.trans ht.symm) }
  refine ⟨code,?_⟩
  intro A hA
  have hb : Big J (g ⁻¹' A) := hg Aᶜ hA
  let p : List β → Set β := fun s => if s=[] then g ⁻¹' A else univ
  have hp s : Big J (p s) := by
    by_cases hs : s=[]
    · simpa [p,hs] using hb
    · simpa [p,hs] using big_univ J
  refine ⟨policyTree J p hp,?_⟩
  intro x hx
  have hx0 := branch_policy hx 0
  have hxA : g (x 0) ∈ A := by simpa [p] using hx0
  refine ⟨1,by simp [code],?_⟩
  rw [prefix_succ]
  simpa [code] using hxA

end KiharaNg
