import GadgetSupport
import Mathlib.Logic.Equiv.Set
import Mathlib.Logic.Equiv.Sum

/-! Finite cumulative ranks over actual atoms. These are the full
ambient power-set layers, not merely finitely generated term codes.
The hereditary-symmetry predicate restricts the same ranks exactly as
in the finite-support Fraenkel–Mostowski construction. -/
namespace FiniteDivision.FM

open Set

def Rank : ℕ → Type
  | 0 => Atom
  | n+1 => Atom ⊕ Set (Rank n)

def atom : (n : ℕ) → Atom → Rank n
  | 0,a => a
  | _+1,a => Sum.inl a

def node {n : ℕ} (s : Set (Rank n)) : Rank (n+1) := Sum.inr s

def mem {n : ℕ} (x : Rank n) : Rank (n+1) → Prop
  | Sum.inl _ => False
  | Sum.inr s => x∈s

@[simp] theorem mem_node {n : ℕ} (x : Rank n) (s : Set (Rank n)) :
    mem x (node s) ↔ x∈s := Iff.rfl

theorem atom_injective (n : ℕ) : Function.Injective (atom n) := by
  cases n
  · exact fun _ _ h => h
  · exact fun _ _ h => Sum.inl.inj h

theorem node_injective {n : ℕ} : Function.Injective (@node n) := fun _ _ h => Sum.inr.inj h

def rankPerm (p : Equiv.Perm Atom) : (n : ℕ) → Equiv.Perm (Rank n)
  | 0 => p
  | n+1 => Equiv.sumCongr p (Equiv.setCongr (rankPerm p n))

@[simp] theorem act_atom (p : Equiv.Perm Atom) (n : ℕ) (a : Atom) :
    rankPerm p n (atom n a) = atom n (p a) := by cases n <;> rfl

@[simp] theorem act_node (p : Equiv.Perm Atom) {n : ℕ} (s : Set (Rank n)) :
    rankPerm p (n+1) (node s) = node (rankPerm p n '' s) := rfl

/-- The ambient group action extends to every finite power-set rank. -/
theorem rankPerm_comp (p q : Equiv.Perm Atom) (n : ℕ) (x : Rank n) :
    rankPerm (p*q) n x = rankPerm p n (rankPerm q n x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    cases x with
    | inl a => rfl
    | inr s =>
      change node (rankPerm (p*q) n '' s) = node (rankPerm p n '' (rankPerm q n '' s))
      apply congrArg node
      rw [Set.image_image]
      ext z
      constructor
      · rintro ⟨v,hv,rfl⟩
        exact ⟨v,hv,(ih v).symm⟩
      · rintro ⟨v,hv,rfl⟩
        exact ⟨v,hv,ih v⟩

def HasSupport {n : ℕ} (x : Rank n) (S : Finset Atom) : Prop :=
  ∀ g : Move, Fixes g S → rankPerm g.atomPerm n x = x

def Symmetric {n : ℕ} (x : Rank n) : Prop := ∃ S, HasSupport x S

def HS : (n : ℕ) → Rank n → Prop
  | 0,a => Symmetric a
  | n+1,Sum.inl a => Symmetric (atom (n+1) a)
  | n+1,Sum.inr s => Symmetric (node s) ∧ ∀ x∈s, HS n x

theorem hs_supported {n : ℕ} {x : Rank n} (h : HS n x) : Symmetric x := by
  cases n
  · exact h
  · cases x
    · exact h
    · exact h.1

theorem support_mono {n : ℕ} {x : Rank n} {S T : Finset Atom}
    (h : HasSupport x S) (hst : S ⊆ T) : HasSupport x T :=
  fun g hg => h g (fun a ha => hg a (hst ha))

theorem atom_supported (n : ℕ) (a : Atom) : Symmetric (atom n a) := by
  classical
  exact ⟨{a},fun g h => by rw [act_atom,h a (Finset.mem_singleton_self a)]⟩

theorem atom_HS (n : ℕ) (a : Atom) : HS n (atom n a) := by
  cases n <;> exact atom_supported _ _

theorem empty_supported (n : ℕ) : HasSupport (node (∅ : Set (Rank n))) ∅ := by
  intro g _
  simp [act_node]

theorem empty_HS (n : ℕ) : HS (n+1) (node (∅ : Set (Rank n))) := by
  exact ⟨⟨∅,empty_supported n⟩,fun x hx => (Set.notMem_empty x hx).elim⟩

theorem singleton_HS {n : ℕ} {x : Rank n} (h : HS n x) :
    HS (n+1) (node {x}) := by
  obtain ⟨S,hS⟩ := hs_supported h
  refine ⟨⟨S,fun g hg => ?_⟩,fun y hy => ?_⟩
  · rw [act_node,Set.image_singleton,hS g hg]
  · exact (Set.mem_singleton_iff.mp hy).symm ▸ h

theorem doubleton_HS {n : ℕ} {x y : Rank n} (hx : HS n x) (hy : HS n y) :
    HS (n+1) (node {x,y}) := by
  classical
  obtain ⟨S,hS⟩ := hs_supported hx
  obtain ⟨T,hT⟩ := hs_supported hy
  refine ⟨⟨S∪T,fun g hg => ?_⟩,fun z hz => ?_⟩
  · rw [act_node,Set.image_pair,support_mono hS Finset.subset_union_left g hg,
      support_mono hT Finset.subset_union_right g hg]
  · rcases Set.mem_insert_iff.mp hz with e|e
    · exact e.symm ▸ hx
    · exact (Set.mem_singleton_iff.mp e).symm ▸ hy

/-- The usual actual Kuratowski pair, at two further ranks. -/
def pair {n : ℕ} (x y : Rank n) : Rank (n+2) :=
  node ({node ({x} : Set (Rank n)),node ({x,y} : Set (Rank n))} : Set (Rank (n+1)))

theorem pair_HS {n : ℕ} {x y : Rank n} (hx : HS n x) (hy : HS n y) :
    HS (n+2) (pair x y) :=
  doubleton_HS (singleton_HS hx) (doubleton_HS hx hy)

@[simp] theorem act_pair (p : Equiv.Perm Atom) {n : ℕ} (x y : Rank n) :
    rankPerm p (n+2) (pair x y) = pair (rankPerm p n x) (rankPerm p n y) := by
  simp only [pair,act_node,Set.image_pair,Set.image_singleton]

theorem pair_inj {n : ℕ} {x y a b : Rank n} (h : pair x y = pair a b) : x=a ∧ y=b := by
  have h := node_injective h
  rw [Set.pair_eq_pair_iff] at h
  rcases h with ⟨h1,h2⟩|⟨h1,h2⟩
  · have e := Set.singleton_eq_singleton_iff.mp (node_injective h1)
    subst a
    have h2 := node_injective h2
    rcases Set.pair_eq_pair_iff.mp h2 with ⟨_,he⟩|⟨he1,he2⟩
    · exact ⟨rfl,he⟩
    · exact ⟨rfl,he2.trans he1⟩
  · have h1 := node_injective h1
    have h2 := node_injective h2
    have ea : a=x := by
      have hmem : a ∈ ({a,b} : Set (Rank n)) := by simp
      rw [←h1] at hmem
      exact Set.mem_singleton_iff.mp hmem
    have eb : b=x := by
      have hmem : b ∈ ({a,b} : Set (Rank n)) := by simp
      rw [←h1] at hmem
      exact Set.mem_singleton_iff.mp hmem
    have ey : y=a := by
      have hmem : y ∈ ({x,y} : Set (Rank n)) := by simp
      rw [h2] at hmem
      exact Set.mem_singleton_iff.mp hmem
    exact ⟨ea.symm,ey.trans (ea.trans eb.symm)⟩

/-- The sets 0 and 1, coded at rank 2; they are pure and fixed by every
permutation of the atoms. -/
def tag (e : Fin 2) : Rank 2 :=
  if e=0 then node (∅ : Set (Rank 1)) else node ({node (∅ : Set (Rank 0))} : Set (Rank 1))

theorem tag_HS (e : Fin 2) : HS 2 (tag e) := by
  unfold tag
  split
  · exact empty_HS 1
  · exact singleton_HS (empty_HS 0)

@[simp] theorem act_tag (p : Equiv.Perm Atom) (e : Fin 2) : rankPerm p 2 (tag e) = tag e := by
  unfold tag
  split <;> simp [act_node]

theorem tag_injective : Function.Injective tag := by
  intro a b h
  by_contra hne
  have cases : (a=0 ∧ b=1) ∨ (a=1 ∧ b=0) := by
    have ha : a=0 ∨ a=1 := by omega
    have hb : b=0 ∨ b=1 := by omega
    rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> simp_all
  have diff : tag 0 ≠ tag 1 := by
    intro eq
    have h' := node_injective eq
    simp at h'
  rcases cases with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact diff h
  · exact diff h.symm

def aCode (a : A) : Rank 2 := atom 2 (.inl a)
def bCode (b : B) : Rank 2 := atom 2 (.inr b)
def a2Code (a : Fin 2 × A) : Rank 4 := pair (tag a.1) (aCode a.2)
def b2Code (b : Fin 2 × B) : Rank 4 := pair (tag b.1) (bCode b.2)

@[simp] theorem act_a (g : Move) (a : A) : rankPerm g.atomPerm 2 (aCode a) = aCode (g.onA a) := rfl
@[simp] theorem act_b (g : Move) (b : B) : rankPerm g.atomPerm 2 (bCode b) = bCode (g.onB b) := rfl
@[simp] theorem act_a2 (g : Move) (a : Fin 2 × A) :
    rankPerm g.atomPerm 4 (a2Code a) = a2Code (a.1,g.onA a.2) := by simp [a2Code]
@[simp] theorem act_b2 (g : Move) (b : Fin 2 × B) :
    rankPerm g.atomPerm 4 (b2Code b) = b2Code (b.1,g.onB b.2) := by simp [b2Code]

theorem aCode_inj : Function.Injective aCode := fun _ _ h => Sum.inl.inj (atom_injective 2 h)
theorem bCode_inj : Function.Injective bCode := fun _ _ h => Sum.inr.inj (atom_injective 2 h)
theorem a2Code_inj : Function.Injective a2Code := fun _ _ h =>
  Prod.ext (tag_injective (pair_inj h).1) (aCode_inj (pair_inj h).2)
theorem b2Code_inj : Function.Injective b2Code := fun _ _ h =>
  Prod.ext (tag_injective (pair_inj h).1) (bCode_inj (pair_inj h).2)

theorem aCode_HS (a : A) : HS 2 (aCode a) := atom_HS _ _
theorem bCode_HS (b : B) : HS 2 (bCode b) := atom_HS _ _
theorem a2Code_HS (a : Fin 2 × A) : HS 4 (a2Code a) := pair_HS (tag_HS _) (aCode_HS _)
theorem b2Code_HS (b : Fin 2 × B) : HS 4 (b2Code b) := pair_HS (tag_HS _) (bCode_HS _)

end FiniteDivision.FM
