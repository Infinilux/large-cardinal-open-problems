import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Logic.Equiv.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic

/-! The finite-support block model at the ranks relevant to RRT:
atoms, finite atom sets, supported subsets, and supported equivalence
relations on finite subsets. A block-index support is equivalent to a
finite atom support since every block is finite. -/
namespace RainbowBlocks
open scoped Classical
abbrev Atom (k : ℕ) := ℕ × Fin k
abbrev MSet (k m : ℕ) := {s : Finset (Atom k) // s.card=m}
abbrev BlockPerm (k : ℕ) := {g : Equiv.Perm (Atom k) // ∀ x,(g x).1=x.1}
variable {k m : ℕ}

def block (i : ℕ) : Finset (Atom k) := Finset.univ.map ⟨fun a => (i,a),fun _ _ h => congrArg Prod.snd h⟩
@[simp] lemma mem_block (x : Atom k) (i : ℕ) : x∈block i ↔ x.1=i := by
  constructor
  · intro h
    obtain ⟨a,_,rfl⟩ := Finset.mem_map.mp h
    rfl
  · intro h
    exact Finset.mem_map.mpr ⟨x.2,Finset.mem_univ _,Prod.ext h.symm rfl⟩
@[simp] lemma card_block (i : ℕ) : (block (k:=k) i).card=k := by simp [block]
lemma blocks_disjoint {i j : ℕ} (h : i≠j) : Disjoint (block (k:=k) i) (block j) := by
  rw [Finset.disjoint_left]
  intro x hx hy
  exact h ((mem_block x i).mp hx |>.symm.trans ((mem_block x j).mp hy))

def localSwap (a b : Atom k) (h : a.1=b.1) : BlockPerm k :=
  ⟨Equiv.swap a b,by
    intro x
    simp only [Equiv.swap_apply_def]
    split_ifs with h1 h2
    · simpa [h1] using h.symm
    · simpa [h2] using h
    · rfl⟩

def fixes (E : Finset ℕ) (g : BlockPerm k) : Prop :=
  ∀ x : Atom k,x.1∈E → g.val x=x

lemma localSwap_fixes (E : Finset ℕ) (a b : Atom k) (h : a.1=b.1) (he : a.1∉E) :
    fixes E (localSwap a b h) := by
  intro x hx
  have hxa : x≠a := fun e => he (e ▸ hx)
  have hxb : x≠b := fun e => he (h.symm ▸ (e ▸ hx))
  exact Equiv.swap_apply_of_ne_of_ne hxa hxb

def moveFinset (g : BlockPerm k) (S : Finset (Atom k)) : Finset (Atom k) :=
  S.map g.val.toEmbedding
def move (g : BlockPerm k) (S : MSet k m) : MSet k m :=
  ⟨moveFinset g S.val,by simp [moveFinset,S.property]⟩
@[simp] lemma move_val (g : BlockPerm k) (S : MSet k m) : (move g S).val=moveFinset g S.val := rfl
@[simp] lemma mem_moveFinset (g : BlockPerm k) (S : Finset (Atom k)) (x : Atom k) :
    g.val x∈moveFinset g S ↔ x∈S := by simp [moveFinset]
lemma moveFinset_eq_self (g : BlockPerm k) (S : Finset (Atom k)) (h : ∀ x∈S,g.val x∈S) :
    moveFinset g S=S := by
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp hx
    exact h y hy
  · simp [moveFinset]

lemma swap_in_inside (S : Finset (Atom k)) (a b : Atom k) (h : a.1=b.1) (ha : a∈S) (hb : b∈S) :
    moveFinset (localSwap a b h) S=S := by
  apply moveFinset_eq_self
  intro x hx
  simp only [localSwap,Equiv.swap_apply_def]
  split_ifs <;> assumption
lemma swap_in_outside (S : Finset (Atom k)) (a b : Atom k) (h : a.1=b.1) (ha : a∉S) (hb : b∉S) :
    moveFinset (localSwap a b h) S=S := by
  apply moveFinset_eq_self
  intro x hx
  have hxa : x≠a := fun e => ha (e ▸ hx)
  have hxb : x≠b := fun e => hb (e ▸ hx)
  simpa only [localSwap,Equiv.swap_apply_of_ne_of_ne hxa hxb] using hx

def replace (S : MSet k m) (a b : Atom k) (ha : a∈S.val) (hb : b∉S.val) : MSet k m :=
  ⟨insert b (S.val.erase a),by
    rw [Finset.card_insert_of_notMem (fun h => hb (Finset.mem_of_mem_erase h)),Finset.card_erase_of_mem ha,S.property]
    have := Finset.card_pos.mpr ⟨a,ha⟩
    rw [S.property] at this
    omega⟩
lemma replace_ne (S : MSet k m) (a b : Atom k) (ha : a∈S.val) (hb : b∉S.val) :
    replace S a b ha hb≠S := by
  intro e
  have h : b∈(replace S a b ha hb).val := Finset.mem_insert_self _ _
  rw [e] at h
  exact hb h

lemma swap_replace (S : MSet k m) (a b : Atom k) (h : a.1=b.1)
    (ha : a∈S.val) (hb : b∉S.val) :
    move (localSwap a b h) S=replace S a b ha hb := by
  have hab : a≠b := fun e => hb (e ▸ ha)
  apply Subtype.ext
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp hx
    change Equiv.swap a b y∈insert b (S.val.erase a)
    have hyb : y≠b := fun e => hb (e ▸ hy)
    by_cases hya : y=a
    · subst y
      simp
    · rw [Equiv.swap_apply_of_ne_of_ne hya hyb]
      exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hya,hy⟩)
  · rw [(replace S a b ha hb).property,(move (localSwap a b h) S).property]

lemma replace_pair_unique (S : MSet k m) {a b a' b' : Atom k}
    (ha : a∈S.val) (hb : b∉S.val) (ha' : a'∈S.val) (hb' : b'∉S.val)
    (e : replace S a b ha hb=replace S a' b' ha' hb') :
    a=a' ∧ b=b' := by
  have he := congrArg Subtype.val e
  have bb : b=b' := by
    have h : b∈insert b' (S.val.erase a') := by
      change b∈(replace S a' b' ha' hb').val
      rw [←e]
      exact Finset.mem_insert_self _ _
    exact (Finset.mem_insert.mp h).resolve_right (fun h => hb (Finset.mem_of_mem_erase h))
  refine ⟨?_,bb⟩
  by_contra hn
  have h : a∈insert b' (S.val.erase a') := Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hn,ha⟩)
  change a∈(replace S a' b' ha' hb').val at h
  rw [←e] at h
  rcases Finset.mem_insert.mp h with h|h
  · exact hb (h ▸ ha)
  · exact (Finset.mem_erase.mp h).1 rfl

lemma map_replace (g : BlockPerm k) (S : MSet k m) (a b : Atom k) (ha : a∈S.val) (hb : b∉S.val)
    (hS : move g S=S) :
    move g (replace S a b ha hb)=replace S (g.val a) (g.val b)
      (by rw [←hS]; exact (mem_moveFinset g S.val a).mpr ha)
      (by rw [←hS]; exact fun h => hb ((mem_moveFinset g S.val b).mp h)) := by
  apply Subtype.ext
  change Finset.map g.val.toEmbedding (insert b (S.val.erase a)) =
    insert (g.val b) (S.val.erase (g.val a))
  rw [Finset.map_insert,Finset.map_erase]
  change insert (g.val b) ((move g S).val.erase (g.val a))=_
  rw [hS]

def SupportedSubset (Y : Set (Atom k)) : Prop :=
  ∃ E : Finset ℕ,∀ g : BlockPerm k,fixes E g → ∀ x,g.val x∈Y ↔ x∈Y

def OffSupport (E : Finset ℕ) : Set (Atom k) := {x | x.1∉E}
lemma offSupport_supported (E : Finset ℕ) : SupportedSubset (OffSupport (k:=k) E) := by
  refine ⟨∅,fun g _ x => ?_⟩
  change (g.val x).1∉E ↔ x.1∉E
  rw [g.property]

lemma offSupport_infinite (E : Finset ℕ) (hk : 0<k) : (OffSupport (k:=k) E).Infinite := by
  let i : Fin k := ⟨0,hk⟩
  have h : (↑E : Set ℕ)ᶜ.Infinite := E.finite_toSet.infinite_compl
  apply h.mono (show (↑E : Set ℕ)ᶜ ⊆ (Prod.fst : Atom k→ℕ) '' OffSupport E from fun n hn => ⟨(n,i),hn,rfl⟩) |>.of_image
  -- The image of a finite set would be finite.

def SupportedRel (R : Setoid (MSet k m)) (E : Finset ℕ) : Prop :=
  ∀ g : BlockPerm k,fixes E g → ∀ S T,R.r (move g S) (move g T) ↔ R.r S T
def Bounded (R : Setoid (MSet k m)) (n : ℕ) : Prop :=
  ∀ S,Finite {T : MSet k m // R.r S T} ∧ Nat.card {T : MSet k m // R.r S T}≤n
def RainbowOn (R : Setoid (MSet k m)) (Y : Set (Atom k)) : Prop :=
  ∀ S T, (↑S.val : Set (Atom k))⊆Y → (↑T.val : Set (Atom k))⊆Y → R.r S T → S=T

/-- Exact finite-support formulation for the relevant FM set and
fiber-equivalence ranks. Every supported coloring yields such an
equivalence relation, including when its values are not pure sets. -/
def RRT (k m n : ℕ) : Prop :=
  ∀ R : Setoid (MSet k m), (∃ E,SupportedRel R E) → Bounded R n →
    ∃ Y : Set (Atom k),SupportedSubset Y ∧ Y.Infinite ∧ RainbowOn R Y

#print axioms swap_replace
#print axioms map_replace
end RainbowBlocks
