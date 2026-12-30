import FinitePacking
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Pigeonhole

namespace FiniteDivision

abbrev A := ℕ × Item
abbrev B := ℕ × Fin 2
abbrev Atom := A ⊕ B

def index : Atom → ℕ := Sum.elim Prod.fst Prod.fst

structure Move where
  pi : Equiv.Perm ℕ
  sigma : ∀ (_i : ℕ) (r : Fin 6), Equiv.Perm (Fin (weight r))

def Move.onA (g : Move) (a : A) : A := (g.pi a.1, ⟨a.2.1,g.sigma a.1 a.2.1 a.2.2⟩)
def Move.onB (g : Move) (b : B) : B := (g.pi b.1,b.2)

def Move.comp (g h : Move) : Move :=
  ⟨h.pi.trans g.pi, fun i r => (h.sigma i r).trans (g.sigma (h.pi i) r)⟩
def Move.inv (g : Move) : Move :=
  ⟨g.pi.symm, fun i r => (g.sigma (g.pi.symm i) r).symm⟩

def Move.id : Move := ⟨Equiv.refl _,fun _ _ => Equiv.refl _⟩

@[simp] theorem Move.inv_onA (g : Move) (a : A) : g.inv.onA (g.onA a) = a := by
  rcases a with ⟨i,r,t⟩
  simp [Move.inv,Move.onA]
  exact (g.sigma i r).symm_apply_apply t
@[simp] theorem Move.onA_inv (g : Move) (a : A) : g.onA (g.inv.onA a) = a := by
  rcases a with ⟨i,r,t⟩
  simp [Move.inv,Move.onA]
  exact (g.sigma (g.pi.symm i) r).apply_symm_apply t
@[simp] theorem Move.inv_onB (g : Move) (b : B) : g.inv.onB (g.onB b) = b := by simp [Move.inv,Move.onB]
@[simp] theorem Move.onB_inv (g : Move) (b : B) : g.onB (g.inv.onB b) = b := by simp [Move.inv,Move.onB]

def Move.atomPerm (g : Move) : Equiv.Perm Atom where
  toFun := Sum.map g.onA g.onB
  invFun := Sum.map g.inv.onA g.inv.onB
  left_inv := by intro a; cases a <;> simp
  right_inv := by intro a; cases a <;> simp

@[simp] theorem Move.atom_inl (g : Move) (a : A) : g.atomPerm (.inl a) = .inl (g.onA a) := rfl
@[simp] theorem Move.atom_inr (g : Move) (b : B) : g.atomPerm (.inr b) = .inr (g.onB b) := rfl

/-- The entire prescribed gadget group, as an actual subgroup of all
permutations of the atom type. -/
def GadgetGroup : Subgroup (Equiv.Perm Atom) where
  carrier := {p | ∃ g : Move, g.atomPerm = p}
  one_mem' := ⟨Move.id,by ext a; cases a <;> rfl⟩
  mul_mem' := by
    rintro a b ⟨g,rfl⟩ ⟨h,rfl⟩
    exact ⟨g.comp h,by ext a; cases a <;> rfl⟩
  inv_mem' := by
    rintro a ⟨g,rfl⟩
    exact ⟨g.inv,by ext a; cases a <;> rfl⟩

def Fixes (g : Move) (S : Finset Atom) : Prop := ∀ a ∈ S, g.atomPerm a = a

def Supports (S : Finset Atom) (f : A → B) : Prop :=
  ∀ g : Move, Fixes g S → ∀ a, f (g.onA a) = g.onB (f a)

def AtMost {α β : Type} (k : ℕ) (f : α → β) : Prop :=
  ∀ y, Nonempty ({x // f x = y} ↪ Fin k)
def Exactly {α β : Type} (k : ℕ) (f : α → β) : Prop :=
  ∀ y, Nonempty ({x // f x = y} ≃ Fin k)

/-- Moving only gadget indices, with all internal permutations trivial. -/
def shuffle (pi : Equiv.Perm ℕ) : Move := ⟨pi,fun _ _ => Equiv.refl _⟩
@[simp] theorem shuffle_A (p : Equiv.Perm ℕ) (i : ℕ) (s : Item) :
    (shuffle p).onA (i,s) = (p i,s) := rfl
@[simp] theorem shuffle_B (p : Equiv.Perm ℕ) (i : ℕ) (s : Fin 2) :
    (shuffle p).onB (i,s) = (p i,s) := rfl

noncomputable def supportedIndices (S : Finset Atom) : Finset ℕ := S.image index

theorem fix_swap (S : Finset Atom) {i j : ℕ}
    (hi : i ∉ supportedIndices S) (hj : j ∉ supportedIndices S) :
    Fixes (shuffle (Equiv.swap i j)) S := by
  classical
  intro a ha
  have ha' : index a ∈ supportedIndices S := Finset.mem_image.mpr ⟨a,ha,rfl⟩
  have ni : index a ≠ i := fun e => hi (e ▸ ha')
  have nj : index a ≠ j := fun e => hj (e ▸ ha')
  have ef := Equiv.swap_apply_of_ne_of_ne ni nj
  rcases a with ⟨i',s⟩|⟨i',s⟩
  · change Equiv.swap i j i' = i' at ef
    simp [ef]
  · change Equiv.swap i j i' = i' at ef
    simp [ef]

/-- Every internal item permutation preserves all other gadget indices. -/
noncomputable def internalSwap (i : ℕ) (r : Fin 6) (t u : Fin (weight r)) : Move where
  pi := Equiv.refl _
  sigma := fun j s =>
    if e : j=i ∧ s=r then
      (e.2.symm ▸ (Equiv.swap t u)) else Equiv.refl _

theorem internal_fixes (S : Finset Atom) {i : ℕ}
    (hi : i ∉ supportedIndices S) (r : Fin 6) (t u : Fin (weight r)) :
    Fixes (internalSwap i r t u) S := by
  classical
  intro a ha
  have hx : index a ≠ i := fun e => hi (e ▸ Finset.mem_image.mpr ⟨a,ha,rfl⟩)
  rcases a with ⟨j,s,v⟩|⟨j,b⟩
  · change j≠i at hx
    simp [internalSwap,Move.onA,hx]
  · rfl

theorem const_on_item {S : Finset Atom} {f : A → B}
    (hs : Supports S f) {i : ℕ} (hi : i ∉ supportedIndices S)
    (r : Fin 6) (t u : Fin (weight r)) :
    f (i,⟨r,t⟩) = f (i,⟨r,u⟩) := by
  have h := hs (internalSwap i r t u) (internal_fixes S hi r t u) (i,⟨r,t⟩)
  simpa [internalSwap,Move.onA,Move.onB] using h.symm

theorem huge_index (S : Finset Atom) (n : ℕ) :
    (supportedIndices S).sup id + 1 + n ∉ supportedIndices S := by
  intro h
  have le := Finset.le_sup (f := id) h
  change (supportedIndices S).sup id + 1 + n ≤ (supportedIndices S).sup id at le
  omega

/-- Every bounded-fibre supported map must send an unsupported gadget
to its own two bins, not a supported gadget and not another free gadget. -/
theorem local_output {S : Finset Atom} {f : A → B}
    (hs : Supports S f) (hf : AtMost 16 f)
    {i : ℕ} (hi : i ∉ supportedIndices S) (s : Item) :
    (f (i,s)).1 = i := by
  classical
  rcases e : f (i,s) with ⟨l,j⟩
  change l=i
  by_cases hl : l ∈ supportedIndices S
  · let q : Fin 17 → ℕ := fun n => (supportedIndices S).sup id + 1 + n.val
    have pre n : f (q n,s) = (l,j) := by
      have h := hs (shuffle (Equiv.swap i (q n)))
        (fix_swap S hi (huge_index S n.val)) (i,s)
      have hli : l≠i := fun he => hi (he ▸ hl)
      have hlq : l≠q n := fun he => have hx : q n ∈ supportedIndices S := he ▸ hl; huge_index S n.val hx
      simpa [e,Equiv.swap_apply_of_ne_of_ne hli hlq] using h
    let emb : Fin 17 ↪ {a : A // f a = (l,j)} :=
      ⟨fun n => ⟨(q n,s),pre n⟩,fun n m h => Fin.ext (by
        have hq := congrArg (fun a : {a : A // f a = (l,j)} => a.val.1) h
        change (supportedIndices S).sup id + 1 + n.val = (supportedIndices S).sup id + 1 + m.val at hq
        omega)⟩
    obtain ⟨k⟩ := hf (l,j)
    have absurd := Fintype.card_le_of_injective (emb.trans k) (emb.trans k).injective
    simp at absurd
  · by_contra hli
    let q := (supportedIndices S).sup id + 1 + i + l + 1
    have hq : q ∉ supportedIndices S := by
      intro h
      have h' := Finset.le_sup (f := id) h
      change q ≤ (supportedIndices S).sup id at h'
      dsimp [q] at h'; omega
    have hiq : i≠q := by dsimp [q]; omega
    have hlq : l≠q := by dsimp [q]; omega
    have hc := hs (shuffle (Equiv.swap l q)) (fix_swap S hl hq) (i,s)
    have eq : f (i,s) = (q,j) := by
      simpa [e,Equiv.swap_apply_of_ne_of_ne (Ne.symm hli) hiq] using hc
    exact hlq (congrArg Prod.fst (e.symm.trans eq))

theorem positive_weight : ∀ r : Fin 6, 0 < weight r := by decide
def firstItem (r : Fin 6) : Fin (weight r) := ⟨0,positive_weight r⟩

theorem no_supported_bounded (f : A → B) (S : Finset Atom)
    (hs : Supports S f) : ¬ AtMost 16 f := by
  intro hf
  let i := (supportedIndices S).sup id + 1
  have hi : i ∉ supportedIndices S := by simpa [i] using huge_index S 0
  let d : Fin 6 → Fin 2 := fun r => (f (i,⟨r,firstItem r⟩)).2
  obtain ⟨j,hj⟩ := no_two_bins d
  have pre : ∀ x : {s : Item // d s.1 = j}, f (i,x.val) = (i,j) := by
    rintro ⟨⟨r,t⟩,hx⟩
    apply Prod.ext
    · exact local_output hs hf hi ⟨r,t⟩
    · exact (congrArg Prod.snd (const_on_item hs hi r t (firstItem r))).trans hx
  let e : {s : Item // d s.1 = j} ↪ {a : A // f a = (i,j)} :=
    ⟨fun s => ⟨(i,s.val),pre s⟩,fun s t h => Subtype.ext (congrArg (fun a : {a : A // f a = (i,j)} => a.val.2) h)⟩
  obtain ⟨k⟩ := hf (i,j)
  have hn := Fintype.card_le_of_injective (e.trans k) (e.trans k).injective
  simp only [Fintype.card_fin] at hn
  omega

def twice (a : Fin 2 × A) : Fin 2 × B :=
  ((doubleBin a.1 a.2.2.1).1,(a.2.1,(doubleBin a.1 a.2.2.1).2))

theorem twice_equivariant (g : Move) (a : Fin 2 × A) :
    twice (a.1,g.onA a.2) = ((twice a).1,g.onB (twice a).2) := by
  rcases a with ⟨e,i,r,t⟩
  rfl

/-- An actual bijection of each doubled fibre to its finite bin. -/
def doubleFiberEquiv (y : Fin 2 × B) :
    {a : Fin 2 × A // twice a = y} ≃ {s : Fin 2 × Item // doubleBin s.1 s.2.1 = (y.1,y.2.2)} where
  toFun a := ⟨(a.val.1,a.val.2.2),by
    apply Prod.ext
    · exact congrArg (fun x : Fin 2 × B => x.1) a.property
    · exact congrArg (fun x : Fin 2 × B => x.2.2) a.property⟩
  invFun s := ⟨(s.val.1,y.2.1,s.val.2),by
    apply Prod.ext
    · exact congrArg (fun x : Fin 2 × Fin 2 => x.1) s.property
    · apply Prod.ext
      · rfl
      · exact congrArg (fun x : Fin 2 × Fin 2 => x.2) s.property⟩
  left_inv a := by
    apply Subtype.ext
    change (a.val.1,y.2.1,a.val.2.2) = a.val
    apply Prod.ext
    · rfl
    · exact Prod.ext (congrArg (fun x : Fin 2 × B => x.2.1) a.property).symm rfl
  right_inv s := by rfl

theorem twice_exactly16 : Exactly 16 twice := fun y =>
  ⟨(doubleFiberEquiv y).trans (Fintype.equivFinOfCardEq (doubled_bins (y.1,y.2.2)))⟩

def near (a : A) : B := (a.1,nearBin a.2.1)
theorem near_equivariant (g : Move) (a : A) :
    near (g.onA a) = g.onB (near a) := rfl

def nearFiberEquiv (y : B) :
    {a : A // near a = y} ≃ {s : Item // nearBin s.1 = y.2} where
  toFun a := ⟨a.val.2,congrArg Prod.snd a.property⟩
  invFun s := ⟨(y.1,s.val),Prod.ext rfl s.property⟩
  left_inv a := by exact Subtype.ext (Prod.ext (congrArg Prod.fst a.property).symm rfl)
  right_inv s := rfl

theorem near_atMost17 : AtMost 17 near := by
  intro y
  let emb : Fin (Fintype.card {s : Item // nearBin s.1 = y.2}) ↪ Fin 17 :=
    ⟨fun a => ⟨a.val, Nat.lt_of_lt_of_le a.isLt (near_bins y.2)⟩,fun _ _ e => Fin.ext (congrArg (fun n : Fin 17 => n.val) e)⟩
  exact ⟨((nearFiberEquiv y).trans (Fintype.equivFin _)).toEmbedding.trans emb⟩

#print axioms no_supported_bounded
#print axioms twice_exactly16
#print axioms near_atMost17

end FiniteDivision
