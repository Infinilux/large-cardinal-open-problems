import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Fin
import Mathlib.Logic.Equiv.Basic
import Mathlib.Data.Set.Basic

/-! The external Cohen-generic and finite-support argument. Conditions are
the actual finite partial binary matrices. The standard forcing truth
and symmetry theorems supply SupportedNameView for a real symmetric
name; no nonresolvability hypothesis is used in the proof. -/
namespace BasicCohenMA
open Set Function

abbrev Entry := ℕ × ℕ × Bool

def Consistent (p : Finset Entry) : Prop :=
  ∀ a∈p, ∀ b∈p, a.1=b.1 → a.2.1=b.2.1 → a.2.2=b.2.2

abbrev Condition := {p : Finset Entry // Consistent p}

def support (p : Condition) : Finset ℕ := p.val.image Prod.fst
def levels (p : Condition) : Finset ℕ := p.val.image (fun a => a.2.1)

def Fits (G : ℕ → ℕ → Bool) (p : Condition) : Prop :=
  ∀ a∈p.val, G a.1 a.2.1=a.2.2

def MovesEntry (π : Equiv.Perm ℕ) : Entry ↪ Entry :=
  ⟨fun a => (π a.1, a.2),fun a b h => by
    change (π a.1,a.2) = (π b.1,b.2) at h
    apply Prod.ext
    · exact π.injective (congrArg (fun a : Entry => a.1) h)
    · have hh := congrArg (fun a : Entry => a.2) h
      exact hh⟩

def move (π : Equiv.Perm ℕ) (p : Condition) : Condition :=
  ⟨p.val.map (MovesEntry π),by
    intro a ha b hb h1 h2
    obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp ha
    obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp hb
    exact p.property x hx y hy (π.injective h1) h2⟩

def Prefix (G : ℕ → ℕ → Bool) (j : ℕ) {n : ℕ} (s : Fin n → Bool) : Prop :=
  ∀ k : Fin n, G j k=s k

def PrefixDemand {n : ℕ} (s : Fin n → Bool) (E : Finset ℕ) (p : Condition) : Prop :=
  ∃ j∉E, ∀ k : Fin n, (j,k.val,s k) ∈ p.val

def DistinctDemand (i j : ℕ) (p : Condition) : Prop :=
  ∃ k, (i,k,false) ∈ p.val ∧ (j,k,true) ∈ p.val

/-- Each ground-model dense test has a strengthening of every condition. -/
theorem prefix_dense {n : ℕ} (s : Fin n → Bool) (E : Finset ℕ) (p : Condition) :
    ∃ q : Condition, p.val ⊆ q.val ∧ PrefixDemand s E q := by
  let j := (support p ∪ E).sup id + 1
  have fresh : j ∉ support p ∪ E := by
    intro h
    have h' := Finset.le_sup (f := id) h
    change j ≤ (support p ∪ E).sup id at h'
    dsimp [j] at h'
    omega
  let row := Finset.univ.image (fun k : Fin n => (j,k.val,s k))
  have rowc : Consistent row := by
    intro a ha b hb h1 h2
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp hb
    exact congrArg s (Fin.ext h2)
  have cross (a b : Entry) (ha : a∈p.val) (hb : b∈row) (h1 : a.1=b.1) : False := by
    obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hb
    exact fresh (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨a,ha,h1⟩))
  let q : Condition := ⟨p.val ∪ row,by
    intro a ha b hb h1 h2
    rcases Finset.mem_union.mp ha with ha|ha <;> rcases Finset.mem_union.mp hb with hb|hb
    · exact p.property a ha b hb h1 h2
    · exact (cross a b ha hb h1).elim
    · exact (cross b a hb ha h1.symm).elim
    · exact rowc a ha b hb h1 h2⟩
  exact ⟨q,Finset.subset_union_left,⟨j,fun h => fresh (Finset.mem_union_right _ h),
    fun k => Finset.mem_union_right _ (Finset.mem_image.mpr ⟨k,Finset.mem_univ k,rfl⟩)⟩⟩

theorem distinct_dense (i j : ℕ) (hne : i≠j) (p : Condition) :
    ∃ q : Condition, p.val ⊆ q.val ∧ DistinctDemand i j q := by
  let k := (levels p).sup id + 1
  have fresh : k ∉ levels p := by
    intro h
    have le := Finset.le_sup (f := id) h
    change k ≤ (levels p).sup id at le
    dsimp [k] at le; omega
  let row : Finset Entry := {(i,k,false),(j,k,true)}
  have rowc : Consistent row := by
    intro a ha b hb h1 h2
    simp only [row,Finset.mem_insert,Finset.mem_singleton] at ha hb
    rcases ha with rfl|rfl <;> rcases hb with rfl|rfl
    · rfl
    · exact (hne h1).elim
    · exact (hne h1.symm).elim
    · rfl
  have cross (a b : Entry) (ha : a ∈ p.val) (hb : b ∈ row) (h2 : a.2.1=b.2.1) : False := by
    have bk : b.2.1=k := by
      simp only [row,Finset.mem_insert,Finset.mem_singleton] at hb
      rcases hb with rfl|rfl <;> rfl
    exact fresh (Finset.mem_image.mpr ⟨a,ha,h2.trans bk⟩)
  let q : Condition := ⟨p.val ∪ row,by
    intro a ha b hb h1 h2
    rcases Finset.mem_union.mp ha with ha|ha <;> rcases Finset.mem_union.mp hb with hb|hb
    · exact p.property a ha b hb h1 h2
    · exact (cross a b ha hb h2).elim
    · exact (cross b a hb ha h2.symm).elim
    · exact rowc a ha b hb h1 h2⟩
  exact ⟨q,Finset.subset_union_left,k,Finset.mem_union_right _ (by simp [row]),
    Finset.mem_union_right _ (by simp [row])⟩

/-- Exactly the two explicit families of ground dense tests, not the
impossible assertion of genericity over the entire extension. All their
parameters are finite, hence in the ground. -/
structure MeetsTests (G : ℕ → ℕ → Bool) : Prop where
  prefixes : ∀ n (s : Fin n → Bool) E, ∃ p, Fits G p ∧ PrefixDemand s E p
  distincts : ∀ i j, i≠j → ∃ p, Fits G p ∧ DistinctDemand i j p

theorem MeetsTests.freshPrefix {G : ℕ → ℕ → Bool} (h : MeetsTests G)
    {n : ℕ} (s : Fin n → Bool) (E : Finset ℕ) : ∃ j∉E, Prefix G j s := by
  obtain ⟨p,hp,j,hj,hrow⟩ := h.prefixes n s E
  exact ⟨j,hj,fun k => hp _ (hrow k)⟩

theorem MeetsTests.injective {G : ℕ → ℕ → Bool} (h : MeetsTests G) : Injective G := by
  intro i j eq
  by_contra ne
  obtain ⟨p,hp,k,hi,hj⟩ := h.distincts i j ne
  have hi' : G i k=false := hp _ hi
  have hj' : G j k=true := hp _ hj
  rw [eq,hj'] at hi'
  contradiction

def DenseSplit (G : ℕ → ℕ → Bool) (B : Set ℕ) : Prop :=
  ∀ n (s : Fin n → Bool), (∃ i∈B, Prefix G i s) ∧ (∃ j∉B, Prefix G j s)

/-- Extend any finite word to exclude any finite family of rows. -/
theorem exclude_rows (G : ℕ → ℕ → Bool) {n : ℕ} (s : Fin n → Bool) (E : Finset ℕ) :
    ∃ m, ∃ t : Fin m → Bool, (∀ j, Prefix G j t → Prefix G j s) ∧
      ∀ j∈E, ¬ Prefix G j t := by
  let m := n + E.sup id + 1
  let t : Fin m → Bool := fun k =>
    if h : k.val<n then s ⟨k.val,h⟩ else !(G (k.val-n) k.val)
  refine ⟨m,t,fun j hj k => ?_,fun j hj h => ?_⟩
  · have lt : k.val < m := by dsimp [m]; omega
    have eq := hj ⟨k.val,lt⟩
    simpa [t,k.isLt] using eq
  · have le := Finset.le_sup (f := id) hj
    change j≤ E.sup id at le
    let k : Fin m := ⟨n+j,by dsimp [m]; omega⟩
    have hkn : ¬ k.val<n := by dsimp [k]; omega
    have eq := h k
    have sub : k.val-n=j := by dsimp [k]; omega
    simp only [t,dite_eq_right hkn,sub] at eq
    cases he : G j k.val <;> simp_all

/-- The actual membership truth values for one finitely supported
symmetric name. The equivalence is the forcing truth lemma; equivariance
is the standard forcing symmetry lemma, with support of the name. -/
structure SupportedNameView (G : ℕ → ℕ → Bool) (B : Set ℕ) where
  supp : Finset ℕ
  forceMem : Condition → ℕ → Prop
  read : ∀ i, i∈B ↔ ∃ p, Fits G p ∧ forceMem p i
  equivariant : ∀ (π : Equiv.Perm ℕ), (∀ i∈supp,π i=i) →
    ∀ p i, forceMem p i → forceMem (move π p) (π i)

theorem support_no_denseSplit {G : ℕ → ℕ → Bool} {B : Set ℕ}
    (h : SupportedNameView G B) : ¬ DenseSplit G B := by
  intro split
  obtain ⟨n,s,_,avoid⟩ := exclude_rows G (fun k : Fin 0 => Fin.elim0 k) h.supp
  obtain ⟨i,hi,his⟩ := (split n s).1
  have hiE : i∉h.supp := fun he => avoid i he his
  obtain ⟨p,hp,hpi⟩ := (h.read i).mp hi
  let m := (levels p).sup id + 1
  let u : Fin m → Bool := fun k => G i k
  let K : Finset ℕ := h.supp ∪ support p ∪ {i}
  obtain ⟨m',u',extendPrefix,avoids⟩ := exclude_rows G u K
  obtain ⟨j,hj,hju'⟩ := (split m' u').2
  have hjK : j∉K := fun hh => avoids j hh hju'
  have hjE : j∉h.supp := fun hh => hjK (Finset.mem_union_left _ (Finset.mem_union_left _ hh))
  have hjp : j∉support p := fun hh => hjK (Finset.mem_union_left _ (Finset.mem_union_right _ hh))
  have hji : j≠i := fun hh => hjK (Finset.mem_union_right _ (Finset.mem_singleton.mpr hh))
  let π := Equiv.swap i j
  have hfix : ∀ k∈h.supp, π k=k := fun k hk =>
    Equiv.swap_apply_of_ne_of_ne
      (fun e => hiE (e ▸ hk)) (fun e => hjE (e ▸ hk))
  have forceJ : h.forceMem (move π p) j := by
    simpa only [π,Equiv.swap_apply_left] using h.equivariant π hfix p i hpi
  have fitJ : Fits G (move π p) := by
    intro a ha
    obtain ⟨b,hb,rfl⟩ := Finset.mem_map.mp ha
    have bne : b.1≠j := fun eq => hjp (Finset.mem_image.mpr ⟨b,hb,eq⟩)
    by_cases bei : b.1=i
    · have lev : b.2.1∈levels p := Finset.mem_image.mpr ⟨b,hb,rfl⟩
      have le := Finset.le_sup (f := id) lev
      change b.2.1 ≤ (levels p).sup id at le
      have lt : b.2.1<m := by dsimp [m]; omega
      have hjpre := extendPrefix j hju' ⟨b.2.1,lt⟩
      change G (π b.1) b.2.1=b.2.2
      rw [bei,show π i=j from Equiv.swap_apply_left i j]
      have hh := hp b hb
      rw [bei] at hh
      exact hjpre.trans hh
    · change G (π b.1) b.2.1=b.2.2
      rw [show π b.1=b.1 from Equiv.swap_apply_of_ne_of_ne bei bne]
      exact hp b hb
  exact hj ((h.read j).mpr ⟨move π p,fitJ,forceJ⟩)

#print axioms prefix_dense
#print axioms distinct_dense
#print axioms support_no_denseSplit

end BasicCohenMA
