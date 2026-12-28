import WAPCategorical
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Data.Finset.Sort

open FirstOrder FirstOrder.Language Set Function
open scoped FirstOrder Classical
namespace HiddenClique
noncomputable section

/-- Pigeonhole for an infinite subset colored by a finite type. -/
theorem infinite_fiber {C : Type} [Finite C] (S : Set ℕ) (hs : S.Infinite) (f : ℕ→C) :
    ∃ c, ({i∈S | f i=c} : Set ℕ).Infinite := by
  by_contra! h
  apply hs
  apply (Set.finite_iUnion h).subset
  intro i hi
  exact Set.mem_iUnion.mpr ⟨f i,hi,rfl⟩

/-- A recursive construction proves the infinite Ramsey theorem for
pairs with an arbitrary finite color set, including the monotone
subsequence of original indices. -/
theorem pair_ramsey {C : Type} [Finite C] (f : ℕ→ℕ→C) :
    ∃ a : ℕ→ℕ, StrictMono a ∧ ∃ c, ∀ i j, i < j → f (a i) (a j)=c := by
  let State := {S : Set ℕ // S.Infinite}
  let pick (S : State) : ℕ := S.property.nonempty.some
  have hpick (S : State) : pick S∈S.val := S.property.nonempty.some_mem
  have htail (S : State) : ({i∈S.val | pick S < i} : Set ℕ).Infinite := by
    intro hf
    apply S.property
    have hfin : {i : ℕ | i≤pick S}.Finite := Set.finite_le_nat _
    exact (hf.union hfin).subset (fun i hi => if h : pick S < i then Or.inl ⟨hi,h⟩ else Or.inr (Nat.le_of_not_gt h))
  let chooseC (S : State) : C := (infinite_fiber _ (htail S) (f (pick S))).choose
  let next (S : State) : State := ⟨_,(infinite_fiber _ (htail S) (f (pick S))).choose_spec⟩
  have hn (S : State) (i : ℕ) (hi : i∈(next S).val) : i∈S.val ∧ pick S < i ∧ f (pick S) i=chooseC S := by
    exact ⟨hi.1.1,hi.1.2,hi.2⟩
  let s : ℕ→State := Nat.rec ⟨Set.univ,Set.infinite_univ⟩ (fun _ S => next S)
  let b (n : ℕ) := pick (s n)
  let c (n : ℕ) := chooseC (s n)
  have hmono {i j : ℕ} (h : i≤j) : (s j).val⊆(s i).val := by
    induction h with
    | refl => exact Subset.rfl
    | step _ ih => exact fun x hx => ih (hn (s _) x hx).1
  have hpair (i j : ℕ) (h : i < j) : b i < b j ∧ f (b i) (b j)=c i := by
    have hj := hmono (Nat.succ_le_of_lt h) (hpick (s j))
    exact ⟨(hn (s i) _ hj).2.1,(hn (s i) _ hj).2.2⟩
  obtain ⟨d,hd⟩ := infinite_fiber Set.univ Set.infinite_univ c
  let Q : Set ℕ := {i∈(Set.univ : Set ℕ) | c i=d}
  have hQ : Q.Infinite := hd
  have hgt (n : ℕ) : ∃ i∈Q, n < i := by
    by_contra! hn
    exact hQ ((Set.finite_le_nat n).subset (fun i hi => hn i hi))
  let q : ℕ→Q := Nat.rec ⟨hQ.nonempty.some,hQ.nonempty.some_mem⟩ (fun _ i => ⟨(hgt i.val).choose,(hgt i.val).choose_spec.1⟩)
  have hqs : StrictMono (fun n => (q n).val) := strictMono_nat_of_lt_succ (fun n => (hgt (q n).val).choose_spec.2)
  refine ⟨fun n => b (q n).val,fun i j hij => (hpair _ _ (hqs hij)).1,d,?_⟩
  intro i j hij
  exact (hpair _ _ (hqs hij)).2.trans (q i).property.2

/-- Tuple codes record the complete equality matrix and every finite
visible or hidden test. Repeated entries are explicitly allowed. -/
abbrev TupleCode (n : ℕ) := ((Fin n×Fin n)→Bool) × Pattern n

def tupleCode {n : ℕ} (v : Fin n→ℕ) : TupleCode n := (fun p => decide (v p.1=v p.2),pattern v)

theorem tuple_eq_iff {n : ℕ} {a b : Fin n→ℕ} (h : tupleCode a=tupleCode b) (i j : Fin n) :
    a i=a j ↔ b i=b j := by
  have he := congrFun (congrArg Prod.fst h) (i,j)
  simpa [tupleCode] using Bool.eq_iff_iff.mp he

/-- Matching arbitrary tuple codes yields a permutation of labels
preserving the complete expanded diagram on the tuple support. -/
theorem tuple_pres {n : ℕ} (a b : Fin n→ℕ) (hp : tupleCode a=tupleCode b) :
    ∃ f : Equiv.Perm ℕ, (∀ i, f (a i)=b i) ∧ Pres H H f (range a) := by
  let _ : Finite ↥(range a) := Set.finite_range a
  let j (x : ↥(range a)) := x.property.choose
  have hj (x : ↥(range a)) : a (j x)=x.val := x.property.choose_spec
  let k (x : ↥(range a)) := b (j x)
  have hk : Function.Injective k := by
    intro x y he
    apply Subtype.ext
    exact (hj x).symm.trans (((tuple_eq_iff hp _ _).mpr he).trans (hj y))
  obtain ⟨f,hf'⟩ := Equiv.Perm.exists_extending_pair Subtype.val k Subtype.val_injective hk
  have hf (i : Fin n) : f (a i)=b i := by
    have he := hf' ⟨a i,mem_range_self i⟩
    exact he.trans ((tuple_eq_iff hp _ i).mp (hj ⟨a i,mem_range_self i⟩))
  have hpat : pattern a=pattern b := congrArg Prod.snd hp
  refine ⟨f,hf,⟨⟨?_,?_,?_,?_⟩,?_⟩⟩
  · rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
    rw [hf i,hf j]; simpa [testFormula,gF_real] using test_agree hpat (.inl (.inr (0,i,j)))
  · rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
    rw [hf i,hf j]; simpa [testFormula,sF_real] using test_agree hpat (.inl (.inr (1,i,j)))
  · rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
    rw [hf i,hf j]; simpa [testFormula,tF_real] using test_agree hpat (.inl (.inr (2,i,j)))
  · rintro _ ⟨i,rfl⟩
    rw [hf i]; simpa [testFormula,uF_real] using test_agree hpat (.inl (.inl i))
  · intro R hR
    have hfin := (Set.finite_range a).subset hR
    let D := hfin.toFinset
    let r := enumeration D
    have hrr : range r=R := (enumeration_range _).trans hfin.coe_toFinset
    have hcard : D.card=R.ncard := (Set.ncard_eq_toFinset_card _ hfin).symm
    by_cases hn : 3≤D.card
    · have hle : D.card≤n := by
        rw [hcard]
        exact (Set.ncard_le_ncard hR (Set.finite_range a)).trans (by rw [←Set.image_univ]; exact (Set.ncard_image_le (f:=a) Set.finite_univ).trans_eq (by simp))
      have hpre (i : Fin D.card) : ∃ j, a j=r i := hR (hrr ▸ mem_range_self i)
      choose s hs using hpre
      let k : Fin (n+1) := ⟨D.card,Nat.lt_succ_of_le hle⟩
      let r' := r.trans f.toEmbedding
      have ha : a ∘ s = (r : Fin D.card→ℕ) := funext hs
      have hb : b ∘ s = (r' : Fin D.card→ℕ) := funext (fun i => by change b (s i)=f (r i); rw [←hf (s i),hs i])
      have hh := test_agree hpat (.inr ⟨k,s⟩)
      change ((certF D.card true).relabel s).Realize a ↔ ((certF D.card true).relabel s).Realize b at hh
      rw [Formula.realize_relabel,Formula.realize_relabel,ha,hb,H_hidden_formula hn r,H_hidden_formula hn r'] at hh
      have hrf : range r'=f '' R := by rw [←hrr]; ext x; simp [r',range_comp]
      rwa [hrr,hrf] at hh
    · apply iff_of_false
      · intro h; exact hn (hcard ▸ (H_valid.support _ h).2.1)
      · intro h
        have hh := (H_valid.support _ h).2.1
        rw [Set.ncard_image_of_injective _ f.injective,←hcard] at hh
        exact hn hh

/-- For arbitrary tuples, equality and hidden test agreement also give
an actual first-order automorphism. -/
theorem tuple_auto {n : ℕ} (a b : Fin n→ℕ) (hp : tupleCode a=tupleCode b) :
    ∃ g : ℕ ≃[V] ℕ, ∀ i, g (a i)=b i := by
  obtain ⟨f,hf,hp'⟩ := tuple_pres a b hp
  let D := Finset.univ.image a
  have he : (↑D : Set ℕ)=range a := by ext x; simp [D]
  obtain ⟨g,hg,he'⟩ := PartialIso.homogeneous D f (he.symm ▸ hp')
  exact ⟨nativeEquiv H H g hg.toVisiblePres,fun i => (he' (a i) (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)).trans (hf i)⟩

/-- Ordered concatenation of two tuples. -/
def pairTuple {n : ℕ} (a b : Fin n→ℕ) : Fin (n+n)→ℕ := Sum.elim a b ∘ finSumFinEquiv.symm

theorem pairTuple_range {n : ℕ} (a b : Fin n→ℕ) : range (pairTuple a b)=range a∪range b := by
  rw [pairTuple,range_comp,Equiv.range_eq_univ,Set.image_univ]
  ext x; constructor
  · rintro ⟨i,rfl⟩; rcases i with i|i; exact Or.inl (mem_range_self i); exact Or.inr (mem_range_self i)
  · rintro (⟨i,rfl⟩|⟨i,rfl⟩); exact ⟨.inl i,rfl⟩; exact ⟨.inr i,rfl⟩

abbrev PairCode (n : ℕ) := TupleCode n × TupleCode n × TupleCode (n+n)
def pairCode {n : ℕ} (a b : Fin n→ℕ) : PairCode n := (tupleCode a,tupleCode b,tupleCode (pairTuple a b))

/-- A Ramsey-homogeneous sequence of pair codes has identical ordered
pair diagrams, and the cross equalities force a common fixed root. -/
structure HomogeneousSeq {n : ℕ} (a : ℕ→Fin n→ℕ) : Prop where
  uniform : ∀ i j k l, i < j → k < l → pairCode (a i) (a j)=pairCode (a k) (a l)

theorem HomogeneousSeq.single {n : ℕ} {a : ℕ→Fin n→ℕ} (h : HomogeneousSeq a) (i j : ℕ) : tupleCode (a i)=tupleCode (a j) :=
  congrArg Prod.fst (h.uniform i (i+1) j (j+1) (by omega) (by omega))

theorem HomogeneousSeq.cross {n : ℕ} {a : ℕ→Fin n→ℕ} (h : HomogeneousSeq a)
    (i j k l : ℕ) (hij : i < j) (hkl : k < l) (p q : Fin n) : a i p=a j q ↔ a k p=a l q := by
  have he := tuple_eq_iff (congrArg (fun c => c.2.2) (h.uniform i j k l hij hkl)) (finSumFinEquiv (.inl p)) (finSumFinEquiv (.inr q))
  simpa only [pairTuple,Function.comp_apply,Equiv.symm_apply_apply,Sum.elim_inl,Sum.elim_inr] using he

/-- Any cross-equality forces both positions to be fixed in every tuple,
not just in one pair. -/
theorem HomogeneousSeq.cross_fixed {n : ℕ} {a : ℕ→Fin n→ℕ} (h : HomogeneousSeq a)
    {i j : ℕ} (hij : i < j) {p q : Fin n} (he : a i p=a j q) :
    (∀ m, a m p=a i p) ∧ (∀ m, a m q=a i p) := by
  have hsingle : a j p=a j q := ((h.cross i j j (j+1) hij (by omega) p q).mp he).trans
    (((h.cross i j i (j+1) hij (by omega) p q).mp he).symm.trans he)
  have hpos (m : ℕ) : a m p=a m q := (tuple_eq_iff (h.single j m) p q).mp hsingle
  have hsame (k l : ℕ) (hkl : k < l) : a k p=a l p := ((h.cross i j k l hij hkl p q).mp he).trans (hpos l).symm
  have hall (m : ℕ) : a m p=a i p := by
    by_cases hi : m < i
    · exact hsame m i hi
    · by_cases hm : i < m
      · exact (hsame i m hm).symm
      · have heq : m=i := by omega
        rw [heq]
  exact ⟨hall,fun m => (hpos m).symm.trans (hall m)⟩

def root {n : ℕ} (a : ℕ→Fin n→ℕ) : Set ℕ := {x | ∃ p : Fin n, ∀ i, a i p=x}

theorem root_subset {n : ℕ} (a : ℕ→Fin n→ℕ) (i : ℕ) : root a⊆range (a i) := by
  rintro x ⟨p,hp⟩; exact ⟨p,hp i⟩

def petal {n : ℕ} (a : ℕ→Fin n→ℕ) (i : ℕ) : Set ℕ := range (a i) \ root a

theorem root_petal {n : ℕ} (a : ℕ→Fin n→ℕ) (i : ℕ) : root a∪petal a i=range (a i) := Set.union_sdiff_cancel (root_subset a i)

theorem petals_disjoint {n : ℕ} {a : ℕ→Fin n→ℕ} (h : HomogeneousSeq a) {i j : ℕ} (hne : i≠j) : Disjoint (petal a i) (petal a j) := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  obtain ⟨p,hp⟩ := hx.1; obtain ⟨q,hq⟩ := hy.1
  by_cases hij : i < j
  · exact hx.2 ⟨p,fun m => ((h.cross_fixed hij (hp.trans hq.symm)).1 m).trans hp⟩
  · have hji : j < i := by omega
    exact hy.2 ⟨q,fun m => ((h.cross_fixed hji (hq.trans hp.symm)).1 m).trans hq⟩

#print axioms pair_ramsey
#print axioms tuple_pres
#print axioms petals_disjoint
end
end HiddenClique
