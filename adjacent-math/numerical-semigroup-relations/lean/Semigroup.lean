import Std

namespace TangentCone

/-- Positive generators, indexed with their smallest generator at 0.
The numerical hypothesis is stated as cofiniteness of the generated monoid. -/
structure Generators (e : Nat) where
  g : Fin (e+1) → Nat
  maxGen : Nat
  min_pos : 0 < g 0
  min_le : ∀ i, g 0≤g i
  strict : ∀ i,i≠0 → g 0<g i
  max_ge : ∀ i,g i≤maxGen

abbrev Word (e : Nat) := List (Fin (e+1))

namespace Generators
variable {e : Nat} (S : Generators e)
def m := S.g 0

def weight : Word e → Nat
  | [] => 0
  | i::w => S.g i+weight w

def deficit : Word e → Nat
  | [] => 0
  | i::w => (S.g i-S.m)+deficit w

def Representable (s : Nat) : Prop := ∃ w : Word e,S.weight w=s

def Numerical : Prop := ∃ N,∀ s,N≤s → S.Representable s

theorem weight_append (u v : Word e) : S.weight (u++v)=S.weight u+S.weight v := by
  induction u with
  | nil => simp [weight]
  | cons i u ih => simp [weight,ih,Nat.add_assoc]

theorem deficit_append (u v : Word e) : S.deficit (u++v)=S.deficit u+S.deficit v := by
  induction u with
  | nil => simp [deficit]
  | cons i u ih => simp [deficit,ih,Nat.add_assoc]

theorem weight_eq (w : Word e) : S.weight w=S.m*w.length+S.deficit w := by
  induction w with
  | nil => simp [weight,deficit]
  | cons i w ih =>
    have hi := S.min_le i
    change S.m≤S.g i at hi
    simp only [weight,deficit,List.length_cons,ih,Nat.mul_succ]
    omega

theorem weight_lower (w : Word e) : S.m*w.length≤S.weight w := by
  rw [S.weight_eq]; omega

theorem weight_upper (w : Word e) : S.weight w≤S.maxGen*w.length := by
  induction w with
  | nil => simp [weight]
  | cons i w ih =>
    have hi := S.max_ge i
    simp only [weight,List.length_cons,Nat.mul_succ]; omega

theorem length_le_weight (w : Word e) : w.length≤S.weight w := by
  have hh := Nat.mul_le_mul_right w.length S.min_pos
  change 1*w.length≤S.m*w.length at hh
  simp only [Nat.one_mul] at hh
  exact Nat.le_trans hh (S.weight_lower w)

theorem weight_zeros (k : Nat) : S.weight (List.replicate k 0)=S.m*k := by
  induction k with
  | zero => simp [weight]
  | succ k ih => simp [List.replicate_succ,weight,ih,Nat.mul_succ,m,Nat.add_comm]

theorem rep_zero : S.Representable 0 := ⟨[],rfl⟩
theorem rep_add {s t : Nat} (hs : S.Representable s) (ht : S.Representable t) :
    S.Representable (s+t) := by
  obtain ⟨u,rfl⟩ := hs
  obtain ⟨v,rfl⟩ := ht
  exact ⟨u++v,S.weight_append u v⟩

/-- Actual exhaustive finite enumeration of ordered factorizations; their
lengths are exactly the lengths of the commutative monomial factorizations. -/
def words (e : Nat) : Nat → List (Word e)
  | 0 => [[]]
  | k+1 => [] :: (List.finRange (e+1)).flatMap fun i => (words e k).map (List.cons i)

theorem mem_words (e k : Nat) (w : Word e) : w ∈ words e k ↔ w.length≤k := by
  induction k generalizing w with
  | zero => cases w <;> simp [words]
  | succ k ih =>
    constructor
    · simp only [words,List.mem_cons,List.mem_flatMap,List.mem_finRange,true_and,List.mem_map]
      rintro (rfl | ⟨i,v,hv,rfl⟩)
      · simp
      · have := (ih v).mp hv; simp; omega
    · cases w with
      | nil => simp [words]
      | cons i w =>
        intro h
        refine List.mem_cons.mpr (.inr (List.mem_flatMap.mpr ⟨i,List.mem_finRange _,List.mem_map.mpr
          ⟨w,(ih w).mpr (by simp at h; omega),rfl⟩⟩))

def factorizations (s : Nat) : List (Word e) :=
  (words e s).filter fun w => decide (S.weight w=s)

theorem mem_factorizations (s : Nat) (w : Word e) :
    w∈S.factorizations s ↔ S.weight w=s := by
  simp only [factorizations,List.mem_filter,mem_words,decide_eq_true_eq]
  exact ⟨And.right,fun h => ⟨h ▸ S.length_le_weight w,h⟩⟩

def ord (s : Nat) : Nat := ((S.factorizations s).map List.length).max?.getD 0

theorem ord_upper {s : Nat} (w : Word e) (hw : S.weight w=s) : w.length≤S.ord s := by
  unfold ord
  generalize h : ((S.factorizations s).map List.length).max?=v
  have hm : w.length ∈ (S.factorizations s).map List.length :=
    List.mem_map.mpr ⟨w,(S.mem_factorizations _ _).mpr hw,rfl⟩
  cases v with
  | none => rw [List.max?_eq_none_iff.mp h] at hm; simp at hm
  | some n => exact (List.max?_eq_some_iff.mp h).2 _ hm

theorem ord_witness {s : Nat} (hs : S.Representable s) :
    ∃ w,S.weight w=s ∧ w.length=S.ord s := by
  obtain ⟨w,hw⟩ := hs
  have hm : w.length∈(S.factorizations s).map List.length :=
    List.mem_map.mpr ⟨w,(S.mem_factorizations _ _).mpr hw,rfl⟩
  unfold ord
  generalize h : ((S.factorizations s).map List.length).max?=v
  cases v with
  | none => rw [List.max?_eq_none_iff.mp h] at hm; simp at hm
  | some n =>
    obtain ⟨u,hu,he⟩ := List.mem_map.mp (List.max?_eq_some_iff.mp h).1
    exact ⟨u,(S.mem_factorizations _ _).mp hu,he⟩

theorem ord_le {s : Nat} (hs : S.Representable s) : S.m*S.ord s≤s := by
  obtain ⟨w,hw,he⟩ := S.ord_witness hs
  rw [← he,← hw]; exact S.weight_lower w

theorem ord_add {s t : Nat} (hs : S.Representable s) (ht : S.Representable t) :
    S.ord s+S.ord t≤S.ord (s+t) := by
  obtain ⟨u,hu,heu⟩ := S.ord_witness hs
  obtain ⟨v,hv,hev⟩ := S.ord_witness ht
  have he := S.ord_upper (u++v) (by rw [S.weight_append,hu,hv])
  simpa [heu,hev] using he

theorem ord_generator_add {s : Nat} (hs : S.Representable s) (i : Fin (e+1)) :
    S.ord s+1≤S.ord (s+S.g i) := by
  obtain ⟨u,hu,heu⟩ := S.ord_witness hs
  have h := S.ord_upper (u++[i]) (by rw [S.weight_append,hu])
  simpa [heu,weight] using h

theorem rep_gen (i : Fin (e+1)) : S.Representable (S.g i) := ⟨[i],by simp [weight]⟩

end Generators
end TangentCone
