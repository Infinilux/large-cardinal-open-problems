import IrreducibleCube
import Mathlib.SetTheory.Cardinal.Continuum
import Mathlib.SetTheory.Ordinal.Basic

namespace CubeGames
open Set Function Cardinal
open scoped Topology Cardinal
noncomputable section

universe u v
variable {X : Type u} {I J : Type v} [TopologicalSpace X]
variable [LinearOrder J]

/-- A Seeker's full adaptive strategy, normalized to depend on the earlier
binary answers. Earlier open queries are determined by these answers. -/
def Strategy (X J : Type*) [TopologicalSpace X] [LT J] :=
  ∀ j : J, ({i : J // i<j} → Bool) → {U : Set X // IsOpen U}

def outcome (σ : Strategy X J) (h : J→Bool) : Set X :=
  {x | ∀ j, x∈(if h j then (σ j (fun i => h i.1) : Set X)
                        else (σ j (fun i => h i.1) : Set X)ᶜ)}

def WinsMembership (σ : Strategy X J) (Y : Set X) : Prop :=
  ∀ h, outcome σ h ⊆ Y ∨ outcome σ h ⊆ Yᶜ

def WinsSeparation (σ : Strategy X J) : Prop :=
  ∀ h, (outcome σ h).Subsingleton

structure Stage (X I : Type*) where
  carrier : Set X
  locks : Finset I
  values : I→Bool
  answer : Bool

def Good (q : X→(I→Bool)) (σ : Strategy X J) (j : J)
    (prev : {i : J // i<j}→Stage X I) (s : Stage X I) : Prop :=
  IsClosed s.carrier ∧ s.carrier.Nonempty ∧
  (∀ i,s.carrier⊆(prev i).carrier) ∧
  s.carrier ⊆ (if s.answer then (σ j (fun i => (prev i).answer) : Set X)
                       else (σ j (fun i => (prev i).answer) : Set X)ᶜ) ∧
  q '' s.carrier = (q '' (⋂ i,(prev i).carrier)) ∩ cylinder s.locks s.values

variable [CompactSpace X]

lemma nonempty_chain {T : Type*} [LinearOrder T] [Nonempty X]
    {K : T→Set X} (hc : ∀ t, IsClosed (K t)) (hn : ∀ t, (K t).Nonempty)
    (ha : Antitone K) : (⋂ t,K t).Nonempty := by
  by_cases hT : Nonempty T
  · have : Nonempty T := hT
    apply IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    · intro a b
      exact ⟨max a b,ha (le_max_left a b),ha (le_max_right a b)⟩
    · exact hn
    · exact fun t => (hc t).isCompact
    · exact hc
  · exact ⟨Classical.choice inferInstance,mem_iInter.2 fun t => (hT ⟨t⟩).elim⟩

lemma good_exists [Nonempty X] {q : X→(I→Bool)} (hq : Continuous q)
    (σ : Strategy X J) (j : J) (prev : {i : J // i<j}→Stage X I)
    (hc : ∀ i, IsClosed (prev i).carrier)
    (hn : ∀ i,(prev i).carrier.Nonempty)
    (ha : Antitone fun i => (prev i).carrier) :
    ∃ s,Good q σ j prev s := by
  have hK := isClosed_iInter hc
  have hKn := nonempty_chain hc hn ha
  obtain ⟨V,F,z,b,hV,hVn,hVs,hVu,hVe⟩ := one_query hq hK hKn
    (σ j (fun i => (prev i).answer)).2
  exact ⟨⟨V,F,z,b⟩,hV,hVn,fun i => hVs.trans (iInter_subset _ i),hVu,hVe⟩

def chooseStage (q : X→(I→Bool)) (σ : Strategy X J) (j : J)
    (p : {i : J // i<j}→Stage X I) : Stage X I := by
  classical
  exact if h : ∃ s, Good q σ j p s then h.choose else ⟨∅,∅,fun _=>false,false⟩

omit [CompactSpace X] in
lemma chooseStage_good {q : X→(I→Bool)} {σ : Strategy X J} {j : J}
    {p : {i : J // i<j}→Stage X I} (h : ∃ s, Good q σ j p s) :
    Good q σ j p (chooseStage q σ j p) := by
  classical
  unfold chooseStage
  rw [dite_eq_left h]
  exact h.choose_spec

variable [WellFoundedLT J]

def run (q : X→(I→Bool)) (σ : Strategy X J) : J → Stage X I :=
  wellFounded_lt.fix (fun j p => chooseStage q σ j (fun i => p i.1 i.2))

omit [CompactSpace X] in
lemma run_eq (q : X→(I→Bool)) (σ : Strategy X J) (j : J) :
    run q σ j = chooseStage q σ j (fun i => run q σ i.1) := by
  unfold run
  rw [WellFounded.fix_eq]

lemma run_good [Nonempty X] {q : X→(I→Bool)} (hq : Continuous q)
    (σ : Strategy X J) (j : J) :
    Good q σ j (fun i=>run q σ i.1) (run q σ j) := by
  refine wellFounded_lt.induction (C:=fun j => Good q σ j (fun i => run q σ i.1) (run q σ j)) j ?_
  intro j IH
  have hc : ∀ i : {i : J // i<j}, IsClosed (run q σ i.1).carrier :=
    fun i => (IH i.1 i.2).1
  have hn : ∀ i : {i : J // i<j}, (run q σ i.1).carrier.Nonempty :=
    fun i => (IH i.1 i.2).2.1
  have ha : Antitone (fun i : {i : J // i<j} => (run q σ i.1).carrier) := by
    intro a b hab
    rcases lt_or_eq_of_le hab with hlt | he
    · exact (IH b.1 b.2).2.2.1 ⟨a.1,hlt⟩
    · rw [he]
  have h := chooseStage_good (good_exists hq σ j _ hc hn ha)
  rw [← run_eq] at h
  exact h

lemma run_antitone [Nonempty X] {q : X→(I→Bool)} (hq : Continuous q)
    (σ : Strategy X J) : Antitone (fun j => (run q σ j).carrier) := by
  intro i j hij
  rcases lt_or_eq_of_le hij with hlt | he
  · exact (run_good hq σ j).2.2.1 ⟨i,hlt⟩
  · rw [he]

lemma terminal_nonempty [Nonempty X] {q : X→(I→Bool)} (hq : Continuous q)
    (σ : Strategy X J) : (⋂ j,(run q σ j).carrier).Nonempty :=
  nonempty_chain (fun j => (run_good hq σ j).1)
    (fun j => (run_good hq σ j).2.1) (run_antitone hq σ)

lemma terminal_outcome [Nonempty X] {q : X→(I→Bool)} (hq : Continuous q)
    (σ : Strategy X J) :
    (⋂ j,(run q σ j).carrier) ⊆ outcome σ (fun j => (run q σ j).answer) := by
  intro x hx j
  exact (run_good hq σ j).2.2.2.1 (mem_iInter.1 hx j)

/-- The terminal image includes every point satisfying the finite
commitments made throughout the transfinite adaptive play. -/
lemma terminal_image_of_locks [Nonempty X] {q : X→(I→Bool)} (hq : Continuous q)
    (hsur : Surjective q) (σ : Strategy X J) {z : I→Bool}
    (hz : ∀ j, z∈cylinder (run q σ j).locks (run q σ j).values) :
    z∈q '' (⋂ j,(run q σ j).carrier) := by
  rw [image_iInter_chain hq (fun j => (run_good hq σ j).1)
    (run_antitone hq σ) hsur]
  apply mem_iInter.2
  intro j
  refine wellFounded_lt.induction (C:=fun j => z∈q '' (run q σ j).carrier) j ?_
  intro j IH
  rw [(run_good hq σ j).2.2.2.2]
  refine ⟨?_,hz j⟩
  rw [image_iInter_chain (D:=fun i : {a : J // a<j} => (run q σ i.1).carrier) hq
    (fun i => (run_good hq σ i.1).1)
    (fun a b hab => run_antitone hq σ hab) hsur]
  exact mem_iInter.2 fun i => IH i.1 i.2

omit [LinearOrder J] [WellFoundedLT J] in
/-- Less than a continuum of stages cannot fix all continuum coordinates,
even when the continuum is singular. -/
lemma unlocked (F : J→Finset I) (hI : #I=𝔠) (hJ : #J<𝔠) :
    ∃ i : I, ∀ j,i∉F j := by
  classical
  have hcard : #(⋃ j,(F j : Set I)) < 𝔠 := by
    apply (mk_iUnion_le fun j => (F j : Set I)).trans_lt
    have hsmall : (⨆ j, #(F j : Set I)) ≤ ℵ₀ :=
      ciSup_le' (fun j => mk_le_aleph0)
    apply (mul_le_mul' le_rfl hsmall).trans_lt
    let m := max (#J) ℵ₀
    have hm : m < 𝔠 := max_lt_iff.2 ⟨hJ,aleph0_lt_continuum⟩
    have hml : ℵ₀ ≤ m := le_max_right _ _
    calc
      #J*ℵ₀ ≤ m*m := mul_le_mul' (le_max_left _ _) hml
      _ = m := mul_eq_self hml
      _ < 𝔠 := hm
  by_contra h
  push Not at h
  have he : (⋃ j,(F j : Set I))=Set.univ := by
    ext i
    simp only [mem_iUnion,mem_univ,Finset.mem_coe]
    exact iff_true_intro (h i)
  rw [he,mk_univ,hI] at hcard
  exact hcard.false

end
end CubeGames
