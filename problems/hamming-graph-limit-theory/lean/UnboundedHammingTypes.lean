import UnboundedHammingClassification
import SimultaneousTypes
import Mathlib.Data.Finsupp.Encodable

/-! Countable complete types for simultaneous unbounded directions
and alphabets.  Same-pattern tuples are matched by finite patches;
there is no assumption of a global automorphism swapping different
cardinality alphabets. -/
namespace HammingLimit
open Set Function FirstOrder FirstOrder.Language
open scoped Classical BigOperators
noncomputable section
universe u v w
variable {F : VariableFrame.{u,v,w}}

/-- Full equality patterns inside each component give all the required
finite-radius back-and-forth invariants. A direction permutation is
used only to pair directions; its alphabets may differ in cardinality. -/
theorem varComponentsGood {n : ℕ} (a b : Fin n→VarVertex F)
    (hc : ∀ j, (a j).comp=(b j).comp)
    (hσ : ∀ i : Fin n, ∃ σ : Equiv.Perm F.dirs.D,
      (∀ d, d∈F.dirs.allowed (a i).comp ↔ σ d∈F.dirs.allowed (a i).comp) ∧
      (∀ j, (a j).comp=(a i).comp → ∀ d,
        (a j).coord d=none ↔ (b j).coord (σ d)=none) ∧
      ∀ j k, (a j).comp=(a i).comp → (a k).comp=(a i).comp → ∀ d,
        (a j).coord d=(a k).coord d ↔ (b j).coord (σ d)=(b k).coord (σ d)) (r : ℕ) :
    ∃ B, VarGood r B a b := by
  let U (i : Fin n) := (Finset.univ.filter fun j => (a j).comp=(a i).comp).biUnion
    (fun j => (a j).support)
  refine ⟨∑ i, (U i).card,fun i => ?_⟩
  obtain ⟨σ,hσ,hzero,heq⟩ := hσ i
  have hU (d : F.dirs.D) (hd : d∈U i) : d∈F.dirs.allowed (a i).comp := by
    obtain ⟨j,hj,hd'⟩ := Finset.mem_biUnion.mp hd
    exact (Finset.mem_filter.mp hj).2 ▸ (a j).valid d hd'
  let P : VarPatch (a i) (b i) :=
    ⟨U i,(U i).map σ.toEmbedding,σ,σ.symm,hU,
      fun d hd => by
        obtain ⟨e,he,rfl⟩ := Finset.mem_map.mp hd
        change σ e∈F.dirs.allowed (b i).comp
        rw [← hc i]
        exact (hσ e).mp (hU e he),
      fun d hd => ⟨Finset.mem_map.mpr ⟨d,hd,rfl⟩,σ.symm_apply_apply _⟩,
      fun d hd => by
        obtain ⟨e,he,rfl⟩ := Finset.mem_map.mp hd
        exact ⟨by simpa using he,σ.apply_symm_apply _⟩⟩
  let C : Set (Fin n) := {j | (a j).comp=(a i).comp}
  have ha (j : Fin n) (hj : j∈C) : (a j).support⊆U i :=
    fun d hd => Finset.mem_biUnion.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩,hd⟩
  have hb (j : Fin n) (hj : j∈C) : (b j).support⊆(U i).map σ.toEmbedding := by
    intro d hd
    have hd' : σ.symm d∈(a j).support := by
      rw [(a j).mem_support]
      intro he
      have hh := (hzero j hj (σ.symm d)).mp he
      rw [σ.apply_symm_apply] at hh
      exact ((b j).mem_support _).mp hd hh
    exact Finset.mem_map.mpr ⟨σ.symm d,ha j hj hd',σ.apply_symm_apply _⟩
  have hAlign : VarAligned P a b C := by
    refine ⟨fun j hj => ⟨hj,(hc j).symm.trans (hj.trans (hc i)),?_,?_⟩,?_⟩
    · intro d hd
      change d∈U i
      exact (Finset.mem_union.mp (Finset.mem_filter.mp hd).1).elim (fun h => ha j hj h) (fun h => ha i rfl h)
    · intro d hd
      change d∈(U i).map σ.toEmbedding
      exact (Finset.mem_union.mp (Finset.mem_filter.mp hd).1).elim (fun h => hb j hj h) (fun h => hb i rfl h)
    · exact fun j hj k hk d _ => heq j k hj hk d
  have hC (j : Fin n) : varClose r (a i) (a j) ↔ varClose r (b i) (b j) := by
    by_cases hj : j∈C
    · exact hAlign.close_iff P rfl hj r
    · exact iff_of_false (fun h => hj h.1.symm)
        (fun h => hj ((hc j).trans (h.1.symm.trans (hc i).symm)))
  refine ⟨P,Finset.single_le_sum (f:=fun i => (U i).card) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i),
    hC,hAlign.mono P (fun j hj => hj.1.symm)⟩

/-- All marked tuples are identical, hence have matching component
patterns. -/
theorem varGood_refl {n : ℕ} (a : Fin n→VarVertex F) (r : ℕ) :
    ∃ B, VarGood r B a a :=
  varComponentsGood a a (fun _ => rfl) (fun _ => ⟨Equiv.refl _,fun _ => Iff.rfl,
    fun _ _ _ => Iff.rfl,fun _ _ _ _ _ => Iff.rfl⟩) r

/-- New points outside all named components have the same pattern at
every finite radius, regardless of cardinalities of their components. -/
theorem varGood_append_far [Nonempty F.dirs.D] {n : ℕ}
    (a : Fin n→VarVertex F) {z t : VarVertex F}
    (r : ℕ) (hz : ∀ j, ¬varClose r (a j) z) (ht : ∀ j, ¬varClose r (a j) t) :
    ∃ B, VarGood r B (Fin.snoc a z) (Fin.snoc a t) := by
  obtain ⟨B,h⟩ := varGood_refl a r
  refine ⟨B,fun j => ?_⟩
  refine Fin.lastCases ?_ (fun j => ?_) j
  · rw [Fin.snoc_last,Fin.snoc_last]
    let P := Patch.empty (dirAnchor z) (dirAnchor t)
    have hC : ∀ k : Fin (n+1),
        varClose r z (Fin.snoc (α:=fun _=>VarVertex F) a z k) ↔
          varClose r t (Fin.snoc (α:=fun _=>VarVertex F) a t k) := by
      intro k
      refine Fin.lastCases ?_ (fun k => ?_) k
      · simp only [Fin.snoc_last]
        exact iff_of_true (varClose_refl _ _) (varClose_refl _ _)
      · simp only [Fin.snoc_castSucc]
        exact iff_of_false (fun h => hz k (varClose_symm h)) (fun h => ht k (varClose_symm h))
    have hsub : {k | varClose r z (Fin.snoc (α:=fun _=>VarVertex F) a z k)}⊆({Fin.last n} : Set (Fin (n+1))) := by
      intro k
      refine Fin.lastCases ?_ (fun k => ?_) k
      · simp
      · intro hk
        have hh : varClose r z (a k) := by simpa only [Set.mem_ofPred_eq,Fin.snoc_castSucc] using hk
        exact False.elim (hz k (varClose_symm hh))
    exact ⟨P,by change 0≤B; omega,hC,(VarGood.singleton_aligned z t (a:=a) (b:=a)).mono P hsub⟩
  · rw [Fin.snoc_castSucc,Fin.snoc_castSucc]
    obtain ⟨P,hP,hPc,hPa⟩ := h j
    have hC : ∀ k : Fin (n+1),
        varClose r (a j) (Fin.snoc (α:=fun _=>VarVertex F) a z k) ↔
          varClose r (a j) (Fin.snoc (α:=fun _=>VarVertex F) a t k) := by
      intro k
      refine Fin.lastCases ?_ (fun k => ?_) k
      · simp only [Fin.snoc_last]
        exact iff_of_false (fun h => hz j h) (fun h => ht j h)
      · simp
    have hsub : {k | varClose r (a j) (Fin.snoc (α:=fun _=>VarVertex F) a z k)}⊆oldIndices {k | varClose r (a j) (a k)} := by
      intro k
      refine Fin.lastCases ?_ (fun k => ?_) k
      · intro hk
        have hh : varClose r (a j) z := by simpa only [Set.mem_ofPred_eq,Fin.snoc_last] using hk
        exact False.elim (hz j hh)
      · intro hk
        exact (oldIndices_cast _ _).mpr (by simpa only [Set.mem_ofPred_eq,Fin.snoc_castSucc] using hk)
    exact ⟨P,hP,hC,(hPa.append_ignore P z t).mono P hsub⟩

#print axioms varComponentsGood
#print axioms varGood_append_far
end
end HammingLimit
