import KYOriginal33TarskiBookShape

namespace KaragilaYuan.SyntacticForcingModel.InternalZF.NativeTarski

open KYGroundModel GroundHS ZFSyntax InternalSeed InternalLos InternalOmega
open UltrapowerSentence (boundedAll boundedEx poolAt)
open TarskiAssignment (lookupEntryAt pushEntryAt lookupTableAt pushTableAt assignmentBookAt)
open TarskiCorrelation (corrEntryAt correlationAt)
open scoped Classical
set_option Elab.async false
universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)
include M

theorem exists_separated_table {n} (φ : Formula (n+1)) (ν : Fin n → A)
    (base : A) (bound : ∀ p, realize R φ (extend p ν) → R p base) :
    ∃ T, ∀ p, R p T ↔ realize R φ (extend p ν) := by
  let d : Def R (fun p => realize R φ (extend p ν)) := ⟨n,φ,ν,fun _ => Iff.rfl⟩
  exact ⟨sep R M base d,fun p => (mem_sep R M _ _ _).trans
    ⟨And.right,fun h => ⟨bound p h,h⟩⟩⟩

theorem exists_native_pool (Ω D : A) :
    ∃ E : A, ∀ r, R r E ↔ FunctionCode R M r Ω D := by
  let φ := CriticalSentenceParts.arrowAt (0 : Fin 3) 1 2
  let ν : Fin 2 → A := ![Ω,D]
  have he (r : A) : realize R φ (extend r ν) ↔ FunctionCode R M r Ω D :=
    realize_arrowAt_any R M 0 1 2 (extend r ν)
  obtain ⟨E,hE⟩ := exists_separated_table R M φ ν (power R M (product R M Ω D)) (fun p hp => by
    refine (mem_power R M _ _).2 (fun q hq => ?_)
    obtain ⟨i,x,hi,hx,rfl⟩ := ((he p).1 hp).entries q hq
    exact (pair_mem_product R M _ _ _ _).2 ⟨hi,hx⟩)
  exact ⟨E,fun r => (hE r).trans (he r)⟩

theorem realize_native_lookup_entry {n} (p E Ω D : Fin n) (ρ : Fin n → A) :
    realize R (lookupEntryAt p E Ω D) ρ ↔ ∃ r, R r (ρ E) ∧ ∃ i, R i (ρ Ω) ∧
      ∃ x, R x (ρ D) ∧ ρ p=pair R M r (pair R M i x) ∧ Edge R M r i x := by
  simp only [lookupEntryAt,boundedEx,realize,realize_native_double R M,realize_pairMemAt_any R M]
  rfl

theorem exists_native_lookup (E Ω D : A) :
    ∃ L, ∀ p, R p L ↔ realize R (lookupEntryAt (0 : Fin 4) 1 2 3) (extend p ![E,Ω,D]) := by
  apply exists_separated_table R M _ _ (product R M E (product R M Ω D))
  intro p hp
  obtain ⟨r,hr,i,hi,x,hx,he,_⟩ := (realize_native_lookup_entry R M 0 1 2 3
    (extend p ![E,Ω,D])).1 hp
  change p=pair R M r (pair R M i x) at he
  exact he.symm ▸ (pair_mem_product R M _ _ _ _).2 ⟨hr,(pair_mem_product R M _ _ _ _).2 ⟨hi,hx⟩⟩

theorem exists_native_push (E Ω D z : A) :
    ∃ P, ∀ p, R p P ↔ realize R (pushEntryAt (0 : Fin 5) 1 2 3 4) (extend p ![E,Ω,D,z]) := by
  apply exists_separated_table R M _ _ (product R M E (product R M D E))
  intro p hp
  simp only [pushEntryAt,boundedEx,realize,realize_native_double R M] at hp
  change ∃ r, R r E ∧ ∃ a, R a D ∧ ∃ t, R t E ∧ p=pair R M r (pair R M a t) ∧ _ at hp
  obtain ⟨r,hr,a,ha,t,ht,he,_⟩ := hp
  exact he.symm ▸ (pair_mem_product R M _ _ _ _).2 ⟨hr,(pair_mem_product R M _ _ _ _).2 ⟨ha,ht⟩⟩

theorem exists_realize_assignment (Ω D z : A) :
    ∃ E L P, realize R (assignmentBookAt (0 : Fin 6) 1 2 3 4 5) ![Ω,D,z,E,L,P] := by
  obtain ⟨E,hE⟩ := exists_native_pool R M Ω D
  obtain ⟨L,hL⟩ := exists_native_lookup R M E Ω D
  obtain ⟨P,hP⟩ := exists_native_push R M E Ω D z
  refine ⟨E,L,P,?_,?_,?_⟩
  · simp only [poolAt,Axioms.realize_all,Axioms.realize_equiv,realize]
    intro r
    exact (hE r).trans (realize_arrowAt_any R M 0 1 2 (extend r ![Ω,D])).symm
  · simp only [lookupTableAt,Axioms.realize_all,Axioms.realize_equiv,realize]
    have h (p : A) := (hL p).trans (realize_native_lookup_entry R M 0 1 2 3 (extend p ![E,Ω,D]))
    intro p
    exact (h p).trans (realize_native_lookup_entry R M 0 4 1 2 (extend p ![Ω,D,z,E,L,P])).symm
  · simp only [pushTableAt,Axioms.realize_all,Axioms.realize_equiv,realize]
    intro p
    refine (hP p).trans ?_
    simp only [pushEntryAt,boundedEx,realize,realize_native_double R M]
    refine exists_congr (fun r => and_congr_right (fun _ => exists_congr (fun a =>
      and_congr_right (fun _ => exists_congr (fun t => and_congr_right (fun _ =>
        and_congr_right (fun _ => ?_)))))))
    simp only [TarskiAssignment.prependAt,TarskiAssignment.shiftPairAt,boundedAll,boundedEx,
      Axioms.realize_all,Axioms.realize_imp,Axioms.realize_equiv,Axioms.realize_disj,
      realize_native_succAt R M,realize_pairMemAt_any R M,realize]
    rfl

theorem exists_realize_correlation (Ω D N E F g : A) :
    ∃ K, realize R (correlationAt (0 : Fin 7) 1 2 3 4 5 6) ![K,Ω,D,N,E,F,g] := by
  let φ := corrEntryAt (0 : Fin 7) 1 2 3 4 5 6
  let ν : Fin 6 → A := ![Ω,D,N,E,F,g]
  obtain ⟨K,hK⟩ := exists_separated_table R M φ ν (product R M E F) (fun p hp => by
    simp only [φ,corrEntryAt,boundedEx,realize,realize_pairAt_any R M] at hp
    change ∃ r, R r E ∧ ∃ t, R t F ∧ p=pair R M r t ∧ _ at hp
    obtain ⟨r,hr,t,ht,he,_⟩ := hp
    exact he.symm ▸ (pair_mem_product R M _ _ _ _).2 ⟨hr,ht⟩)
  refine ⟨K,?_⟩
  simp only [correlationAt,Axioms.realize_all,Axioms.realize_equiv,realize]
  intro p
  refine (hK p).trans ?_
  simp only [φ,corrEntryAt,TarskiCorrelation.matchAt,boundedEx,boundedAll,realize,
    Axioms.realize_all,Axioms.realize_imp,realize_pairAt_any R M,realize_pairMemAt_any R M]
  rfl

end KaragilaYuan.SyntacticForcingModel.InternalZF.NativeTarski
