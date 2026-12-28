import KYOriginal33TarskiAdequacy
import KYTarskiAssignmentBook
import KYPortableMeasureIteration

namespace KaragilaYuan.SyntacticForcingModel.InternalZF.NativeTarski

open KYGroundModel GroundHS ZFSyntax InternalSeed InternalLos InternalOmega
open scoped Classical
set_option Elab.async false
universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)

noncomputable def numeral : ℕ → A
  | 0 => zero R M
  | n+1 => succ R M (numeral n)

theorem numeral_mem_omega (n : ℕ) : R (numeral R M n) (omega R M) := by
  induction n with
  | zero => exact (omega_inductive R M).1
  | succ n ih => exact (omega_inductive R M).2 _ ih

private theorem succ_ne_zero' (a : A) : succ R M a ≠ zero R M :=
  fun h => not_mem_zero R M a (h ▸ (mem_succ R M _ _).2 (.inl rfl))

private theorem succ_inj' {a b : A} (h : succ R M a = succ R M b) : a=b := by
  have hab := (mem_succ R M b a).1 (h ▸ (mem_succ R M a a).2 (.inl rfl))
  have hba := (mem_succ R M a b).1 (h.symm ▸ (mem_succ R M b b).2 (.inl rfl))
  rcases hab with e|ha
  · exact e
  rcases hba with e|hb
  · exact e.symm
  let P := upair R M a b
  exact (setWF_noSwap R M (membership_setWF R M P)
    ((mem_upair R M _ _ _).2 (.inl rfl)) ((mem_upair R M _ _ _).2 (.inr rfl)) ha hb).elim

theorem omega_zero_or_succ {i : A} (hi : R i (omega R M)) :
    i = zero R M ∨ ∃ j, R j (omega R M) ∧ i = succ R M j := by
  have hd : Def R (fun i => i = zero R M ∨ ∃ j, R j (omega R M) ∧ i = succ R M j) :=
    ⟨2,Axioms.disj (.eq 0 1) (.ex (.and (.mem 0 3) (successorAt 0 1))),
      ![zero R M,omega R M],fun i => by
        simp only [Axioms.realize_disj,realize,realize_successorAt R M]
        rfl⟩
  exact induction_def R M hd (.inl rfl) (fun j hj _ => .inr ⟨j,hj,rfl⟩) i hi

def Shift (r a i x : A) : Prop :=
  (i=zero R M ∧ x=a) ∨
    ∃ j : A, R j (omega R M) ∧ i=succ R M j ∧ Edge R M r j x

theorem realize_native_succAt {n} (i j : Fin n) (ρ : Fin n → A) :
    realize R (CriticalSentenceParts.succAt i j) ρ ↔ ρ j=succ R M (ρ i) :=
  realize_successorAt R M i j ρ

theorem realize_shift {n} (ω z r a i x : Fin n) (ρ : Fin n → A)
    (hω : ρ ω=omega R M) (hz : ρ z=zero R M) :
    realize R (TarskiAssignment.shiftPairAt ω z r a i x) ρ ↔ Shift R M (ρ r) (ρ a) (ρ i) (ρ x) := by
  simp only [TarskiAssignment.shiftPairAt,Shift,Axioms.realize_disj,UltrapowerSentence.boundedEx,
    realize_native_succAt R M,realize_pairMemAt_any R M,realize]
  change ((ρ i=ρ z ∧ ρ x=ρ a) ∨ ∃ j, R j (ρ ω) ∧ ρ i=succ R M j ∧ Edge R M (ρ r) j (ρ x)) ↔ _
  rw [hω,hz]

theorem shift_zero (r a x : A) : Shift R M r a (zero R M) x ↔ x=a := by
  constructor
  · rintro (⟨_,h⟩|⟨j,_,he,_⟩)
    · exact h
    · exact (succ_ne_zero' R M j he.symm).elim
  · intro h
    exact .inl ⟨rfl,h⟩

theorem shift_succ (r a x j : A) (hj : R j (omega R M)) :
    Shift R M r a (succ R M j) x ↔ Edge R M r j x := by
  constructor
  · rintro (⟨he,_⟩|⟨j',_,he,h⟩)
    · exact (succ_ne_zero' R M j he).elim
    · exact (succ_inj' R M he).symm ▸ h
  · intro h
    exact .inr ⟨j,hj,rfl,h⟩

theorem shift_unique {D r a i : A} (hr : FunctionCode R M r (omega R M) D)
    (ha : R a D) (hi : R i (omega R M)) : ∃! x, R x D ∧ Shift R M r a i x := by
  rcases omega_zero_or_succ R M hi with e|⟨j,hj,e⟩
  · subst i
    refine ⟨a,⟨ha,(shift_zero R M _ _ _).2 rfl⟩,?_⟩
    exact fun x h => (shift_zero R M _ _ _).1 h.2
  · subst i
    obtain ⟨x,hx,he⟩ := hr.total j hj
    refine ⟨x,⟨hx,(shift_succ R M _ _ _ _ hj).2 he⟩,?_⟩
    exact fun y h => hr.single j y x ((shift_succ R M _ _ _ _ hj).1 h.2) he

theorem exists_shift {D r a : A} (hr : FunctionCode R M r (omega R M) D)
    (ha : R a D) : ∃ t, FunctionCode R M t (omega R M) D ∧
      ∀ i x, R i (omega R M) → (Edge R M t i x ↔ R x D ∧ Shift R M r a i x) := by
  let F (i x : A) := R x D ∧ Shift R M r a i x
  let φ : Formula 7 := (Formula.mem 0 6).and (TarskiAssignment.shiftPairAt 2 3 4 5 1 0)
  let ρ : Fin 5 → A := ![omega R M,zero R M,r,a,D]
  have hc (i x : A) : realize R φ (extend x (extend i ρ)) ↔ F i x := by
    change (R x D ∧ realize R (TarskiAssignment.shiftPairAt 2 3 4 5 1 0)
      (extend x (extend i ρ))) ↔ _
    exact and_congr_right' (realize_shift R M 2 3 4 5 1 0 (extend x (extend i ρ)) rfl rfl)
  let f (i : A) := if hi : R i (omega R M) then (shift_unique R M hr ha hi).choose else a
  have hex (i : A) (hi : R i (omega R M)) (x : A) : F i x ↔ x=f i := by
    have hs := (shift_unique R M hr ha hi).choose_spec
    have hf : f i = (shift_unique R M hr ha hi).choose := dite_eq_left hi
    exact ⟨fun h => (hs.2 x h).trans hf.symm,fun h => (h.trans hf).symm ▸ hs.1⟩
  obtain ⟨t,ht,he⟩ := FiniteRowTransfer.exists_exact_function_graph R M φ ρ (omega R M) f
    (fun i hi x => (hc i x).trans (hex i hi x))
  have he' (i x : A) : Edge R M t i x ↔ R i (omega R M) ∧ x=f i :=
    (rankGraph_edge_iff R M t i x).symm.trans (he i x)
  refine ⟨t,⟨?_,?_,?_⟩,fun i x hi => ?_⟩
  · intro i hi
    exact ⟨f i,((hex i hi _).2 rfl).1,(he' _ _).2 ⟨hi,rfl⟩⟩
  · intro p hp
    obtain ⟨i,hi,hp⟩ := (ht p).1 hp
    exact ⟨i,f i,hi,((hex i hi _).2 rfl).1,(rankGraph_pair_iff R M _ _ _).1 hp⟩
  · intro i x y hx hy
    exact ((he' _ _).1 hx).2.trans ((he' _ _).1 hy).2.symm
  · exact ((he' i x).trans (and_iff_right hi)).trans (hex i hi x).symm

theorem exists_constant {D a : A} (ha : R a D) :
    ∃ t, FunctionCode R M t (omega R M) D ∧
      ∀ i x, Edge R M t i x ↔ R i (omega R M) ∧ x=a := by
  obtain ⟨t,ht,he⟩ := FiniteRowTransfer.exists_exact_function_graph R M
    (.eq 0 2 : Formula 3) (fun _ => a) (omega R M) (fun _ => a) (fun _ _ _ => Iff.rfl)
  have he' (i x : A) : Edge R M t i x ↔ R i (omega R M) ∧ x=a :=
    (rankGraph_edge_iff R M t i x).symm.trans (he i x)
  refine ⟨t,⟨?_,?_,?_⟩,he'⟩
  · intro i hi
    exact ⟨a,ha,(he' _ _).2 ⟨hi,rfl⟩⟩
  · intro p hp
    obtain ⟨i,hi,hp⟩ := (ht p).1 hp
    exact ⟨i,a,hi,ha,(rankGraph_pair_iff R M _ _ _).1 hp⟩
  · intro i x y hx hy
    exact ((he' _ _).1 hx).2.trans ((he' _ _).1 hy).2.symm

end KaragilaYuan.SyntacticForcingModel.InternalZF.NativeTarski
