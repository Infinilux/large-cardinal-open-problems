import FullTraceIdeals
import RandomIdeal

namespace IdealHierarchy

theorem finite_change_small {J : Ideal Nat} (hJ : ContainsFin J) {P Q : Pred Nat}
    (h : ∃ N, ∀ n ≥ N, P n ↔ Q n) : J.small P ↔ J.small Q := by
  obtain ⟨N,hN⟩ := h
  have hFin : J.small (fun n => n < N) := hJ _ ⟨N,fun n hn hh => by omega⟩
  constructor
  · intro hp
    apply J.down (J.union hp hFin)
    intro n hq
    by_cases hn : n < N
    · exact Or.inr hn
    · exact Or.inl ((hN n (by omega)).mpr hq)
  · intro hq
    apply J.down (J.union hq hFin)
    intro n hp
    by_cases hn : n < N
    · exact Or.inr hn
    · exact Or.inl ((hN n (by omega)).mp hp)

structure NodeIso where
  toFun : List Nat → List Nat
  invFun : List Nat → List Nat
  left_inv : ∀ s, invFun (toFun s) = s
  right_inv : ∀ s, toFun (invFun s) = s
  root : toFun [] = []
  localPerm : List Nat → Nat → Nat
  append_single : ∀ s n, toFun (s ++ [n]) = toFun s ++ [localPerm s n]
  finite_support : ∀ s, ∃ N, ∀ n ≥ N, localPerm s n = n

def Transport (τ : NodeIso) (S : Tree Nat) : Tree Nat := fun s => S (τ.invFun s)

theorem transport_derivative {J : Ideal Nat} (hJ : ContainsFin J) (τ : NodeIso)
    (S : Tree Nat) :
    Derivative J (Transport τ S) = Transport τ (Derivative J S) := by
  funext t
  obtain ⟨s,rfl⟩ : ∃ s, τ.toFun s = t := ⟨τ.invFun t,τ.right_inv t⟩
  apply propext
  have hchange : ∃ N, ∀ n ≥ N, Succ (Transport τ S) (τ.toFun s) n ↔ Succ S s n := by
    obtain ⟨N,hN⟩ := τ.finite_support s
    refine ⟨N,fun n hn => ?_⟩
    change S (τ.invFun (τ.toFun s ++ [n])) ↔ S (s ++ [n])
    have he : τ.toFun (s ++ [n]) = τ.toFun s ++ [n] := by rw [τ.append_single,hN n hn]
    rw [← he,τ.left_inv]
  change (S (τ.invFun (τ.toFun s)) ∧ ¬ J.small (Succ (Transport τ S) (τ.toFun s))) ↔
    Derivative J S (τ.invFun (τ.toFun s))
  rw [τ.left_inv]
  exact and_congr_right (fun _ => not_congr (finite_change_small hJ hchange))

theorem transport_iterate {I : Type} {lt : I → I → Prop} (wf : WellFounded lt)
    {J : Ideal Nat} (hJ : ContainsFin J) (τ : NodeIso) (S : Tree Nat) :
    ∀ i, Iterate wf J (Transport τ S) i = Transport τ (Iterate wf J S i) := by
  intro i
  induction i using wf.induction with
  | h i ih =>
    funext s
    apply propext
    rw [iterate_eq]
    change (S (τ.invFun s) ∧ ∀ j, lt j i → Derivative J (Iterate wf J (Transport τ S) j) s) ↔
      Iterate wf J S i (τ.invFun s)
    rw [iterate_eq]
    have hj : ∀ j, lt j i → Derivative J (Iterate wf J (Transport τ S) j) =
        Transport τ (Derivative J (Iterate wf J S j)) := by
      intro j hj
      rw [ih j hj,transport_derivative hJ]
    exact ⟨fun h => ⟨h.1,fun j hh => by have h' := h.2 j hh; rw [hj j hh] at h'; exact h'⟩,
      fun h => ⟨h.1,fun j hh => by rw [hj j hh]; exact h.2 j hh⟩⟩

theorem transport_core {J : Ideal Nat} (hJ : ContainsFin J) (τ : NodeIso)
    (S : Tree Nat) : Core J (Transport τ S) = Transport τ (Core J S) := by
  funext s
  apply propext
  constructor
  · rintro ⟨P,hP,hsub,hpost⟩
    let Q : Tree Nat := fun t => P (τ.toFun t)
    refine ⟨Q,by change P (τ.toFun (τ.invFun s)); rw [τ.right_inv]; exact hP,
      fun t ht => ?_,fun t ht => ?_⟩
    · have hh := hsub (τ.toFun t) ht
      change S (τ.invFun (τ.toFun t)) at hh
      rwa [τ.left_inv] at hh
    · have hQ : Transport τ Q = P := by
        funext t
        change P (τ.toFun (τ.invFun t)) = P t
        rw [τ.right_inv]
      have hh := hpost (τ.toFun t) ht
      rw [← hQ,transport_derivative hJ] at hh
      change Derivative J Q (τ.invFun (τ.toFun t)) at hh
      rwa [τ.left_inv] at hh
  · rintro ⟨P,hP,hsub,hpost⟩
    refine ⟨Transport τ P,hP,fun t ht => hsub _ ht,fun t ht => ?_⟩
    rw [transport_derivative hJ]
    exact hpost _ ht

structure DictionaryIso (e e' : Nat → BranchOn Nat) where
  nodes : NodeIso
  point : Nat → Nat
  invPoint : Nat → Nat
  left_inv : ∀ i, invPoint (point i) = i
  right_inv : ∀ i, point (invPoint i) = i
  cell : ∀ i s, Extends (e i) s ↔ Extends (e' (point i)) (nodes.toFun s)

theorem unbounded_forward {f : Nat → Nat} (hf : Chromatic.Injective f)
    {P Q : Pred Nat} (h : Chromatic.Unbounded P) (hmap : ∀ i, P i → Q (f i)) :
    Chromatic.Unbounded Q := by
  intro n
  obtain ⟨i,hi,hfgt⟩ := Chromatic.unbounded_inj_image h hf n
  exact ⟨f i,by omega,hmap i hi⟩

theorem trace_transport {e e' : Nat → BranchOn Nat} (τ : DictionaryIso e e')
    (P : Pred Nat) : Trace e' P = Transport τ.nodes (Trace e (Preimage τ.point P)) := by
  funext s
  apply propext
  let t := τ.nodes.invFun s
  have ht : τ.nodes.toFun t = s := τ.nodes.right_inv s
  constructor
  · intro h
    apply unbounded_forward (f := τ.invPoint) (fun {i j} h => by
      have hh := congrArg τ.point h
      simpa only [τ.right_inv] using hh) h
    intro i hi
    change P (τ.point (τ.invPoint i)) ∧ Extends (e (τ.invPoint i)) t
    rw [τ.right_inv]
    refine ⟨hi.1,(τ.cell _ t).mpr ?_⟩
    rw [τ.right_inv,ht]
    exact hi.2
  · intro h
    apply unbounded_forward (f := τ.point) (fun {i j} h => by
      have hh := congrArg τ.invPoint h
      simpa only [τ.left_inv] using hh) h
    intro i hi
    refine ⟨hi.1,?_⟩
    rw [← ht]
    exact (τ.cell i t).mp hi.2

theorem dictionary_full_invariance {J : Ideal Nat} (hJ : ContainsFin J)
    {e e' : Nat → BranchOn Nat} (τ : DictionaryIso e e') (P : Pred Nat) :
    FullSmall J e' P ↔ FullSmall J e (Preimage τ.point P) := by
  unfold FullSmall
  rw [trace_transport,transport_core hJ]
  change (¬ Core J _ (τ.nodes.invFun [])) ↔ _
  have he : τ.nodes.invFun [] = [] := (congrArg τ.nodes.invFun τ.nodes.root.symm).trans (τ.nodes.left_inv [])
  rw [he]

theorem dictionary_stage_invariance {I : Type} {lt : I → I → Prop} (wf : WellFounded lt)
    {J : Ideal Nat} (hJ : ContainsFin J)
    {e e' : Nat → BranchOn Nat} (τ : DictionaryIso e e') (a : I) (P : Pred Nat) :
    StageSmall wf J e' a P ↔ StageSmall wf J e a (Preimage τ.point P) := by
  unfold StageSmall
  rw [trace_transport,transport_iterate wf hJ]
  change (¬ Iterate wf J _ a (τ.nodes.invFun [])) ↔ _
  have he : τ.nodes.invFun [] = [] := (congrArg τ.nodes.invFun τ.nodes.root.symm).trans (τ.nodes.left_inv [])
  rw [he]


-- This is exactly the finite-support back-and-forth input of
-- Lemma 2.3 of the source. Its construction is not asserted here.
def PresentationIndependence : Prop :=
  ∀ e e' : Nat → BranchOn Nat, DenseDictionary e → DenseDictionary e' →
    Chromatic.Injective e → Chromatic.Injective e' → Nonempty (DictionaryIso e e')

theorem forwarding_any_presentation (hiso : PresentationIndependence)
    {J K : Ideal Nat} (hJ : ContainsFin J) (hK : ContainsFin K) (h : Katetov J K)
    {eK eJ : Nat → BranchOn Nat} (hDK : DenseDictionary eK) (hDJ : DenseDictionary eJ)
    (hIK : Chromatic.Injective eK) (hIJ : Chromatic.Injective eJ) :
    ∃ f : Nat → Nat, Chromatic.Injective f ∧
      (∀ P, FullSmall J eJ P → FullSmall K eK (Preimage f P)) ∧
      ∀ (I : Type) (lt : I → I → Prop) (wf : WellFounded lt) (i : I) P,
        StageSmall wf J eJ i P → StageSmall wf K eK i (Preimage f P) := by
  obtain ⟨eK',eJ',hDK',hDJ',hIK',hIJ',hfull,hstage⟩ := full_functoriality_on_dictionaries hJ h
  obtain ⟨θ⟩ := hiso eK eK' hDK hDK' hIK hIK'
  obtain ⟨η⟩ := hiso eJ' eJ hDJ' hDJ hIJ' hIJ
  let f := fun i => η.point (2*θ.point i)
  have hθ : Chromatic.Injective θ.point := fun {i j} h => by
    have he := congrArg θ.invPoint h
    simpa only [θ.left_inv] using he
  have hη : Chromatic.Injective η.point := fun {i j} h => by
    have he := congrArg η.invPoint h
    simpa only [η.left_inv] using he
  refine ⟨f,fun {i j} h => hθ (by have := hη h; omega),?_,?_⟩
  · intro P hp
    have h1 := (dictionary_full_invariance hJ η P).mp hp
    have h2 := hfull _ h1
    exact (dictionary_full_invariance hK θ _).mp h2
  · intro I lt wf i P hp
    have h1 := (dictionary_stage_invariance wf hJ η i P).mp hp
    have h2 := hstage I lt wf i _ h1
    exact (dictionary_stage_invariance wf hK θ i _).mp h2

#print axioms dictionary_full_invariance
#print axioms dictionary_stage_invariance
#print axioms forwarding_any_presentation
end IdealHierarchy
