import DictionaryFunctoriality
import TransfiniteBlocking

namespace IdealHierarchy
open Chromatic (Unbounded)

theorem core_regular {X : Type} {J : Ideal X} {S : Tree X} (hS : Regular J S) :
    Regular J (Core J S) := by
  intro s hsucc
  classical
  let Q : Tree X := fun t => t = s ∨ Core J S t
  have hs : S s := hS _ (fun hsmall => hsucc (J.down hsmall (fun _ h => core_subset J S _ h)))
  refine ⟨Q,Or.inl rfl,?_,?_⟩
  · intro t ht
    rcases ht with rfl | ht
    · exact hs
    · exact core_subset J S _ ht
  · intro t ht
    refine ⟨ht,?_⟩
    rcases ht with rfl | ht
    · exact fun hsmall => hsucc (J.down hsmall (fun _ h => Or.inr h))
    · exact fun hsmall => (core_postfixed J S _ ht).2 (J.down hsmall (fun _ h => Or.inr h))

theorem core_union_positive {X : Type} {J : Ideal X} {S T : Tree X}
    (hS : PrefixClosed S) (hT : PrefixClosed T) {s : List X}
    (h : Core J (fun t => S t ∨ T t) s) :
    Core J S s ∨ Core J T s := by
  classical
  apply Classical.byContradiction
  intro hn
  obtain ⟨P,hP,hsub,hpost⟩ := h
  let Q : Tree X := fun t => P t ∧ ¬Core J S t ∧ ¬Core J T t
  have hroot : Q s := ⟨hP,fun h => hn (Or.inl h),fun h => hn (Or.inr h)⟩
  have hqpost : Sub Q (Derivative J Q) := by
    intro t ht
    refine ⟨ht,?_⟩
    have hsmallS : J.small (Succ (Core J S) t) := by
      apply Classical.byContradiction
      intro h
      exact ht.2.1 (core_regular (prefix_regular hS) t h)
    have hsmallT : J.small (Succ (Core J T) t) := by
      apply Classical.byContradiction
      intro h
      exact ht.2.2 (core_regular (prefix_regular hT) t h)
    intro hsmall
    apply (hpost t ht.1).2
    apply J.down (J.union (J.union hsmallS hsmallT) hsmall)
    intro a ha
    by_cases hs : Core J S (t ++ [a])
    · exact Or.inl (Or.inl hs)
    · by_cases ht' : Core J T (t ++ [a])
      · exact Or.inl (Or.inr ht')
      · exact Or.inr ⟨ha,hs,ht'⟩
  have hQ : Sub Q S := by
    intro t ht
    apply Classical.byContradiction
    intro hs
    apply ht.2.2
    let R : Tree X := fun u => Q u ∧ ∃ p, u = t ++ p
    refine ⟨R,⟨ht,[],by simp⟩,?_,?_⟩
    · rintro u ⟨hu,p,rfl⟩
      rcases hsub _ hu.1 with hh | hh
      · exact False.elim (hs (hS t p hh))
      · exact hh
    · rintro u ⟨hu,p,rfl⟩
      refine ⟨⟨hu,p,rfl⟩,fun hsmall => (hqpost _ hu).2 (J.down hsmall ?_)⟩
      intro a ha
      exact ⟨ha,p++[a],by rw [List.append_assoc]⟩
  exact hn (Or.inl ⟨Q,hroot,hQ,hqpost⟩)

theorem trace_union_eq {X : Type} (e : Nat → BranchOn X) (P Q : Pred Nat) :
    Trace e (fun i => P i ∨ Q i) = (fun s => Trace e P s ∨ Trace e Q s) := by
  classical
  funext s
  apply propext
  constructor
  · intro h
    by_cases hp : Trace e P s
    · exact Or.inl hp
    · right
      obtain ⟨N,hN⟩ := Chromatic.not_unbounded_bound hp
      intro n
      obtain ⟨i,hi,hPQ,he⟩ := h (max N n)
      rcases hPQ with hp | hq
      · exact False.elim (hN i (by omega) ⟨hp,he⟩)
      · exact ⟨i,by omega,hq,he⟩
  · rintro (h | h) n
    · obtain ⟨i,hi,hp,he⟩ := h n
      exact ⟨i,hi,Or.inl hp,he⟩
    · obtain ⟨i,hi,hq,he⟩ := h n
      exact ⟨i,hi,Or.inr hq,he⟩

theorem full_small_union {X : Type} {J : Ideal X} {e : Nat → BranchOn X}
    {P Q : Pred Nat} (hp : FullSmall J e P) (hq : FullSmall J e Q) :
    FullSmall J e (fun i => P i ∨ Q i) := by
  intro h
  rw [trace_union_eq] at h
  exact (core_union_positive (trace_prefix e P) (trace_prefix e Q) h).elim hp hq

theorem trace_mono {X : Type} {e : Nat → BranchOn X} {P Q : Pred Nat}
    (h : Sub P Q) : Sub (Trace e P) (Trace e Q) := by
  intro s hs n
  obtain ⟨i,hi,hP,he⟩ := hs n
  exact ⟨i,hi,h i hP,he⟩

theorem full_small_mono {X : Type} {J : Ideal X} {e : Nat → BranchOn X}
    {P Q : Pred Nat} (h : FullSmall J e Q) (hsub : Sub P Q) : FullSmall J e P :=
  fun hp => h (core_mono J (trace_mono hsub) _ hp)

theorem full_small_bounded {X : Type} {J : Ideal X} {e : Nat → BranchOn X}
    {P : Pred Nat} (h : Bounded P) : FullSmall J e P := by
  intro hp
  obtain ⟨N,hN⟩ := h
  obtain ⟨i,hi,hP,_⟩ := core_subset J (Trace e P) [] hp N
  exact hN i hi hP

theorem full_small_proper {X : Type} {J : Ideal X} {e : Nat → BranchOn X}
    (he : DenseDictionary e) : ¬ FullSmall J e (fun _ => True) := by
  intro hn
  apply hn
  refine ⟨fun _ => True,trivial,fun t _ n => ?_,fun _ _ => ⟨trivial,J.proper⟩⟩
  obtain ⟨i,hi,hh⟩ := he t n
  exact ⟨i,hi,trivial,hh⟩

def FullIdeal {X : Type} (J : Ideal X) (e : Nat → BranchOn X)
    (he : DenseDictionary e) : Ideal Nat where
  small := FullSmall J e
  empty := full_small_bounded ⟨0,fun _ _ h => h⟩
  down := full_small_mono
  union := full_small_union
  proper := full_small_proper he

-- A concrete counterexample involving two proper ideals on omega and
-- explicit injective dense dictionaries. No tree-invariance hypothesis.
theorem reflection_fails : ∃ J K : Ideal Nat,
    ContainsFin J ∧ ContainsFin K ∧
    ∃ eJ eK : Nat → BranchOn Nat, ∃ hJ : DenseDictionary eJ,
      ∃ hK : DenseDictionary eK,
      Chromatic.Injective eJ ∧ Chromatic.Injective eK ∧
      Katetov (FullIdeal J eJ hJ) (FullIdeal K eK hK) ∧ ¬ Katetov J K := by
  let idRange : ∀ n, ∃ i, n < id i := fun n => ⟨n+1,by change n < n+1; omega⟩
  let e := sourceDict id idRange
  have he : DenseDictionary e := source_dense id idRange
  have hinj := source_injective id idRange
  have hsq : ContainsFin SquareIdeal := by
    intro P hP
    obtain ⟨N,hN⟩ := hP
    have hsmall : ∀ a, Bounded (fun b => P (pairCode (a,b))) := by
      intro a
      refine ⟨N,fun b hb h => ?_⟩
      have hge := Chromatic.increasing_ge triangular_increasing (a+b)
      apply hN (pairCode (a,b)) _ h
      change N ≤ triangular (a+b)+a
      omega
    exact ⟨0,fun a _ ha => ha (hsmall a)⟩
  have hblock : Chromatic.Injective (codedBlock e) := by
    intro i j h
    apply hinj
    funext n
    have hh := congrFun h (n/2)
    change pairCode (BlockBranch (e i) (n/2)) =
      pairCode (BlockBranch (e j) (n/2)) at hh
    have heq := pairCode_injective hh
    have h1 := congrArg Prod.fst heq
    have h2 := congrArg Prod.snd heq
    change e i (2*(n/2)) = e j (2*(n/2)) at h1
    change e i (2*(n/2)+1) = e j (2*(n/2)+1) at h2
    by_cases h : n%2 = 0
    · have h' : n = 2*(n/2) := by omega
      simpa only [← h'] using h1
    · have h' : n = 2*(n/2)+1 := by omega
      simpa only [← h'] using h2
  refine ⟨SquareIdeal,FinIdeal,hsq,fun _ h => h,codedBlock e,e,coded_block_dense he,he,
    hblock,hinj,⟨id,fun P h => ?_⟩,square_not_le_fin⟩
  exact (coded_block_full_small e P).mp h

theorem fullIdeal_functoriality {J K : Ideal Nat} (hJ : ContainsFin J) (h : Katetov J K) :
    ∃ eK eJ : Nat → BranchOn Nat, ∃ hK : DenseDictionary eK, ∃ hJ : DenseDictionary eJ,
      Chromatic.Injective eK ∧ Chromatic.Injective eJ ∧
      Katetov (FullIdeal J eJ hJ) (FullIdeal K eK hK) := by
  obtain ⟨eK,eJ,hDK,hDJ,hIK,hIJ,hfull,_⟩ := full_functoriality_on_dictionaries hJ h
  exact ⟨eK,eJ,hDK,hDJ,hIK,hIJ,fun i => 2*i,hfull⟩

#print axioms reflection_fails
#print axioms fullIdeal_functoriality
end IdealHierarchy
