import BackAndForth

namespace IdealHierarchy

theorem square_full_reflection_any {eJ eK : Nat → BranchOn Nat}
    (hDJ : DenseDictionary eJ) (hDK : DenseDictionary eK)
    (hIJ : Chromatic.Injective eJ) (hIK : Chromatic.Injective eK) :
    Katetov (FullIdeal SquareIdeal eJ hDJ) (FullIdeal FinIdeal eK hDK) ∧
      ¬ Katetov SquareIdeal FinIdeal := by
  classical
  have hsq : ContainsFin SquareIdeal := by
    intro P hP
    obtain ⟨N,hN⟩ := hP
    refine ⟨0,fun a _ hsmall => ?_⟩
    apply hsmall
    refine ⟨N,fun b hb hp => ?_⟩
    have hge := Chromatic.increasing_ge triangular_increasing (a+b)
    apply hN (pairCode (a,b)) _ hp
    change N ≤ triangular (a+b)+a
    omega
  let eK' := sourceDict id (fun n => ⟨n+1,by change n < n+1; omega⟩)
  have hDK' : DenseDictionary eK' := source_dense id _
  have hIK' : Chromatic.Injective eK' := source_injective id _
  let eJ' := codedBlock eK'
  have hDJ' : DenseDictionary eJ' := coded_block_dense hDK'
  have hIJ' : Chromatic.Injective eJ' := by
    intro i j h
    apply hIK'
    funext n
    have hh := congrFun h (n/2)
    change pairCode (BlockBranch (eK' i) (n/2)) = pairCode (BlockBranch (eK' j) (n/2)) at hh
    have h' := pairCode_injective hh
    have h1 := congrArg Prod.fst h'
    have h2 := congrArg Prod.snd h'
    change eK' i (2*(n/2)) = eK' j (2*(n/2)) at h1
    change eK' i (2*(n/2)+1) = eK' j (2*(n/2)+1) at h2
    by_cases hn : n%2 = 0
    · have he : n = 2*(n/2) := by omega
      simpa only [← he] using h1
    · have he : n = 2*(n/2)+1 := by omega
      simpa only [← he] using h2
  let τ := dictionaryBackAndForth hIK hIK' hDK hDK'
  let σ := dictionaryBackAndForth hIJ' hIJ hDJ' hDJ
  refine ⟨⟨fun i => σ.point (τ.point i),fun P hp => ?_⟩,square_not_le_fin⟩
  have h1 := (dictionary_full_invariance hsq σ P).mp hp
  have h2 := (coded_block_full_small eK' (Preimage σ.point P)).mp h1
  exact (dictionary_full_invariance (J := FinIdeal) (fun _ h => h) τ _).mp h2

theorem full_forward_any {J K : Ideal Nat} (hJ : ContainsFin J) (hK : ContainsFin K) (h : Katetov J K)
    {eK eJ : Nat → BranchOn Nat} (hDK : DenseDictionary eK) (hDJ : DenseDictionary eJ)
    (hIK : Chromatic.Injective eK) (hIJ : Chromatic.Injective eJ) :
    ∃ f : Nat → Nat, Chromatic.Injective f ∧ ∀ P,
      (FullIdeal J eJ hDJ).small P → (FullIdeal K eK hDK).small (Preimage f P) := by
  obtain ⟨f,hf,hfull,_⟩ := forward_any hJ hK h hDK hDJ hIK hIJ
  exact ⟨f,hf,hfull⟩

#print axioms square_full_reflection_any
#print axioms full_forward_any
end IdealHierarchy
