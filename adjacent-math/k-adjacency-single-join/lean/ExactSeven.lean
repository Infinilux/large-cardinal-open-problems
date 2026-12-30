import SevenSearch
import TenProfiles

namespace SingleVertexJoin.Seven

/-- The remaining original E₄(7) case reduces exactly to the two finite
certificate obligations: no four outsiders and a safe deletion at order ten.
Neither certificate is admitted as an axiom. -/
theorem exact_excess_seven_of_checks (hnobad : bad = false)
    (hsafe : ∀ P : Profile10, (∃ z, safeOld P z) ∨ safeLast P) :
    ExactExcess 7 3 := by
  constructor
  · intro n d e G hn hG hJ hd
    by_cases hsmall : d ≤ 6
    · have he := Six.exact_excess_six.1 n d e G hn hG hJ hsmall
      omega
    · have hd7 : d = 7 := by omega
      obtain ⟨S,hgen,hsize⟩ := hG.1
      have hn10 := order_bound_of_checked hnobad hgen (by omega)
      by_cases ht : n = 10
      · subst n
        obtain ⟨C,hC,_⟩ := hJ.1
        obtain ⟨R,hR,hr⟩ := order_ten_of_safe hsafe G S hgen (by omega) ⟨C,hC⟩
        have he := hJ.2 R hR
        omega
      · obtain ⟨C,_,hc⟩ := hJ.1
        have he := size_le_order C
        omega
  · exact ⟨9,7,10,Small.H7,by decide,Small.lower_seven.1,Small.lower_seven.2,by decide,by decide⟩

#print axioms exact_excess_seven_of_checks

end SingleVertexJoin.Seven
