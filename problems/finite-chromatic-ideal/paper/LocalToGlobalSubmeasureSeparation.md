# A separation of two local-to-global boundedness properties

**Source.** D. Sobota and T. Żuchowski, [*The Nikodym and Grothendieck properties of Boolean algebras and rings related to ideals*, arXiv:2510.19744v2, Question 8.4](https://arxiv.org/pdf/2510.19744v2#page=47), ask if an ideal may satisfy (LGBPl) but fail (LGBPs). These two notions are specified in Definitions 6.1–6.2: (LGBPl) says that any lsc submeasure finite individually on all ideal members is finite on the whole base set; (LGBPs) says that every arbitrary submeasure finite individually on the ideal is uniformly bounded on the ideal. The answer is affirmative in ZFC, already for the Fubini ideal Fin⊗Fin. This is a complete short candidate answer to that exact question, independently checked in this project, not a claim of novel Fubini-ideal theory.

Let X=ω×ω and I={A⊆X : {i : A_i is infinite} is finite}, where A_i={j:(i,j)∈A}.

**(LGBPl).** Let ψ be an lsc submeasure with I⊆Fin(ψ). Suppose ψ(X)=∞. Each set R_n={0,...,n−1}×ω belongs to I, so ψ(R_n)<∞. By subadditivity ψ(X\R_n)=∞. By lower semicontinuity choose a finite F_n⊆X\R_n with ψ(F_n)≥n. Then F=⋃_n F_n belongs to I, in fact every F_i row is finite: a fixed row i can meet only the finite sets F_n for n≤i. But monotonicity gives ψ(F)≥n for all n. This contradicts I⊆Fin(ψ) and proves (LGBPl). Equivalently, Proposition 6.5 of the source and Mazur's theorem show I is not contained in a proper Fσ ideal; the diagonal argument above is direct.

**Failure of (LGBPs).** Define the not-lsc submeasure

    φ(A)=|{i : A_i is infinite}|,

counting infinity as ∞. An infinite section of A∪B must be infinite in A or B, giving subadditivity; monotonicity and φ(∅)=0 are immediate, and singleton values vanish. Thus φ is a submeasure, finite exactly on I. Yet φ(R_n)=n for all n. Consequently sup_{A∈I} φ(A)=∞, contrary to (LGBPs).

This answers Q8.4, not Q8.5–Q8.7. The prototype ideal and the no-proper-Fσ-extension criterion are classical; the precise requested distinction uses the arbitrary row-counting submeasure, which need not be lower semicontinuous. At the 2026-12-28 source check the v2 original still listed the question. Exact source/number/terminology searches and available WRS paper/answer indices found no directly matching answer; the priority search is bounded. The source's other Q8.3 has later relevant results (HRRSU v2 Theorem 3.5 on Fubini sums of Nikodym ideals) and is not counted as an additional new proof here.
