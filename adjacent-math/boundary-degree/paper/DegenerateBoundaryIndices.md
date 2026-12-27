# Degenerate boundary indices: insufficient local data and two normalizations at the origin

Candidate answers to Nguyen Nhat Huy–Doan Quang Tien, [Question 3(a),(b), arXiv:2612.41146v1, p.41](https://arxiv.org/pdf/2612.41146v1#page=41). We use the index i(f,b)=deg(f−ε id,int C∩B(b,r),0) of Remark 8.22, which assumes a continuous map f satisfying the boundary sign condition, finitely many zeros and f(0)≠0. The proposed data in (a) are insufficient even with smooth maps and a smooth convex body. In (b) outward regularization always gives an index sum, and at a smooth origin a different inward regularization gives a distinct sum. The normalization must be specified. The source says its questions arose during its investigation and does not assert that they are all historical open problems.

## 1. A counterexample to a formula depending only on the specified data in Q3(a)

We construct smooth planar maps with the same entire boundary values and the same radial scalar function ⟨z,f(z)⟩ near a degenerate boundary zero b, but different i(f,b).

Let h(t)=exp(−1/t²) for t>0 and zero otherwise, and let φ(y)=0 for |y|≤1, and
    φ(y)=∫₀^{|y|−1} (|y|−1−t) h(t) dt
otherwise. This is smooth, even, convex and tends to infinity as |y|→∞. Define C by (2x−1)²+φ(y)≤1. It is a compact convex body with smooth boundary: away from x=1/2 the level function has nonzero x derivative, at x=1/2 on the level φ(y)=1 its y derivative is nonzero. It contains the flat portions x=0 and x=1 for |y|≤1, so the origin and b=(1,0) are smooth boundary points.

Near b put z=(1−s,t), with interior s>0, and write J(z₁,z₂)=(-z₂,z₁). Set q=s(s²−t²), T₁=t, T₂=t+2s and
    f_i(z)=q z + T_i Jz.
Both have only the zero b in a small neighborhood: q=0 forces s=0 or t=±s, and either T_i=0 then forces s=t=0. Both are degenerate since dq vanishes at zero. Along s=0 their boundary values are identical t Jz and the complete radial scalar germ is
    ⟨z,f_i(z)⟩=q||z||².
In particular all of the boundary tangential information and normal behavior of this scalar function agree.

Zeros of f_i−ε z near b are precisely q=ε, T_i=0 because (z,Jz) is a basis there. For i=1 there is exactly one interior zero s=ε^(1/3), t=0, which is regular: in (s,t) coordinates the determinant of (q,T₁) is 3s²>0, the target frame (z,Jz) is positively oriented and the change (s,t)↦(1−s,t) reverses orientation. Therefore its local degree is −1. For i=2, t=−2s forces q=−3s³≤0 for s≥0, so there is no interior zero and the degree is zero.

To realize these germs under all original global hypotheses, set
    f₀(x,y)=(1−x²−2y, x(2−y)).
The radial scalar is x(1−x²−y²), which is nonpositive on ∂C: it is zero on the left flat face, −y² on the right flat face, and nonpositive elsewhere since |y|>1. Its only zero in C is (0,1/2); f₀(0)=e₁. Let χ be a common smooth cutoff supported in a small neighborhood of b and equal to one on a smaller one, with χ between 0 and 1. Replace f_i by χ f_i+(1−χ) f₀. The boundary sign is preserved and the two boundary maps agree everywhere. No extra boundary zeros occur: in the modified boundary region x=1, t≠0, if χ<1 the radial scalar is strictly negative, while if χ=1 the vector tJz is nonzero. Near b and near (0,1/2) the zero sets are already finite. Any remaining zero set is a compact subset of the interior, disjoint from the two protected neighborhoods. To make the remaining zeros finite, choose a smooth interior bump β supported away from those neighborhoods and the boundary and identically one on an open neighborhood of this compact set. For a sufficiently small generic constant perturbation βu, all its additional zeros lie where β=1 (use the positive minimum of the old norm on the compact set outside that open neighborhood); Sard's theorem gives regular zeros there, hence finitely many by compactness. Do this separately for the two maps. None of the relevant data or the computed local indices has changed.

This disproves determination by the two kinds of data requested in Q3(a), even if one is given the entire shared boundary restriction, not just the index of its tangential part.

## 2. Q3(b): index sums when f(0)=0

Let C be an arbitrary convex body with 0∈∂C, f satisfy the sign condition and have finitely many zeros, now including 0. Choose a nonzero vector v in the outward normal cone N_C(0). For ε>0 define
    f_ε^out(x)=f(x)+εv−εx.
For x≠0 on the boundary the scalar product with x is strictly negative, since ⟨x,v⟩≤0, and at the origin f_ε^out(0)=εv≠0. Thus Remark 8.22's local degree construction is applicable to this perturbation: for each original zero b take a small ball isolating it and define
    i_out(f,b)=deg(f_ε^out,int C∩B(b,r),0)
for sufficiently small ε. On the spherical portion of each local boundary the norm of f is bounded away from 0, and on ∂C the perturbed field never vanishes. Homotopy invariance and excision therefore give independence of r and sufficiently small ε. The result is also independent of v≠0 in N_C(0): the normal cone is pointed because C has nonempty interior, and the segment between two nonzero such v never contains zero, so the interpolation of perturbations is boundary-nonvanishing. At any b≠0 this regularization agrees in index with the unshifted f−ε id, via an interpolation with εtv, since its isolating neighborhood avoids 0 and the boundary sign there is strict.

By source Corollary 8.8 applied to f_ε^out, the total degree is 0, since its value at 0 is a nonzero member of N_C(0). Additivity gives
    Σ_b i_out(f,b)=0.
In particular i_out(f,0)=−Σ_{b≠0} i(f,b).

If 0 is a smooth boundary point, there is a second normalization. Let a be the inward unit normal and define on the boundary 
    H(x)=a−max(0,⟨a,x/||x||⟩) x/||x||  (x≠0),  H(0)=a.
This is continuous at 0: limiting directions of the smooth boundary lie in its tangent hyperplane, as follows from the source's tangent-cone lemma. It satisfies ⟨x,H(x)⟩≤0 everywhere on the boundary. Extend H continuously to C (componentwise Tietze). Now f_ε^in=f+εH−ε id has strictly negative sign away from the origin, f_ε^in(0)=εa∉N_C(0), and no boundary zeros. The same independent small-ε/local-radius index construction works, and the total degree is (-1)^n by Corollary 8.8. At every b≠0 the index again agrees with the unshifted perturbation by the same homotopy argument. Therefore
    Σ_b i_in(f,b)=(-1)^n,   i_in(f,0)−i_out(f,0)=(-1)^n.
These are well-defined regularization conventions, not a claim that the original singular prescription with f(0)=0 automatically produces a normalization-independent index.

The elementary perturbation and classical degree ingredients are credited to the original Remark 8.22 and Corollary 8.8. Source-specific priority searches did not reveal these local counterexamples or regularized formulas. Both statements are candidate answers, pending expert review.
