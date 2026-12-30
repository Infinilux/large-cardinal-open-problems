# Ball covering number can increase in a hyperplane: a sharp general construction

**Status:** complete affirmative answer to Question 3.36 (Question 3.32 in v1) of Ankan Mishra, Kallol Paul, Debmalya Sain and Shamim Sohel, *On the Ball Covering Property of L(X,Y)*, arXiv:2607.10353v2, PDF p. 23, https://arxiv.org/pdf/2607.10353v2#page=23. Independent mathematical and literature checks passed; external peer review and Lean formalization pending.

Write b(X) for the least number of open balls not containing the origin whose union covers the unit sphere of a real finite-dimensional normed space X, as in Definition 1.1 of the source. (The constructions below in fact always use radius strictly smaller than the norm of each center.)

The source asks whether a finite-dimensional X can contain a subspace Y with b(Y)>b(X). We prove a stronger sharp result.

## Theorems

1. Every n-dimensional real normed space Y is isometric to a norm-one complemented hyperplane in some (n+1)-dimensional real normed space X with b(X)=n+2, the smallest possible in that ambient dimension.
2. In particular, for every n≥3 one may take Y=ℓ∞^n. Then b(Y)=2n but b(X)=n+2, so b(Y)−b(X)=n−2. This difference is the largest possible for an n-dimensional proper subspace, and can be arbitrarily large.
3. In a fixed ambient dimension d≥4, the largest possible increase is d−3, attained for a norm-one complemented hyperplane. There is no increase in ambient dimension at most three. The minimum-dimensional example has dim X=4 and dim Y=3, with 5 and 6 balls respectively.

## 1. A useful lower bound

Any open ball B(c,r) avoiding the origin has r≤||c|| and c≠0. Choose a norming functional f of norm one with f(c)=||c||. If x lies in that ball then f(x)>0, since f(x)≥||c||−||x−c||>0.

If d-dimensional X were covered on its sphere by m≤d such balls, their norming functionals f_1,...,f_m would have to cover the sphere by their strictly positive halfspaces. But if they did not span X*, their common kernel would contain a nonzero vector. If they span and m≤d they are a basis, so there exists a nonzero vector on which all f_i take the value −1. Either case yields a unit vector outside every such halfspace. Thus b(X)≥d+1. The general upper bound b(X)≤2d is classical (Cheng, cited in the source, p. 3); it also follows by choosing d linearly independent exposed points of the dual ball and their negatives, using the standard exposed-functional ball-cover argument.

## 2. The norm on the ambient space

Let n≥2 and Y be an arbitrary real n-dimensional normed space. Choose a basis y_1,...,y_n with dual basis f_1,...,f_n. Take a positive ε so small that every functional in the following list has dual norm at most one:

q_i=ε f_i  (1≤i≤n−1),
q_n=−ε Σ_{i=1}^{n−1} f_i,
q_{n+1}= ε f_n,
q_{n+2}=−ε f_n.

On X=Y⊕R define

||(y,t)||_X = max(||y||_Y, max_{1≤j≤n+2}|t+q_j(y)|).

This is a norm because it is a maximum of seminorms whose common kernel is zero. Since ||q_j||≤1, at t=0 it equals ||y||_Y. Therefore Y embeds isometrically as the hyperplane Y×{0}. The projection (y,t)↦(y,0) is norm one, as its norm at (y,t) is ||y||_Y≤||(y,t)||_X, with equality for nonzero points of the hyperplane.

For n=1 take the Euclidean plane, which admits an isometric norm-one complemented line and has b=3. Thus we only need the following proof for n≥2.

## 3. A positively spanning family of exposed functionals

Use the n+2 signed norming functionals

v_j=(q_j,1) for 1≤j≤n,
v_j=−(q_j,1) for j=n+1,n+2,

where a pair acts on (y,t) by q(y)+t. They lie in the dual unit ball by the norm's definition.

Each has an explicitly exposed primal direction. For j<n choose (y_j,T); for j=n choose (−Σ_{i<n}y_i,T); for j=n+1 choose (−y_n,−T); and for j=n+2 choose (y_n,−T). Here T is a common sufficiently large positive number. Indeed for the first n, the designated q_j is the unique maximum of all q-functions on its stated y-vector, by dual-basis evaluation. For the last two, the designated q_j is uniquely minimal. Large positive or negative T ensures every t+q_i(y) has the corresponding sign and its absolute value dominates ||y||_Y. Normalize each stated vector to a unit vector s_j in X. Then v_j(s_j)=1 and all other signed functionals ±(q_i,1) have value strictly less than one at s_j. Also every functional (g,0) with ||g||≤1 in Y* has value at most ||the Y-component of s_j||_Y<1. Thus each v_j has a uniform positive support gap at s_j against all other functionals used to define the norm, including the latter full dual ball.

The selected family spans X*: differences among the first n functionals span f_1,...,f_{n−1}, their average yields the t-coordinate functional, and the difference of the last two spans f_n. Moreover there is a strictly positive linear relation

(1/n)Σ_{j=1}^n v_j +(1/2)(v_{n+1}+v_{n+2})=0.

The first sum is exactly the t-coordinate functional, and the second its negative. Therefore if every v_j(z)≤0, the relation forces them all to vanish, and spanning forces z=0. By compactness of the unit sphere of X and continuity we obtain

η=min_{||z||_X=1} max_j v_j(z)>0.

## 4. Explicit off-origin balls

Let W be the norming family consisting of the finitely many signed (q_i,1), together with all (g,0) for g∈Y* of dual norm at most one. The norm is the supremum of the evaluations by W. From the exposure check and finiteness of the number of chosen s_j, there is a common γ>0 such that w(s_j)≤1−γ for every w∈W other than v_j. Choose a large number R satisfying R>η/2 and Rγ>1+η/2.

For any unit vector z, choose an index j for which v_j(z)≥η. We show that ||Rs_j−z||_X<R−η/2. For w=v_j,

v_j(Rs_j−z)=R−v_j(z)≤R−η<R−η/2.

For all other w∈W, because |w(z)|≤1,

w(Rs_j−z)≤R(1−γ)+1<R−η/2.

The bounds are uniform over all such w, hence taking the supremum gives the strict norm inequality. It follows that the n+2 open balls B(Rs_j,R−η/2) cover the unit sphere. Since ||Rs_j||=R and the radius is smaller, none contains zero. The lower bound of §1 in dimension n+1 proves b(X)=n+2.

## 5. Sharp increase and smallest counterexample

For Y=ℓ∞^n, the ball covering number is exactly 2n. For the lower bound consider the 2n face centers ±e_i. In any ball B(c,r) avoiding zero, let j be a coordinate where |c_j|=||c||∞. Every ±e_i with i≠j has distance from c at least ||c||∞≥r, and the one of ±e_j whose sign is opposite to c_j has distance strictly larger. Thus each ball contains at most one of these 2n points. For the upper bound B(±2e_i,3/2) covers the sphere, since every unit vector has at least one coordinate equal to ±1, and its distance to the corresponding ±2e_i is at most one.

Apply §§2–4 with this Y. Then b(Y)=2n and b(X)=n+2. If n≥3 the former is strictly greater. Conversely any proper subspace Y of dimension n of X of dimension d≥n+1 satisfies b(Y)−b(X)≤2n−(d+1)≤n−2 by §1. This proves optimality for a fixed subspace dimension. If ambient d is fixed, then n≤d−1 and the difference is at most d−3; our norm-one complemented hyperplane attains this when d≥4. For d≤3 the maximal possible difference is nonpositive.

Therefore the original existence question is answered positively, with exact quantitative optimality and the stronger universal isometric embedding statement.
