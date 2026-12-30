# McNulty's four-state automatic algebra is not dualizable

**Scope.** This answers the specific diagram question in [McNulty, *A juggler's dozen of easy problems*, §2, pp. 23–25](https://doi.org/10.1007/s00012-015-0333-4) ([author's PDF, diagram](https://www.researchgate.net/profile/George-Mcnulty/publication/280590945_A_juggler%27s_dozen_of_easy_problems/links/56fd97d208ae650a64f55095/A-jugglers-dozen-of-easy-problems.pdf#page=7)). With states labeled \(p,q,r,s\) clockwise from the left, the arrows \(a,b,c\) advance by \(1,2,3\) steps respectively. The table on p. 24 prints \(qc=a\), but the diagram gives \(qc=p\); the printed output is a letter, contrary also to the definition of an automatic algebra. We use the diagram. The different three-state example on p. 24 and the general classification are not at issue.

**Theorem.** The algebra \(M\) on the disjoint union of \(Q=\mathbb Z/4\), \(\{a_1,a_2,a_3\}\), and \(\{\bot\}\) with \(t a_d=t+d\) for \(t\in Q\), and all other products \(\bot\), is not dualizable.

**Proof.** Apply the non-dualizability criterion of [Bentz–Davey–Pitkethly–Willard, Lemma 7.1](https://arxiv.org/pdf/1210.1475#page=23) with \(\nu=1\). It requires a subalgebra \(A\) of a power of \(M\) and an infinite \(A_0\subseteq A\). Every homomorphism \(A\to M\) must have exactly one fiber on \(A_0\) of size greater than one. The tuple formed from each coordinate projection's unique infinite fiber value on \(A_0\) must not belong to \(A\).

Take \(A\subseteq M^{\mathbb N}\) to consist of:
- the constant \(\bot\)-tuple;
- state tuples \(v\) eventually equal to \(t\in Q\) and satisfying \(\sum_i(v(i)-t)=1\) in \(\mathbb Z/4\);
- letter tuples \(w_\eta=(a_{2+\eta(i)})_i\), where \(\eta\) is finitely supported, takes values in \(\{-1,0,1\}\), and \(\sum_i\eta(i)=0\) in \(\mathbb Z/4\).

Only a state tuple times a letter tuple can yield anything other than the constant \(\bot\)-tuple. That product has tail \(t+2\) and the deviations sum to \(1+0=1\), so \(A\) is closed. Put \(v_i=e_i\), the state tuple with state \(1\) at \(i\) and state \(0\) elsewhere, and let \(A_0=\{v_i:i\in\mathbb N\}\). The projected infinite fibers select the constant state-\(0\) tuple, omitted from \(A\) because its deviation sum is \(0\).

Fix \(h:A\to M\). Write \(w_0\) for the constant \(a_2\)-tuple. The identity \((v_i w_0)w_0=v_i\) shows that \(h(v_i)\) is a state or \(\bot\), not a letter. For \(i\ne j\), direct coordinatewise evaluation gives
\[
(v_i w_{e_j-e_i})w_0=v_j. \tag{1}
\]
Here \(e_j-e_i\) denotes the integer-valued difference of the indicator tuples. Thus if any \(h(v_i)=\bot\), all \(h(v_j)=\bot\), and the fiber condition holds. In the other case all these images are states. The double application of \(w_0\) then forces \(h(w_0)=a_2\), the only allowed letter with twice its step equal to \(0\). Similarly, applying any \(w_\eta\) four times on the right returns \(v_i\); since \(h(v_i)\) is a state, this forces \(h(w_\eta)\) to be a letter. Write \(d(\eta)\in\{1,2,3\}\) for its step. With \(x_i=h(v_i)\in Q\), equation (1) gives
\[
d(e_j-e_i)=2+x_j-x_i.
\]
In particular no pair of images differs by \(2\).

If two different state fibers each had size at least two, choose distinct indices \(i_1,i_2\) in the first and \(j_1,j_2\) in the second. Let \(\delta=x_{j_1}-x_{i_1}=x_{j_2}-x_{i_2}\in\{1,3\}\), and \(\eta_s=e_{j_s}-e_{i_s}\) for \(s=1,2\). The supports are disjoint, so \(w_{\eta_1+\eta_2}\) belongs to \(A\). At every coordinate the total shift in the following identity is \(2+\eta_1+\eta_2\) modulo \(4\):
\[
v_i w_{\eta_1+\eta_2}=\big((v_i w_{\eta_1})w_{\eta_2}\big)w_0.
\]
Taking \(h\) and subtracting \(x_i\) gives \(d(\eta_1+\eta_2)=(2+\delta)+(2+\delta)+2=0\) in \(\mathbb Z/4\), contradicting the absence of a zero-step letter. Finiteness of \(M\) gives an infinite fiber, and there is no other fiber of size greater than one. Both conditions of the criterion hold. \(\square\)
