# Density of independent and total domination roots

We answer [Shao–Zhao, *Connected Domination Polynomials: Roots and Determining Power*, Open Problems 1 and 2 in §6.2](https://arxiv.org/pdf/2609.06569v6#page=19). Both sets of complex roots are dense in \(\mathbb C\), and in both cases the real roots are dense in \((-\infty,0]\). Connected graphs suffice; for total domination even connected bipartite graphs suffice. As usual, roots of identically zero polynomials are excluded.

## 1. Independent domination

An independent dominating set of a complete multipartite graph must lie in one part and must contain that entire part: no omitted vertex in the same part has a neighbor in the set. Conversely every full part is an independent dominating set. Thus a complete multipartite graph with \(a\) parts of size 1 and \(b\) parts of size \(n+1\), for positive integers \(a,b,n\), has independent domination polynomial
\[
D_i(x)=x(a+b x^n).
\]
All \(n\)-th roots of every negative rational are therefore realized. For a target \(z\ne0\), let \(n\to\infty\), choose a rational \(r_n\) between \(|z|^n\) and \(2|z|^n\), and choose the closest in argument among the \(n\)-th roots of \(-r_n\). The moduli tend to \(|z|\) since \(2^{1/n}\to1\), and the angular discrepancy is at most \(\pi/n\). Zero itself is a root. Taking \(n=1\) realizes every negative rational as a real root; no positive real number can be a root of a nonzero polynomial with nonnegative coefficients.

## 2. Total domination

For a graph \(G\) without isolated vertices, write \(D_t(G,x)\) for the polynomial counting total dominating sets, where every vertex, including any selected vertex, must have a selected neighbor. Replace each vertex of \(G\) by an independent set of size \(N\) and each edge by all cross edges between its two parts; call the blow-up \(G[\overline K_N]\). An occupied part contributes any nonempty subset, and the set of occupied parts must be a total dominating set of \(G\), since the blown-up parts are independent. Therefore
\[
D_t(G[\overline K_N],x)=D_t(G,(1+x)^N-1).
\tag{1}
\]
This uses edgeless parts, not clique parts. If \(w\) is a total domination root, (1) realizes all roots of \((1+x)^N=1+w\).

To supply suitable roots \(w\), let \(B(H)\) be the incidence graph of an ordinary graph \(H\) without isolated vertices. Its sides consist of the vertices and edges of \(H\), with incidences as adjacencies. The selected original vertices must meet every original edge, and the selected original edges must cover every original vertex. These two choices are independent and therefore the vertex-cover polynomial of \(H\) is a factor of \(D_t(B(H),x)\). The vertex-cover polynomial is \(x^{|V(H)|}I(H,1/x)\), where \(I\) counts independent sets. In particular every nonzero root \(t\) of \(I(H,t)\) gives the total domination root \(w=1/t\).

- For \(H=K_m\), \(m\ge2\), \(I(H,t)=1+mt\) gives \(w=-m\). The translated roots \(1+w=1-m<0\) have unbounded modulus.
- For even \(m\ge2\), let \(H\) be the join of \(m\) disjoint edges with one additional \(K_2\). An independent set is supported on one side of the join, so \(I(H,t)=(1+2t)^m+2t\). At \(-1\) this is \(-1\); at \(-1-1/m\) it equals \((1+2/m)^m-2-2/m>0\), by Bernoulli's inequality for \(m>2\) and direct evaluation for \(m=2\). There is a real root \(t_m\) between the two points. Consequently the positive translated roots \(1+1/t_m\) tend to zero.

For a complex target \(x\), use the coordinate \(z=1+x\). If \(0<|z|<1\), use the translated seeds of modulus tending to zero, and if \(|z|>1\), use those of modulus tending to infinity. In either case, for a seed \(y\) choose \(N\) nearest to \(\log |y|/\log|z|\). Then \(N\to\infty\) and \(|y|^{1/N}\to|z|\); among the \(N\) solutions of \(z'^N=y\), some argument differs from that of \(z\) by at most \(\pi/N\). For \(|z|=1\) use the seed \(1\) obtained from the total domination root \(0\); for \(z=0\) the small seeds already suffice. Each seed graph \(H\) used above is connected; its incidence graph is connected bipartite, as is any independent blow-up with \(N\ge1\).

For real \(x\le0\), one can keep the approximating roots real. When \(-1<z<1\) and \(z\ne0\), approximate its modulus by even roots of the small positive seeds and choose the appropriate sign. When \(z<-1\), approximate it by odd roots of the negative outer seeds. Restricting \(N\) to either parity changes its rounding error by only a bounded amount, preserving the limit. The seed 1 realizes \(z=\pm1\), and \(z=0\) is a limit as above. Again no positive real number is a root. \(\square\)

**Alternative using prior density of independence roots.** [Brown–Hickman–Nowakowski](https://jasonibrown.com/pdfs/locatingIndepRoots.pdf) already established both density assertions for the ordinary independence polynomial. It is multiplicative over connected components, so each root other than \(-1\) comes from a connected graph with at least two vertices. The vertex-cover factor above transfers these roots by \(t\mapsto1/t\). Inversion of the corresponding dense sets thus gives both density claims for total domination even on once-subdivided connected graphs, without the blow-up. This uses the known density of ordinary independence roots, not independent domination roots.
