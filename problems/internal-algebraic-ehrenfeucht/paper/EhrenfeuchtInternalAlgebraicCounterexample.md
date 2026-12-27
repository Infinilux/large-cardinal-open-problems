# Internally finite algebraicity does not imply Ehrenfeucht discernibility

**Problem.** Gunter Fuchs, Victoria Gitman and Joel David Hamkins, *Ehrenfeucht's lemma in set theory*, [arXiv:1501.01918v1](https://arxiv.org/abs/1501.01918), Question 4.12, at the end of Section 4; also p. 12 of the [author-hosted manuscript](https://victoriagitman.github.io/files/EhrenfeuchtLemma.pdf). Published as *Notre Dame Journal of Formal Logic* 59 (2018), 355–370, [DOI 10.1215/00294527-2018-0007](https://doi.org/10.1215/00294527-2018-0007). The preprint asks whether the equality \(\mathrm{OD}^M=\mathrm{OA}_{\rm int}(M)\) implies \(\mathrm{AEL}_{\rm int}(\mathrm{OA}_{\rm int}(M),\varnothing,\varnothing)\).

**Answer:** No, assuming consistency of ZFC. In fact every consistent first-order extension of ZFC + \(V=\mathrm{HOD}\) has a model giving a counterexample.

## Proof

We use the authors’ distinction from the beginning of Section 4 and Definition 4.8: \(b\) is internally algebraic over \(a\) if \(b\) belongs to a set definable from \(a\) which the model \(M\) regards as finite; it need not be externally finite. For \(\mathrm{AEL}_{\rm int}(A,\varnothing,\varnothing)\), the conclusion is parameter-free discernibility of any distinct \(a\in A\) and \(b\) internally algebraic over \(a\).

Let \(T\) be any consistent theory extending ZFC + \(V=\mathrm{HOD}\) in the pure language of set theory. Such a theory exists if ZFC is consistent, since ZFC + \(V=L\) is consistent relative to ZFC. Add two new constant symbols \(a,b\) and consider
\[
 T^*=T\cup\{a,b\in\omega,\ b<a\}
  \cup\{\varphi(a)\leftrightarrow\varphi(b):
        \varphi(x)\text{ a parameter-free first-order formula}\}.
\]
Here the last collection is a metatheoretic scheme over the usual (externally finite) formulas, not an assertion about internal satisfaction of the whole universe.

Fix any finite subtheory of \(T^*\). Choose a model \(N\models T\). Of the equivalences in the finite subtheory let the relevant formulas be \(\varphi_1(x),\dots,\varphi_k(x)\). The elements of \(\omega^N\) have at most \(2^k\) distinct external truth vectors
\[
 (\mathbf 1_{N\models\varphi_1(n)},\dots,
  \mathbf 1_{N\models\varphi_k(n)}).
\]
Among the \(2^k+1\) distinct interpretations in \(N\) of the standard natural numbers from zero through \(2^k\), two have the same vector. Interpret \(a\) as the larger and \(b\) as the smaller of this pair. This satisfies the finite subtheory. Compactness therefore gives \(M\models T^*\); we now forget the added constant symbols while retaining their two interpretations.

We have
\[
 M\models a,b\in\omega\text{ and }b<a,
 \qquad
 \operatorname{tp}^M(a)=\operatorname{tp}^M(b).
\]
The equality of types is in the original pure language, exactly what Definition 4.8 uses. In particular neither natural number can be standard, since each standard natural number is individually definable without parameters in every model of ZFC.

Since \(M\models V=\mathrm{HOD}\), every element of its universe is ordinal definable in the external sense as well. To see the latter explicitly in a nonstandard model, the standard definable set-like global well-order of HOD enumerates each element by an ordinal parameter of \(M\). Hence \(\mathrm{OD}^M=M\). An ordinal-definable element belongs to an ordinal-definable singleton, so
\[
 \mathrm{OA}_{\rm int}(M)=\mathrm{OD}^M=M.
\]
In particular \(a\in\mathrm{OA}_{\rm int}(M)\).

Now the von Neumann ordinal \(a\) itself is an internally finite set, definable from \(a\) by the formula \(z=a\). The ordinal inequality \(b<a\) says exactly that \(b\in^M a\). Thus \(b\) is internally algebraic over \(a\) with no additional parameters. Yet the two elements are distinct and have identical complete parameter-free types. They witness
\[
 \neg\mathrm{AEL}_{\rm int}
       (\mathrm{OA}_{\rm int}(M),\varnothing,\varnothing).
\]
This is the desired counterexample. \(\square\)

## Why the distinction matters

The set \(a\) contains all the standard natural numbers of \(M\), so it is externally infinite. The argument does not contradict the paper's Theorem 2.1 on uniquely definable elements or Lemma 4.9 on external algebraicity. Nor does it contradict Lemma 4.11 with ordinal parameters available for discernibility, since here the ordinal parameter \(a\) would distinguish the two elements. The question has no standardness restriction; the discussion immediately preceding Lemma 4.11 expressly notes that internal and external finiteness can differ in omega-nonstandard models. No claim about \(\omega\)-standard models is made.

The question and definitions were independently checked in both the arXiv version and the author-hosted manuscript. The [2019 discussion on Hamkins's publication page](https://jdh.hamkins.org/ehrenfeuchts-lemma-in-set-theory/) asks for clarification of Q4.12 but does not give an answer. Search of publicly indexed literature, Hexagon, aiXiv and downloaded WRS answer/paper indices (2026-12-27) found no matching counterexample. The published DOI landing page was identified but its publisher PDF was not accessible in this review; the question number refers to the public author manuscript. This is a limited precedence check and a paper argument for independent review.

Direct Hexagon catalog checks on 2026-12-27 for `Ehrenfeucht algebraicity`, `Fuchs Gitman Hamkins`, and `1501.01918` each returned zero matching works. This AI-assisted argument is a candidate pending independent human review.
