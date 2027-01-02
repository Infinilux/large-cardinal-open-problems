# 集合论、选择公理、强迫与基数不变量

[小题狂做](https://github.com/Infinilux/xiaoti-kuangzuo/blob/main/README.md) · [核验范围](https://github.com/Infinilux/xiaoti-kuangzuo/blob/main/research-audits/branch-review/README.md) · [按题号找定理](https://github.com/Infinilux/xiaoti-kuangzuo/blob/main/research-audits/branch-review/questions.md) · [来源 c16d987d03](https://github.com/Infinilux/xiaoti-kuangzuo/commit/c16d987d036a9379445fc74acd3263606625de05)

此分支供按领域浏览。研究文件与来源提交逐字一致。请在主库修改原件，保留本分支的独立历史。跨领域条目和公共工程链接到主库。

收录 **138** 个主题条目，另有 14 个跨领域入口。一行代表一个目录或一份独立稿件。标题取自其中一份材料，源码数量只用于定位。

Gilton 加强稿来源：[d10aa67](https://github.com/Infinilux/xiaoti-kuangzuo/commit/d10aa678cdf307ec6e267f2aa937920a8e490910)。

最新增补来源：[525a0b8](https://github.com/Infinilux/xiaoti-kuangzuo/commit/525a0b86792bb0f56638ca73bbc87616281e42c5)。


Goldberg Q9.5 部分稿来源：[a05fdad](https://github.com/Infinilux/xiaoti-kuangzuo/commit/a05fdada5c949702d469b7246861c51e028db84c)。

## 按问题查找

| 问题 | 范围 | 入口 |
|---|---|---|
| [Goldberg Q9.5 · 局部 Lindenbaum 编码界](problems/goldberg-q95-local-coding-bound) | 纸稿 · 条件部分，首次失败为高共尾极限基数；独审 2.96/5 | [PaperProof.md](problems/goldberg-q95-local-coding-bound/PaperProof.md) |
| [Erdős #598 · 次紧致省色上界](problems/erdos598-subcompact-upper) | 纸稿 · 一致性上界与闭合 Chang 型，非精确强度；4.04/5待定 | [PaperProof.md](problems/erdos598-subcompact-upper/PaperProof.md) |
| [Gilton Q6.1/Q6.3 · 一不可达上界及 Q6.6 局部加强](problems/gilton-mahlo-pcf-tukey-separation) | 同一贡献加强，非 Q6.6 全解；独评 3.44/5 | [SuslinStrongSpectrum.md](problems/gilton-mahlo-pcf-tukey-separation/SuslinStrongSpectrum.md) |
| [Uribe-Zapata Q3.25 · 分裂数余共尾归约失败的精确强度](problems/uribe-zapata-q325-splitting-exact-consistency) | 纸稿 · 与 ¬SCH 等相容 | [PaperProof.md](problems/uribe-zapata-q325-splitting-exact-consistency/PaperProof.md) |
| [BNU Q1.5 · SCH 失败与驻集反射的有界次紧致上界](problems/bnu-sch-reflection-subcompact-gaps) | 纸稿 · 范围内强度改善 | [PaperProof.md](problems/bnu-sch-reflection-subcompact-gaps/PaperProof.md) |
| [Benhamou Q3.16 · 奇异点谱与 SCH 精确等价](problems/benhamou-point-spectrum-sch-equivalence) | 纸稿 · 完整相对否定 | [PaperProof.md](problems/benhamou-point-spectrum-sch-equivalence/PaperProof.md) · [SSH 等价](problems/benhamou-point-spectrum-sch-equivalence/PseudopowerEquivalence.md) |
| [Gitik Q4 · 精确与模小集合超滤子特征数相等](problems/gitik-exact-modulo-small-ultrafilter-character) | 纸稿 · 完整 ZFC 肯定 | [PaperProof.md](problems/gitik-exact-modulo-small-ultrafilter-character/PaperProof.md) |
| [Gilton Q6.1、Q6.3 · Mahlo 下 PCF 与强 Tukey 谱分离](problems/gilton-mahlo-pcf-tukey-separation) | 纸稿 · 完整相对否定 | [PaperProof.md](problems/gilton-mahlo-pcf-tukey-separation/PaperProof.md) · [Q6.4](problems/gilton-mahlo-pcf-tukey-separation/StrongSpectrumAboveSupremum.md) · [渐进集强化](problems/gilton-mahlo-pcf-tukey-separation/ProgressiveStrongSpectrum.md) |
| [Eisworth Q2 · 双参数伪幂谱有限性（有限后继块）](problems/eisworth-pseudopower-finite-successor-blocks) | 纸稿 · ZFC 特定范围 | [PaperProof.md](problems/eisworth-pseudopower-finite-successor-blocks/PaperProof.md) · [覆盖数补充](problems/eisworth-pseudopower-finite-successor-blocks/CoveringGapSupplement.md) |
| [Abelian Nielsen–Schreier 与选择公理](problems/abelian-nielsen-schreier-choice) | 已有分段检查 | [AbelianTorsionBasisCheck.lean](https://github.com/Infinilux/xiaoti-kuangzuo/blob/main/research-audits/AbelianTorsionBasisCheck.lean) |
| [Brendle–Hrušák–Parente Q3.16](problems/random-algebra-almost-refinement) | 条件推理 | [RandomPart.equivalence](https://github.com/Infinilux/xiaoti-kuangzuo/blob/main/research-audits/lean-preprint-cores/Cores/Tukey.lean#L139) |
| [Enayat–Hamkins Remark 3.8](problems/definable-ordinal-pair-partition-failure) | 条件推理 | [OrdinalColouring.remark38 / OrdinalColouring.both_colours](problems/definable-ordinal-pair-partition-failure/lean/OrdinalColouring.lean#L389) |
| [约化随机代数的分裂数、收割数](problems/random-algebra-almost-refinement) | 条件推理 | [RandomPart.Coin.reduced_power](https://github.com/Infinilux/xiaoti-kuangzuo/blob/main/research-audits/lean-preprint-cores/Cores/ReducedPower.lean#L80) |

## 原论文问题 · 112

| 研究材料 | 目录与源码 |
|---|---|
| [A bound on the first possible failure of local Lindenbaum coding](problems/goldberg-q95-local-coding-bound/PaperProof.md) | [目录](problems/goldberg-q95-local-coding-bound) · 纸稿（条件部分） |
| [Exact consistency strength of failure of splitting reduction at uncountable cofinality](problems/uribe-zapata-q325-splitting-exact-consistency/PaperProof.md) | [目录](problems/uribe-zapata-q325-splitting-exact-consistency) · 纸稿 |
| [Simultaneous stationary reflection and failure of SCH from bounded subcompactness](problems/bnu-sch-reflection-subcompact-gaps/PaperProof.md) | [目录](problems/bnu-sch-reflection-subcompact-gaps) · 纸稿（部分解） |
| [Singular-cardinal arithmetic exactly controls a point-spectrum question](problems/benhamou-point-spectrum-sch-equivalence/PaperProof.md) | [目录](problems/benhamou-point-spectrum-sch-equivalence) · 纸稿 |
| [Exact and modulo-small character of every uniform ultrafilter coincide](problems/gitik-exact-modulo-small-ultrafilter-character/PaperProof.md) | [目录](problems/gitik-exact-modulo-small-ultrafilter-character) · 纸稿 |
| [Separating the strong Tukey spectrum from possible cofinalities in a constructible Mahlo model](problems/gilton-mahlo-pcf-tukey-separation/PaperProof.md) | [目录](problems/gilton-mahlo-pcf-tukey-separation) · 纸稿 |
| [Finiteness of the two-parameter pseudopower spectrum for finitely many successor blocks](problems/eisworth-pseudopower-finite-successor-blocks/PaperProof.md) | [目录](problems/eisworth-pseudopower-finite-successor-blocks) · 纸稿（部分解） |
| [A Cantor family of independent Hausdorff gauge profiles](problems/slaman-independent-gauge-profiles/PaperProof.md) | [目录](problems/slaman-independent-gauge-profiles) |
| [A choice-free basis of the countable tensor power of the three-element field](problems/choice-free-infinite-tensor-basis/paper/ChoiceFreeInfiniteTensorBasis.md) | [目录](problems/choice-free-infinite-tensor-basis) |
| [A choice-free topological Banach fixed-point theorem](problems/choice-free-j-contraction/PaperProof.md) | [目录](problems/choice-free-j-contraction) |
| [A complete regular integration space not generated by its Boolean elements](problems/choice-free-integration/paper/SheafCountermodel.md) | [目录](problems/choice-free-integration) |
| [A counterexample to the generalized Ψ-space star-Rothberger implication](problems/star-rothberger-generalized-psi/paper/StarRothbergerLuzin.md) | [目录](problems/star-rothberger-generalized-psi) · [Lean × 5](problems/star-rothberger-generalized-psi/lean) |
| [A diamond for the old ground without a diamond at an inaccessible cardinal](problems/garti-shelah-ground-relative-diamond/PaperProof.md) | [目录](problems/garti-shelah-ground-relative-diamond) |
| [A ground-model Menger filter need not become Hurewicz under its Mathias product](problems/ground-filter-hurewicz-product/PaperProof.md) | [目录](problems/ground-filter-hurewicz-product) |
| [A literature-derived answer to WOAM versus the finite-chain/countable-antichain principle](problems/amorphous-posets-woam/paper/AmorphousPosetsAndWOAM.md) | [目录](problems/amorphous-posets-woam) · [Lean × 3](problems/amorphous-posets-woam/lean-yesmetazfc) |
| [A maximum free family for all finite Tukey products in the Kunen–Paris model](problems/kunen-paris-maximal-tukey-free-family/PaperProof.md) | [目录](problems/kunen-paris-maximal-tukey-free-family) |
| [A non-Tukey-maximal ultrafilter on the random algebra from CH](problems/random-algebra-tukey/paper/MeasureAlgebraCHNonmaximal.md) | [目录](problems/random-algebra-tukey) · [Lean × 1](problems/random-algebra-tukey/lean/MeasureAlgebraCHNonmaximal.lean) |
| [A nonmeagerness lower bound for arbitrary MAD families of vector subspaces](problems/arbitrary-vector-mad-nonmeager/PaperProof.md) | [目录](problems/arbitrary-vector-mad-nonmeager) · [Lean × 1](problems/arbitrary-vector-mad-nonmeager/lean/ArbitraryVectorMAD.lean) |
| [A parameter-free ordinal colouring in every model of ZF](problems/definable-ordinal-pair-partition-failure/PaperProof.md) | [目录](problems/definable-ordinal-pair-partition-failure) · [Lean × 1](problems/definable-ordinal-pair-partition-failure/lean/OrdinalColouring.lean) |
| [A pseudointersection lower bound for the convex bounding cardinal](problems/convex-bounding-cardinal/paper/ConvexBoundingCardinal.md) | [目录](problems/convex-bounding-cardinal) · [Lean × 1](problems/convex-bounding-cardinal/lean/PseudoIntersectionLeBounding.lean) |
| [A reaping-number lower bound for complete Mammen spaces](problems/mammen-reaping-bound/paper/MammenReapingLowerBound.md) | [目录](problems/mammen-reaping-bound) · [Lean × 1](problems/mammen-reaping-bound/lean/MammenReapingBound.lean) |
| [A simultaneous Laver-model consistency theorem for Hausdorff Goldstern principles](problems/goldstern-hausdorff-laver-consistency/paper/PaperProof.md) | [目录](problems/goldstern-hausdorff-laver-consistency) |
| [A small Borel partition of the positive real semiring](problems/positive-real-borel-semiring-partitions/PaperProof.md) | [目录](problems/positive-real-borel-semiring-partitions) |
| [A square can map onto all partitions in ZF](problems/square-surjection-all-partitions/PaperProof.md) | [目录](problems/square-surjection-all-partitions) |
| [A strong-limit first gap in the spectrum of uniform ultrafilters](problems/strong-limit-first-uniform-ultrafilter-gap/PaperProof.md) | [目录](problems/strong-limit-first-uniform-ultrafilter-gap) |
| [A two-pruning characterization of Mathias genericity for trees of filters](problems/tree-prikry-mathias-classification/PaperProof.md) | [目录](problems/tree-prikry-mathias-classification) |
| [A ZF obstruction to the uncountable Blass partition relation](problems/uncountable-blass-branching-type-obstruction/PaperProof.md) | [目录](problems/uncountable-blass-branching-type-obstruction) |
| [Abelian Nielsen–Schreier implies Choice, even for congruence subgroups](problems/abelian-nielsen-schreier-choice/PaperProof.md) | [目录](problems/abelian-nielsen-schreier-choice) · [关联材料](https://github.com/Infinilux/xiaoti-kuangzuo/blob/main/research-audits/branch-review/questions.md#an) |
| [Adding one Cohen real can create an ordinary Kurepa tree](problems/cohen-kurepa-destructibility/PaperProof.md) | [目录](problems/cohen-kurepa-destructibility) |
| [All directed meager-additive scheme ideals have the same Tukey type](problems/meager-additive-scheme/paper/TukeyEquivalence.md) | [目录](problems/meager-additive-scheme) · [Lean × 1](problems/meager-additive-scheme/lean/TukeyEquivalence.lean) |
| [All filters on \(\omega\) have bases smaller than the continuum in the basic Cohen model](problems/free-ultrafilter-wellorderable-bases/paper/BasicCohenSmallFilterBases.md) | [目录](problems/free-ultrafilter-wellorderable-bases) · [Lean × 1](problems/free-ultrafilter-wellorderable-bases/lean-yesmetazfc/WellOrderableUltrafilterNoIteratedCountableCover.lean) |
| [All-forcing correct forcing axioms at \(\omega_1\) do not imply \(0^\sharp\)](problems/goodman-cfa-all-without-zero-sharp/PaperProof.md) | [目录](problems/goodman-cfa-all-without-zero-sharp) |
| [Almost translation invariance and rectangular-band ultrafilters](problems/finitely-additive-almost-translation-invariance/paper/RectangularBandMeasures.md) | [目录](problems/finitely-additive-almost-translation-invariance) · [Lean × 1](problems/finitely-additive-almost-translation-invariance/lean/AlmostTranslationInvariant.lean) |
| [An atomless quotient adding a Canjar ultrafilter without adding reals](problems/canjar-ultrafilter-quotient/PaperProof.md) | [目录](problems/canjar-ultrafilter-quotient) |
| [An Fσ ideal separating non* and its countable-test version](problems/idealized-miller-null/paper/SoleckiSummableJoin.md) | [目录](problems/idealized-miller-null) |
| [An ordinary Ramsey model with a two-bounded bad rainbow coloring](problems/ordinary-ramsey-not-rainbow/PaperProof.md) | [目录](problems/ordinary-ramsey-not-rainbow) |
| [An x-amorphous set in the Bristol model](problems/bristol-x-amorphous/paper/BristolXAmorphous.md) | [目录](problems/bristol-x-amorphous) |
| [Arbitrary doubly ordered sets embed into Dedekind-finite cardinals, but not always into power Dedekind-finite cardinals](problems/doubly-ordered-dedekind-finite-cardinals/PaperProof.md) | [目录](problems/doubly-ordered-dedekind-finite-cardinals) · [Lean × 3](problems/doubly-ordered-dedekind-finite-cardinals/lean-yesmetazfc) |
| [Basic Cohen Model 中 MA(ℵ₀) 失败](problems/basic-cohen-martin-axiom/paper/BasicCohenMartinAxiom.md) | [目录](problems/basic-cohen-martin-axiom) · [Lean × 8](problems/basic-cohen-martin-axiom) |
| [Boolean balance of analytic P-ideals in the Solovay model](problems/boolean-balanced-summable-ideals/PaperProof.md) | [目录](problems/boolean-balanced-summable-ideals) |
| [Boolean compactness does not guarantee an infinite rainbow](problems/bpi-rainbow-ramsey-separation/PaperProof.md) | [目录](problems/bpi-rainbow-ramsey-separation) |
| [Both well-orderable poset dichotomies in the Feferman–Lévy model](problems/feferman-levy-poset-dichotomies/paper/FefermanLevyPosetDichotomies.md) | [目录](problems/feferman-levy-poset-dichotomies) |
| [Bounded-complexity partitions of Borel and coanalytic sets: independence](problems/bounded-borel-partition-independence/paper/BoundedBorelPartitionIndependence.md) | [目录](problems/bounded-borel-partition-independence) |
| [Conditional convergence and divergence of a second positive series on one ideal-small set](problems/conditional-subseries-ideal/paper/ConditionalSubseriesAndDivergentWeight.md) | [目录](problems/conditional-subseries-ideal) · [Lean × 1](problems/conditional-subseries-ideal/lean/ConditionalSubseriesIdeal.lean) |
| [Countable choice is exactly the hypothesis for finite-support \(\mathsf{CCC}_3\) iterability](problems/ccc3-iteration-countable-choice/paper/CCC3IterabilityCountableChoice.md) | [目录](problems/ccc3-iteration-countable-choice) · [Lean × 5](problems/ccc3-iteration-countable-choice/lean-yesmetazfc) |
| [Countable directed completeness of the iterated-Fin filter forcing](problems/shelah-ultrafilter-closed-forcing/paper/ShelahUltrafilterSigmaClosed.md) | [目录](problems/shelah-ultrafilter-closed-forcing) · [Lean × 5](problems/shelah-ultrafilter-closed-forcing/lean) |
| [Countable-support products need not be Tukey suprema](problems/countable-support-tukey-supremum-counterexample/PaperProof.md) | [目录](problems/countable-support-tukey-supremum-counterexample) |
| [Eventual preservation of the well-orderable power-set bound in Gitik's model](problems/gitik-set-extension-absoluteness-obstruction/PaperProof.md) | [目录](problems/gitik-set-extension-absoluteness-obstruction) |
| [Every complete Boolean algebra is a P-ideal quotient of a tightly sigma-filtered CSP algebra](problems/boolean-tightly-filtered-quotients/paper/CompleteQuotientsNeedNotRetract.md) | [目录](problems/boolean-tightly-filtered-quotients) · [Lean × 1](problems/boolean-tightly-filtered-quotients/lean/CompleteQuotientsNeedNotRetract.lean) |
| [Every density-like ideal admits a strongly density-like defining submeasure](problems/strong-density-like-ideal/paper/StrongDensityLikeRenormalization.md) | [目录](problems/strong-density-like-ideal) · [Lean × 1](problems/strong-density-like-ideal/lean/StrongDensityLike.lean) |
| [Exact Hartogs–Lindenbaum spectra with one exceptional equal pair](problems/hartogs-lindenbaum-regular-spectrum/paper/HartogsLindenbaumRegularSpectrum.md) | [目录](problems/hartogs-lindenbaum-regular-spectrum) |
| [Exact Katětov classification of chromatic ideals of splitting levels](problems/chromatic-tree-ideal-katetov-classification/PaperProof.md) | [目录](problems/chromatic-tree-ideal-katetov-classification) |
| [Exact ordinal rank of sums of selective-ultrafilter iterates](problems/selective-ultrafilter-rank/paper/OrdinalAdditionFormula.md) | [目录](problems/selective-ultrafilter-rank) · [Lean × 4](problems/selective-ultrafilter-rank/lean) |
| [Finite division fails for bounded finite-to-one maps](problems/bounded-finite-to-one-division/PaperProof.md) | [目录](problems/bounded-finite-to-one-division) · [Lean × 6](problems/bounded-finite-to-one-division/lean) |
| [Finite partition model 中的链反链、Ramsey 和代数闭包唯一性](problems/finite-partition-choice-principles/paper/FinitePartitionChoicePrinciples.md) | [目录](problems/finite-partition-choice-principles) · [Lean × 8](problems/finite-partition-choice-principles/lean) |
| [Four answers concerning Luzin sets and translation shiftability](problems/luzin-shiftability-nonlocally-compact/paper/LuzinShiftabilityNonlocallyCompact.md) | [目录](problems/luzin-shiftability-nonlocally-compact) · [Lean × 2](problems/luzin-shiftability-nonlocally-compact/lean) |
| [Full local subcomplete diagonal reflection without the bounded forcing axiom](problems/subcomplete-dsrp-unrestricted-separation/PaperProof.md) | [目录](problems/subcomplete-dsrp-unrestricted-separation) |
| [Goldstern's principle for every C-set](problems/goldstern-c-sets/paper/PaperProof.md) | [目录](problems/goldstern-c-sets) |
| [Hajnal's finite/infinite product theorem without the ultrafilter lemma in ZFA](problems/hajnal-products-without-choice/paper/HajnalProductsWithoutChoice.md) | [目录](problems/hajnal-products-without-choice) · [Lean × 3](problems/hajnal-products-without-choice/lean-yesmetazfc) |
| [Higher derived limits with arbitrary coefficient groups: a small-image induction](problems/derived-limits-arbitrary-coefficients/PaperProof.md) | [目录](problems/derived-limits-arbitrary-coefficients) |
| [Independent modal switches with a low-rank failure of choice](problems/choice-compatible-modal-switches/PaperProof.md) | [目录](problems/choice-compatible-modal-switches) |
| [Keisler's isomorphism principle at aleph-one forces small category uniformity](problems/keisler-omega1-uniform-slalom/PaperProof.md) | [目录](problems/keisler-omega1-uniform-slalom) |
| [Local extraction for Notaro's Q3–Q4: sufficient condition and a barrier](problems/notaro-ladders/paper/LocalExtraction.md) | [目录](problems/notaro-ladders) |
| [Localization at ineffable cardinals via slim Kurepa trees](problems/ineffable-localization-extremes/PaperProof.md) | [目录](problems/ineffable-localization-extremes) |
| [No bounding cone for the coordinate-hit ideals, and their Cohen subforcing](problems/coordinate-hit-ideal-forcing/paper/HitIdealForcingBounding.md) | [目录](problems/coordinate-hit-ideal-forcing) |
| [No finite-to-one map from the finitary partitions of an infinite set to the set](problems/finitary-partition-no-finite-to-one/PaperProof.md) | [目录](problems/finitary-partition-no-finite-to-one) · [Lean × 1](problems/finitary-partition-no-finite-to-one/lean-yesmetazfc/FinitePartition.lean) |
| [No free ultrafilters on omega in the Bristol model](problems/bristol-free-ultrafilter/paper/BristolNoFreeUltrafilter.md) | [目录](problems/bristol-free-ultrafilter) |
| [Non-Galvin filters extending the club filter at every regular uncountable cardinal](problems/non-galvin-club-filters/paper/NonGalvinFiltersAtEveryRegularCardinal.md) | [目录](problems/non-galvin-club-filters) · [Lean × 1](problems/non-galvin-club-filters/lean/NonGalvinFilters.lean) |
| [One well-ordered-base ultrafilter with five failures of weak choice](problems/wob-ultrafilter-countable-choice-filter-extension/PaperProof.md) | [目录](problems/wob-ultrafilter-countable-choice-filter-extension) |
| [Ordinal-labelled collapse forcing over Dedekind-finite sets](problems/ordinal-collapse-dedekind-finite/paper/OrdinalCollapseDedekindFiniteness.md) | [目录](problems/ordinal-collapse-dedekind-finite) |
| [P-理想的游戏化 Katětov 归约坍缩及可和理想与调和权重的精确比较](problems/gamified-katotov-density-summable/paper/GamifiedKatetovPIdealCollapse.md) | [目录](problems/gamified-katotov-density-summable) · [Lean × 7](problems/gamified-katotov-density-summable/lean) |
| [Product cancellation for linear order embeddings fails even under strong weak-choice principles](problems/zf-order-product-cancellation/PaperProof.md) | [目录](problems/zf-order-product-cancellation) |
| [Projective determinacy rules out projective narrow covers of Baire space](problems/projective-narrow-coverings/paper/ProjectiveNarrowCoverings.md) | [目录](problems/projective-narrow-coverings) |
| [Projective type exactly characterizes dual Dedekind infinitude of the power set of an amorphous set](problems/amorphous-projective-dual-finiteness/paper/AmorphousProjectiveDualFiniteness.md) | [目录](problems/amorphous-projective-dual-finiteness) · [Lean × 16](problems/amorphous-projective-dual-finiteness/lean-yesmetazfc) |
| [PS_0(C) is not provable in ZF: a paired-block permutation model](problems/choice-free-pspace-models/paper/PartitionChoiceFailsInZF.md) | [目录](problems/choice-free-pspace-models) · [Lean × 4](problems/choice-free-pspace-models/lean-yesmetazfc) |
| [Rapid measure-zero ultrafilters cannot exist after adding sufficiently many random reals](problems/laver-ultrafilters-random-model/PaperProof.md) | [目录](problems/laver-ultrafilters-random-model) |
| [Reducing the large-random-product Goldstern problem to one random real](problems/goldstern-large-continuum/paper/RandomProductReduction.md) | [目录](problems/goldstern-large-continuum) |
| [Strong reflection with a non-dense nonstationary ideal need not give unbounded diagonal reflection](problems/srp-nondense-udsr-separation/PaperProof.md) | [目录](problems/srp-nondense-udsr-separation) |
| [Successor upwards homogeneity does not prevent new sets at a finite-support limit](problems/upwards-homogeneity-limits/paper/UpwardsHomogeneityAtLimits.md) | [目录](problems/upwards-homogeneity-limits) |
| [Tall augmented Namba forcing necessarily collapses its width](problems/levine-tall-namba-cardinal-collapse/PaperProof.md) | [目录](problems/levine-tall-namba-cardinal-collapse) |
| [The +Ramsey ideal dichotomy implies the perfect set property](problems/solovay-ideal-dichotomies-inaccessible/PaperProof.md) | [目录](problems/solovay-ideal-dichotomies-inaccessible) |
| [The almost-refinement order of the random algebra is Tukey equivalent to the null ideal](problems/random-algebra-almost-refinement/PaperProof.md) | [目录](problems/random-algebra-almost-refinement) · [ReducedPower.lean](https://github.com/Infinilux/xiaoti-kuangzuo/blob/main/research-audits/lean-preprint-cores/Cores/ReducedPower.lean) · [Tukey.lean](https://github.com/Infinilux/xiaoti-kuangzuo/blob/main/research-audits/lean-preprint-cores/Cores/Tukey.lean) |
| [The closed-sets covering property is equivalent to the universal filter–ideal dichotomy](problems/solovay-filter-ideal-ccp-equivalence/PaperProof.md) | [目录](problems/solovay-filter-ideal-ccp-equivalence) |
| [The cofinality formula for productive ideals needs a Weak Fubini correction](problems/productive-ideal-weak-fubini-cofinality/PaperProof.md) | [目录](problems/productive-ideal-weak-fubini-cofinality) · [Lean × 1](problems/productive-ideal-weak-fubini-cofinality/lean/ProductiveIdealCofinality.lean) |
| [The cofinality of a countably polynomially bounded row ideal](problems/katetov-ef-ideals/paper/PolynomialRowsCofinality.md) | [目录](problems/katetov-ef-ideals) |
| [The cut-and-choose invariants of a Suslin line](problems/suslin-line-cut-choose/paper/CountableDistributivityGameBounds.md) | [目录](problems/suslin-line-cut-choose) · [Lean × 18](problems/suslin-line-cut-choose/lean) |
| [The downward-directedness threshold of the Rudin–Blass order](problems/rudin-blass-directedness/paper/RudinBlassDirectedness.md) | [目录](problems/rudin-blass-directedness) · [Lean × 1](problems/rudin-blass-directedness/lean/RudinBlassDirectedness.lean) |
| [The exact consistency strength of maximal almost-inclusion cofinal type at a measurable cardinal](problems/measurable-galvin-almost-inclusion/PaperProof.md) | [目录](problems/measurable-galvin-almost-inclusion) |
| [The finite-chromatic graph ideal is Nikodym but not Grothendieck](problems/finite-chromatic-ideal/paper/NikodymNotGrothendieck.md) | [目录](problems/finite-chromatic-ideal) · [Lean × 1](problems/finite-chromatic-ideal/lean/LocalToGlobalSubmeasureSeparation.lean) |
| [The full countable symmetric group has no cofinitary representation](problems/cofinitary-symmetric-group/paper/NoCofinitaryRepresentation.md) | [目录](problems/cofinitary-symmetric-group) · [Lean × 1](problems/cofinitary-symmetric-group/lean/NoCofinitaryRepresentation.lean) |
| [The Galvin failure spectrum is closed at short-cofinality limits](problems/galvin-failure-short-cofinality-closure/PaperProof.md) | [目录](problems/galvin-failure-short-cofinality-closure) |
| [The independence of dense-set dependence in the Katětov order](problems/dense-set-katetov-independence/paper/MartinAxiomCollapse.md) | [目录](problems/dense-set-katetov-independence) |
| [The least Tukey-spectrum point can be strictly below the bounding number even for normal measures](problems/normal-measure-tukey-character/paper/NormalMeasureSmallSpectrum.md) | [目录](problems/normal-measure-tukey-character) |
| [The missing implications for cascading internal approachability](problems/cascading-internal-approachability/PaperProof.md) | [目录](problems/cascading-internal-approachability) |
| [The selecting number need not equal the ultrafilter number](problems/ultrafilter-selecting-number/paper/UltrafilterSelectingNumber.md) | [目录](problems/ultrafilter-selecting-number) · [Lean × 1](problems/ultrafilter-selecting-number/lean/UltrafilterSelectingNumber.lean) |
| [The sharp well-orderable-choice threshold for arbitrary infinite partition-support bounds](problems/countable-partition-wellorderable-closure/paper/PartitionModelChoiceThreshold.md) | [目录](problems/countable-partition-wellorderable-closure) · [Lean × 20](problems/countable-partition-wellorderable-closure/lean) |
| [The three Truss regularity principles do not imply choice for well-ordered families](problems/truss-choice-fragment-separation/paper/RealPrinciplesWithoutOrdinalChoice.md) | [目录](problems/truss-choice-fragment-separation) |
| [The three-branch partition relation need not imply measurability](problems/triple-branching-partition-without-measure/PaperProof.md) | [目录](problems/triple-branching-partition-without-measure) |
| [The uniformity of the unbounded Raisonnier ideal](problems/raisonnier-sparse-slaloms/paper/RaisonnierUniformity.md) | [目录](problems/raisonnier-sparse-slaloms) · [Lean × 7](problems/raisonnier-sparse-slaloms/lean) |
| [The ω-club measure survives Henle forcing over ZF + AD](problems/ad-only-henle-measure-preservation/PaperProof.md) | [目录](problems/ad-only-henle-measure-preservation) |
| [Two colours suffice uniformly at all finite class arities](problems/uniform-two-colour-class-ramsey/PaperProof.md) | [目录](problems/uniform-two-colour-class-ramsey) |
| [Two queries collapse the random-graph and ED ideals, but not the Solecki ideal](problems/gamified-katotov-random-solecki/paper/PaperProof.md) | [目录](problems/gamified-katotov-random-solecki) · [Lean × 9](problems/gamified-katotov-random-solecki/lean) |
| [Uncountable almost-disjoint families do not eliminate linearly ordered Dedekind-finite sets](problems/strong-ad-families-ldf/paper/StrongAlmostDisjointFamiliesAndLDF.md) | [目录](problems/strong-ad-families-ldf) |
| [Uncountably broad families in Maharam algebras: a CH construction and a classical Martin-axiom obstruction](problems/maharam-broad-families/paper/BroadFamiliesIndependence.md) | [目录](problems/maharam-broad-families) |
| [Weakly uncountable almost-disjoint families need not be strongly uncountable](problems/weak-strong-ad-separation/paper/WeakStrongAlmostDisjointSeparation.md) | [目录](problems/weak-strong-ad-separation) |
| [Well-orderable bases rule out countable MAD1 and MAD2 families in ZF](problems/vector-space-mad-choice/paper/WellOrderedBasisNoCountableMAD.md) | [目录](problems/vector-space-mad-choice) · [Lean × 1](problems/vector-space-mad-choice/lean/WellOrderedBasis.lean) |
| [Well-splitting forcing preserves every unbounded family](problems/well-splitting-almost-bounding/PaperProof.md) | [目录](problems/well-splitting-almost-bounding) |
| [Wide-tree specialization need not have Cohen subextensions for its new reals](problems/wide-tree-noncohen-specialization/PaperProof.md) | [目录](problems/wide-tree-noncohen-specialization) |
| [Zero-density splitting and the dual of classical reaping; biased null-ideal reductions](problems/zero-density-splitting-reaping/paper/PaperProof.md) | [目录](problems/zero-density-splitting-reaping) |
| [不用选择公理的游戏化 Katětov 序与 Tukey 序不可比证明](problems/gamified-katotov-tukey-zf/paper/GamifiedKatetovTukeyInZF.md) | [目录](problems/gamified-katotov-tukey-zf) |
| [超滤指数的两个反例：必要条件不充分，双边纤维中的消去性不迫使函数图](problems/ultrafilter-exponentiation/paper/UltrafilterExponentiationCounterexamples.md) | [目录](problems/ultrafilter-exponentiation) · [Lean × 2](problems/ultrafilter-exponentiation/lean) |
| [闭零测理想的 Luzin 集可有连续支配像](problems/e-luzin-dominating-image/paper/ELuzinDominatingContinuousImage.md) | [目录](problems/e-luzin-dominating-image) · [Lean × 5](problems/e-luzin-dominating-image/lean) |

## 相关研究 · 1

| 研究材料 | 目录与源码 |
|---|---|
| [Order-five open convex covers of real trees](adjacent-math/real-tree-weak-choice/paper/OpenOrderFive.md) | [目录](adjacent-math/real-tree-weak-choice) |

## 独立研究稿 · 24

| 研究材料 | 目录与源码 |
|---|---|
| [A choiceless c.c.c. complete Boolean algebra that destroys dependent choice](research-audits/CCCCompleteDestroysDC.md) | 独立稿件 |
| [A finite-group decision criterion for Ramsey selection implications](research-audits/HalbeisenPlatiSchumacherRamseySelection.md) | 独立稿件 |
| [A ZFC counterexample to the Ideal Axiom with an Fσ ideal](research-audits/HrusakShibakovIdealAxiomZFC.md) | 独立稿件 |
| [Addendum: a centered Knaster strengthening](research-audits/CCCCompleteCenteredKnaster.md) | 独立稿件 |
| [Closed separation and low-cofinality continuity for the Cohen trace-cover principle](research-audits/MarunShelahSwitzerPrSeparationContinuity.md) | 独立稿件 |
| [Exact consistency strength of the uncountable-cofinality splitting gap](research-audits/SingularSplittingExactConsistency.md) | 独立稿件 |
| [Exactly the countable convergent unions are class-collapse extensions](research-audits/CountableConvergentUnion.md) | 独立稿件 |
| [Fixed-field bases without Foundation: pure countermodels](research-audits/FixedFieldBasesWithoutFoundation.md) | 独立稿件 |
| [For prime-power selectors, the expected congruence does suffice eventually](research-audits/HalbeisenPlatiSchumacherLargePrimePower.md) | 独立稿件 |
| [Independent Hartogs switches with failure of choice on the reals](research-audits/DuncanQ3IndependentHartogsSwitches.md) | 独立稿件 |
| [Internal approachability at a regular successor without cardinal arithmetic](research-audits/JakobApproachabilityNoArithmetic.md) | 独立稿件 |
| [Linked covers and predense selection in choiceless random algebras](research-audits/RandomAlgebrasChoicelessLinkedness.md) | 独立稿件 |
| [Reaping and bounding in the singular splitting-gap model](research-audits/SingularSplittingReapingAndBounding.md) | 独立稿件 |
| [Scott squares of ccc Boolean algebras and Maharam submeasures](research-audits/ScottSquaresMaharamCCC.md) | 独立稿件 |
| [Semi-stationary reflection rules out special (2,ℵ₁)-ladders of size ℵ₂](research-audits/NotaroSpecialTwoLaddersSSR.md) | 独立稿件 |
| [Singular binary perfect-tree forcing is locally regular perfect-tree forcing](research-audits/SingularPerfectTreeConeReduction.md) | 独立稿件 |
| [The gap cohomology group of small-cofinality ideals under CH](research-audits/CruzChapitalGapCohomologyCH.md) | 独立稿件 |
| [True localization forcing has a Lévy-collapse cone](research-audits/SchilhanTrueLocalizationCollapse.md) | 独立稿件 |
| [Two non-reversals in Brian–Dow's hierarchy of Laver diamonds](research-audits/BrianDowLaverDiamondReversals.md) | 独立稿件 |
| [Two refinements of the trace-cover separation and continuity](research-audits/MarunShelahSwitzerPrRefinements.md) | 独立稿件 |
| [Uniform predense selectors for choiceless finite-support iterations](research-audits/UniformCCC3IterationStrength.md) | 独立稿件 |
| [Weak genericity and complete Boolean algebras](research-audits/WeakGenericCompleteBoolean.md) | 独立稿件 |
| [When forcing preserves the domain ideals of maximal eventually different families](research-audits/SchembeckerIdealPreservationCriterion.md) | 独立稿件 |
| [Which sets of ordinals can occur in Bristol models inside one Cohen extension?](research-audits/BristolFixedGeneratorCoverage.md) | 独立稿件 |

## 交叉阅读

| 主领域 | 相关条目 | 关联 |
|---|---|---|
| [几何、拓扑与分形](https://github.com/Infinilux/xiaoti-kuangzuo/blob/main/research-audits/branch-review/subjects/geometry-topology.md) | [Every characterized subgroup is I-characterized for analytic P-ideals](https://github.com/Infinilux/xiaoti-kuangzuo/tree/main/adjacent-math/statistically-characterized-subgroups) | 核心对象是紧拓扑群和理想收敛，也涉及解析 P-理想。 |
| [描述集合论、Borel 与无穷组合](https://github.com/Infinilux/xiaoti-kuangzuo/blob/main/research-audits/branch-review/subjects/infinite-combinatorics.md) | [No monochromatic large cube at any successor cardinal](https://github.com/Infinilux/xiaoti-kuangzuo/tree/main/problems/all-successors-cube-in-cube-negative) | 任意无限基数的后继处三维分割关系。 |
| [数理逻辑、模型论及可计算结构](https://github.com/Infinilux/xiaoti-kuangzuo/blob/main/research-audits/branch-review/subjects/logic-model-theory.md) | [Dependent Choice is necessary and sufficient to express well-foundedness in L_{ω₁ω₁}](https://github.com/Infinilux/xiaoti-kuangzuo/tree/main/problems/choiceless-sort-logic) | 同一目录含 club Berkeley、ultraexacting 和无选择逻辑的不同问题。 |
| [内模型、大基数与集合论地质学](https://github.com/Infinilux/xiaoti-kuangzuo/blob/main/research-audits/branch-review/subjects/inner-models.md) | [Global GCH preserves the entire C^(n)-global-superstrongness hierarchy](https://github.com/Infinilux/xiaoti-kuangzuo/tree/main/problems/cn-global-superstrong-gch-preservation) | 超强基数层级保持与类强迫。 |
| [内模型、大基数与集合论地质学](https://github.com/Infinilux/xiaoti-kuangzuo/blob/main/research-audits/branch-review/subjects/inner-models.md) | [Łoś's theorem can fail for a supercompactness measure under AD⁺](https://github.com/Infinilux/xiaoti-kuangzuo/tree/main/problems/determinacy-supercompact-measure-los-failure) | 决定性和超幂中的 Łoś 失效。 |
| [内模型、大基数与集合论地质学](https://github.com/Infinilux/xiaoti-kuangzuo/blob/main/research-audits/branch-review/subjects/inner-models.md) | [Chain compactness of full second-order logic implies compactness somewhere in ZF](https://github.com/Infinilux/xiaoti-kuangzuo/tree/main/problems/dko-q44-rank-berkeley-strength) | 修订后的目标是 ZF 下二阶逻辑紧致性，并刻画弱可延拓基数。 |
| [内模型、大基数与集合论地质学](https://github.com/Infinilux/xiaoti-kuangzuo/blob/main/research-audits/branch-review/subjects/inner-models.md) | [A measurable Laver diamond need not have a nonmeasurable-domain witness](https://github.com/Infinilux/xiaoti-kuangzuo/tree/main/problems/hamkins-laver-nonmeasurable-domain) | 可测 Laver 钻石与 Mitchell 序。 |
| [内模型、大基数与集合论地质学](https://github.com/Infinilux/xiaoti-kuangzuo/blob/main/research-audits/branch-review/subjects/inner-models.md) | [A non-Magidor limit of I0 cardinals](https://github.com/Infinilux/xiaoti-kuangzuo/tree/main/problems/magidor-i0-nonlimit) | 秩入秩嵌入保持、部分平方强迫与 Magidor 着色。 |
| [内模型、大基数与集合论地质学](https://github.com/Infinilux/xiaoti-kuangzuo/blob/main/research-audits/branch-review/subjects/inner-models.md) | [Simultaneous generic extendibility of ω₁ and ω₂](https://github.com/Infinilux/xiaoti-kuangzuo/tree/main/problems/simultaneous-generic-extendibility) | 问题关于两个泛型可延拓基数，证明使用次完全强迫与模型中提升。 |
| [内模型、大基数与集合论地质学](https://github.com/Infinilux/xiaoti-kuangzuo/blob/main/research-audits/branch-review/subjects/inner-models.md) | [稳定核心的非幂等性及构造宇宙集合强迫扩张的精确实现](https://github.com/Infinilux/xiaoti-kuangzuo/tree/main/problems/stable-core-non-idempotence) | 稳定核心的非幂等性，用齐次强迫控制 HOD。 |
| [内模型、大基数与集合论地质学](https://github.com/Infinilux/xiaoti-kuangzuo/blob/main/research-audits/branch-review/subjects/inner-models.md) | [Super \(n\)-hugeness is preserved by the canonical forcing for global GCH](https://github.com/Infinilux/xiaoti-kuangzuo/tree/main/problems/super-n-huge-global-gch-preservation) | 超大基数与全局 GCH 类强迫。 |
| [数理逻辑、模型论及可计算结构](https://github.com/Infinilux/xiaoti-kuangzuo/blob/main/research-audits/branch-review/subjects/logic-model-theory.md) | [The recursive members of an effectively closed class can be MAD](https://github.com/Infinilux/xiaoti-kuangzuo/tree/main/problems/tianyuan-recursive-mad) | 可计算性条件是结论的关键，组合对象为极大近不交族。 |
| [内模型、大基数与集合论地质学](https://github.com/Infinilux/xiaoti-kuangzuo/blob/main/research-audits/branch-review/subjects/inner-models.md) | [The Woodin-limit side of the Woodin-for-strong-compactness identity crisis, without a Vopěnka hypothesis](https://github.com/Infinilux/xiaoti-kuangzuo/tree/main/problems/woodin-limit-strong-compactness-identity-crisis) | Woodin 化与强迫下降。 |
| [描述集合论、Borel 与无穷组合](https://github.com/Infinilux/xiaoti-kuangzuo/blob/main/research-audits/branch-review/subjects/infinite-combinatorics.md) | [A semiselective coideal without a P-point in ZFC](https://github.com/Infinilux/xiaoti-kuangzuo/blob/main/research-audits/CanoDiPriscoHrusakSemiselectiveZFCCounterexample.md) | 余理想、P-point 和平稳集构造。 |
