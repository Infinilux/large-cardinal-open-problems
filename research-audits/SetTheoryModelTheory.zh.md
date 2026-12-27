# 集合论与模型论：完整候选答案清单

更新：2026-12-28 03:54（UTC+8）。依据[逐题计数台账](2026-12-27-count-ledger.md)和[研究榜单](../ResearchBacklog.zh.md)。本次已合并核心范围 **148 项**（集合论、大基数、描述集合论及相关逻辑 113 项；模型论与计算模型论 35 项），另列紧密相邻的 7 项，不重复计入。这里“完整”指原论文全部问题或明文独立子问已取得完整候选纸面答案，未经过外部同行审阅；对全球优先权仍保留，已知先案、部分证明和条件归约不混入。

已对[独立研究台账](Dot-2026-12-27.md)首轮逐题协调，仍待优先权或定义澄清的问题保留未计。

## 一、集合论、大基数、描述集合论及交叉逻辑（113 项）

|重要性|论文原问|结论及准确范围|证明|
|---|---|---|---|
|★★★★★|[Teoh JSL 2022 §§5–6](https://arxiv.org/pdf/1910.09724v3#page=17)|两个独立问：真子代数全Ramsey整体非（甚至连续统个无限真子代数）；通用约化积保持滤子完备度精确分类，任意签名恰主超滤。|[真子代数](../problems/ramsey-algebra-proper-subalgebras/PaperProof.md)；[约化积](../problems/ramsey-algebra-reduced-products/PaperProof.md)|
|★★★★★|[Chiozini–Csernák–Soukup P1.4](https://arxiv.org/pdf/2510.05754v3#page=5)|V=L否定；每个可测κ有T₁平方sm≥κ且sm=2，若Con(ZFC+proper class measurables)原全称独立。|[证明](../problems/suslin-line-cut-choose/paper/SquareMembershipRelativeIndependence.md)|
|★★★★★|[Chiozini–Csernák–Soukup P7.4](https://arxiv.org/pdf/2510.05754v3#page=16)|全ZFC任意Baire空间sm=max(ω,logκ)；平稳多真实点压缩到一叶，闭树反射到另一平稳集合。|[证明](../problems/suslin-line-cut-choose/paper/StationaryBranchMembershipBaireSpaces.md)|
|★★★★★|[Chiozini–Csernák–Soukup P7.2](https://arxiv.org/pdf/2510.05754v3#page=16)|ω*两切分不变量均为𝔠；紧空间立方体满射的不可约递归、奇偶二染色。|[证明](../problems/suslin-line-cut-choose/paper/CubeQuotientsAndStoneCechRemainder.md)|
|★★★★★|[Chiozini–Csernák–Soukup P7.1](https://arxiv.org/pdf/2510.05754v3#page=16)|任Suslin线ps=sm=ω₁，可数分配性贯穿任意可数适应策略；原问题整体计1。|[证明](../problems/suslin-line-cut-choose/paper/CountableDistributivityGameBounds.md)|
|★★★★|[Ashtab–Fernández-Bretón Q5.2(1)](https://arxiv.org/pdf/2607.26522v1#page=17)|右零带平均得到ATI非TI且非超滤测度；(3)原例直接观察不另计，(2)signed仍开。|[证明](../problems/finitely-additive-almost-translation-invariance/paper/RectangularBandMeasures.md)|
|★★★★★|[Escardó Q6.18、Remark6.5](https://arxiv.org/pdf/2609.10447v4#page=61)|两种Brouwer序数比较分别推出LPO；标准离散性也推出LPO，保守计两独立问。|[证明](../problems/brouwer-code-constructive-comparisons/paper/TwoComparisonsAndDiscretenessImplyLPO.md)|
|★★★★★|[Pallen Open Q3](https://arxiv.org/html/2610.32522v1#S4)|最大非空Medvedev度指数Σ⁰₃完备，COF有限伤害，全部Q3。|[证明](../problems/medvedev-top-index-completeness/paper/RelaxedDNRPriorityReduction.md)|
|★★★★★|[Tachtsis–Wajch Q11.2(1), Q11.5 WO](https://arxiv.org/html/2510.11935v1#S11)|PS₀(C)纯ZF相对独立性负模型；WO稠密无孤点P空间与不可数正则共尾度存在等价，Gitik WO否；独立两项。|[模型](../problems/choice-free-pspace-models/paper/PartitionChoiceFailsInZF.md)；[WO](../problems/choice-free-pspace-models/paper/WellOrderableCrowdedPspaceEquivalence.md)|
|★★★★★|[Tachtsis–Wajch §11](https://arxiv.org/html/2510.11935v1#S11)|ZF主定理：有限集P空间当且仅当可数集构成σ-理想，CUC⇔PS₀⇔PS₁；另独立N53的PS₀(D)为真，N1/N17为主定理直接结果。共计2。|[主定理](../problems/choice-free-pspace-models/paper/CanonicalCountableTransversals.md)；[模型](../problems/choice-free-pspace-models/paper/ThreePermutationModelAnswers.md)|
|★★★★★|[Hu Q25](https://arxiv.org/html/2610.00853v1#S8)|Hattori全部有限及可数幂Lindelöf性，统一单调Cantor覆盖数充要刻画；原问整体计1。|[证明](../problems/hattori-power-lindelofness/paper/MonotoneCantorCoverInvariant.md)|
|★★★★★|[Avilés–Rossetto Q4.2](https://arxiv.org/html/2610.16672v1#S4)|ZFC否定，任意完备代数为紧σ过滤且CSP代数的P-理想商，P(ω₂)不为retract；不解BFPP。|[证明](../problems/boolean-tightly-filtered-quotients/paper/CompleteQuotientsNeedNotRetract.md)|
|★★★★★|[López-Abad–Olmos-Prieto–Uzcátegui Q3.9、4.7、5.20、5.21、5.27、6.8](https://arxiv.org/html/2501.15643v1)|六原问：同cotype保非可和范数幂、可和性非Borel、非pathological理想及图染色Pi¹₁-complete、平方和闭合、收敛染色理想非pathological；Q5.32弱推论不重计。|[证明](../problems/banach-ideal-complexity/paper/FractionalCoversAndTreeReductions.md)|
|★★★★★|[Hamkins–Stonestrom Q9/Q13](https://arxiv.org/html/2610.24919v1#S5)|任意c.e.预序精确实现为PA的成员或非成员一致性强度关系，Σ₁蕴涵普适性+FGH；两个原编号均完整肯定。|[证明](../problems/ce-consistency-preorder-universality/paper/AllComputablyEnumerablePreorders.md)|
|★★★★★|[Chen Q8.3 AC_WO子问](https://arxiv.org/html/2608.21649v1#S8)|三Truss正则性原则与DC的合取不蕴涵AC_WO，保持全部实数集的高分配对称扩张无ω₁ indexed pairs选择；其余蕴涵关系未解。|[证明](../problems/truss-choice-fragment-separation/paper/RealPrinciplesWithoutOrdinalChoice.md)|
|★★★★★|[Hu–Luo Q7.2](https://arxiv.org/html/2608.02686v1#S7)＝[Kowalczuk Q3.4](https://arxiv.org/pdf/2603.00674v1#page=7)|全Katětov序GLB存在与ZFC相对独立：CH无、固定有限色uniformization强迫模型有；独立双核，两个论文编号同题计1。|[证明](../problems/dense-set-katetov-independence/paper/GreatestLowerBoundIndependence.md)|
|★★★★★|[Feller–Holy Q29(4)](https://arxiv.org/html/2608.20883v1#S10)|局部(ω₁,κ)-紧致性推出L有不可达基数，严格超过ZFC一致性下界；并非精确等一致性；首问未答。|[证明](../problems/compact-cardinal-consistency-strength/paper/InaccessibleInL.md)|
|★★★★★|[Hu–Luo Q7.1](https://arxiv.org/html/2608.02686v1#S7)|坐标理想依赖稠密集的原CH结论与ZFC相对独立：MA_ω1(σ-centered)下全部等价；Q7.2 GLB独立性另已完成。|[证明](../problems/dense-set-katetov-independence/paper/MartinAxiomCollapse.md)|
|★★★★★|[Michalski–Rałowski–Żeberski P3（APAL 2026）](https://arxiv.org/pdf/2405.13775v1#page=9)|对闭零测生成理想E保持所有有限和，conull-meager桥接P1；同文三明确问完整答。|[证明](../problems/splitting-tree-null-sums/paper/ClosedNullGeneratedSumsPreserved.md)|
|★★★★★|[Michalski–Rałowski–Żeberski P1（APAL 2026）](https://arxiv.org/pdf/2405.13775v1#page=4)|任意meager F、splitting T均存在单一splitting子树使所有有限和仍meager；Schilhan既有互generic性归因，与P2独立。|[证明](../problems/splitting-tree-null-sums/paper/MeagerSumsPreserved.md)|
|★★★★★|[Michalski–Rałowski–Żeberski P2（APAL 2026）](https://arxiv.org/pdf/2405.13775v1#page=7)|存在Gδ零测集与splitting树，和任意splitting子树体为全Cantor空间，P1/P3另行完成。|[证明](../problems/splitting-tree-null-sums/paper/NullSetAllSplittingSubtrees.md)|
|★★★★|[Cieślak–Michalski P1（2018）](https://arxiv.org/pdf/1907.08323v1#page=9)|Borel基无界的理想不必有任何射影通用集（原文未限制理想自身定义性）。|[证明](../problems/universal-sets-unbounded-ideal-bases/paper/NoProjectiveUniversalSet.md)|
|★★★★|[Das–Filipów–Głąb–Tryba Q2](https://arxiv.org/pdf/2011.03777v3#page=15)|多项式行宽理想cof*=cof(N)，Sacks模型反例、CH肯定。|[证明](../problems/katetov-ef-ideals/paper/PolynomialRowsCofinality.md)|
|★★★★★|[Cieślak Q3.33 两明确子问](https://arxiv.org/pdf/2609.28669v1#page=23)|印刷y(n)与操作y(k)两种定义，均不保证外测度/P-point保持（2项）；bounding歧义不计。|[证明](../problems/coordinate-hit-ideal-forcing/paper/LiteralHitPreservationFailures.md)|
|★★★★★|Venkataramani [Q10.2](https://arxiv.org/html/2610.29752v1#S10)、Banerjee [Q7.2](https://arxiv.org/abs/2109.05914)|Q10.2／Banerjee Q7.2 同问（良序族的良序集合并仍可良序）（1项）|[证明](../problems/countable-partition-wellorderable-closure/paper/PartitionModelWellOrderableClosure.md)|
|★★★★★|Venkataramani [Q10.3 第一问](https://arxiv.org/html/2610.29752v1#S10)|Q10.3第一问（AC_WO的κ阈值，DC不计）（1项）|[证明](../problems/countable-partition-wellorderable-closure/paper/PartitionModelChoiceThreshold.md)|
|★★★★★|Venkataramani [Q8.3](https://arxiv.org/html/2607.22196v1#S8)|Q8.3（2r块FM模型的rainbow arity阈值）（1项）|[证明](../problems/rainbow-block-arity-thresholds/paper/RainbowBlockArityThresholds.md)|
|★★★★★|Venkataramani [Q7.15](https://arxiv.org/html/2607.22196v1#S7)|Q7.15（每固定m，所有颜色重数层级严格）（1项）|[证明](../problems/rainbow-block-arity-thresholds/paper/RainbowBoundHierarchyGadgets.md)|
|★★★★★|Banerjee [Q7.1 三个明确子问](https://arxiv.org/html/2109.05914v4#S7.SS2)|Q7.1三个明列原则 CAC、RT、Form233 的判定（3项）|[证明](../problems/finite-partition-choice-principles/paper/FinitePartitionChoicePrinciples.md)|
|★★★★★|Karagila [Q10.20](https://doi.org/10.1017/bsl.2025.10126)|Q10.20（Bristol model 存在x-amorphous集）（1项）|[证明](../problems/bristol-x-amorphous/paper/BristolXAmorphous.md)|
|★★★★☆|Schneider [Q7.4](https://arxiv.org/pdf/2611.20267v1#page=39)|Q7.4（非最终常值横行域的最优连续3色）（1项）|[证明](../problems/horizontal-shift-continuous-coloring/paper/ContinuousHorizontalShiftColoring.md)|
|★★★★☆|Schneider [Q8.27](https://arxiv.org/pdf/2611.20267v1#page=52)|Q8.27（对角移位Borel、连续色数同为3）（1项）|[证明](../problems/horizontal-shift-continuous-coloring/paper/ExactDiagonalShiftColoring.md)|
|★★★★★|Brendle–Parente [Q5.3](https://arxiv.org/pdf/2009.11530v2#page=15)|Q5.3（CH下随机代数非Tukey极大超滤）（1项）|[证明](../problems/random-algebra-tukey/paper/MeasureAlgebraCHNonmaximal.md)|
|★★★★☆|Balderas–Chodounský–Guzmán [Q73](https://arxiv.org/pdf/2512.08081v1#page=19)|Q73（对偶迭代Fin滤扩张σ-closed）（1项）|[证明](../problems/shelah-ultrafilter-closed-forcing/paper/ShelahUltrafilterSigmaClosed.md)|
|★★★★☆|Schneider [Def4.1 后未证期待](https://arxiv.org/pdf/2611.20267v1#page=17)|Def4.1后明确未证期待（正Bernoulli测度上无regular Borel marker）（1项）|[证明](../problems/horizontal-shift-continuous-coloring/paper/PerfectMarkerObstruction.md)|
|★★★★★|Ryan-Smith [Q5.5 两问（2024）](https://doi.org/10.1002/malq.202300047)|Q5.5（一般κ分类涵盖ω首问，合计1）（1项）|[证明](../problems/hartogs-lindenbaum-regular-spectrum/paper/HartogsLindenbaumRegularSpectrum.md)|
|★★★★★|Chen–Dai [Q5.4](https://arxiv.org/pdf/2611.03320v1#page=20)|Q5.4（Borel vertex-coloring 2-edge weighting的Σ¹₂完全性）（1项）|[证明](../problems/borel-two-edge-weighting-complexity/paper/BorelTwoEdgeWeightingComplexity.md)|
|★★★★★|Tachtsis [Q3（2019）](https://www.impan.pl/shop/en/publication/transaction/download/product/113031#page=23)|Q3（强几乎不交族不排除线序Dedekind有限）（1项）|[证明](../problems/strong-ad-families-ldf/paper/StrongAlmostDisjointFamiliesAndLDF.md)|
|★★★★★|Kechris–Marks [Problem 8.6（2020）](https://pma.caltech.edu/documents/5616/combinatorics20book.pdf#page=89)|P8.6（概率测度/Baire两个独立列表边染色问）（2项）|[证明](../problems/measurable-list-edge-coloring/paper/MeasurableListEdgeCounterexample.md)|
|★★★★★|Tachtsis [Q2（2019）](https://www.impan.pl/shop/en/publication/transaction/download/product/113031#page=23)|Q2（弱不可数几乎不交族与幂集Dedekind有限的分离）（1项）|[证明](../problems/weak-strong-ad-separation/paper/WeakStrongAlmostDisjointSeparation.md)|
|★★★★★|Kwela–Leonetti [Question 5 (JSL 2022)](https://doi.org/10.1017/jsl.2021.95)|Q5（任density-like ideal存在强density-like定义子测度）（1项）|[证明](../problems/strong-density-like-ideal/paper/StrongDensityLikeRenormalization.md)|
|★★★★★|Hu–Mao–Shen [Q6.1–6.2（2026）](https://arxiv.org/pdf/2510.13508v1#page=9)|Q6.1、Q6.2两编号（射影型与幂集各有限幂的对偶Dedekind无限）（2项）|[证明](../problems/amorphous-projective-dual-finiteness/paper/AmorphousProjectiveDualFiniteness.md)|
|★★★★★|Schilhan [Q7.1 / 出版 Q43（2026）](https://arxiv.org/pdf/2506.15308v1#page=15)|Q7.1／出版Q43（side-by-side Sacks模型MS精确层级）（1项）|[证明](../problems/side-by-side-sacks-mansfield-solovay/paper/SideBySideSacksMansfieldSolovay.md)|
|★★★★☆|Dialiatsis–Khomskii [Q8.2(a)/(b) 两模型子问（2026）](https://arxiv.org/pdf/2602.23340v2#page=18)|Q8.2(a) NA分离；(b) Cohen、Miller 两列举模型；MA/Hechler未解（3项）|[证明](../problems/raisonnier-sparse-slaloms/paper/RaisonnierCohenPreservation.md)|
|★★★★★|Carroy–Levine–Notaro [Q4.6（JSL 2026）](https://home.mathematik.uni-freiburg.de/maxwell/onentangledsets-website.pdf#page=16)|Q4.6（CH下拓扑齐性entangled set）（1项）|[证明](../problems/homogeneous-entangled-orders/paper/TopologicallyHomogeneousEntangled.md)|
|★★★★☆|Cieślak [Q5.9 四明确子问（2026）](https://arxiv.org/pdf/2609.28669v1#page=32)|Q5.9 四明确方向 Kσ、Dω、Iioe、自然σ理想例；porosity与非强支配未解（4项）|[证明](../problems/luzin-shiftability-nonlocally-compact/paper/LuzinShiftabilityNonlocallyCompact.md)|
|★★★★★|Schneider [Q3.3](https://arxiv.org/html/2611.20267v1#S3) ([作者稿](https://websites.umich.edu/sschnei/N2hypersmooth.pdf#page=14))|Q3.3（有限指数Borel扩张保持hypersmooth）（1项）|[证明](../problems/hypersmooth-finite-index/paper/FiniteIndexHypersmoothness.md)|
|★★★★☆|Bezhanishvili–Holliday [Remark 8.26](https://arxiv.org/html/2112.06859v1#S8.SS6)|Remark8.26（ZF中UV空间范畴积的直接构造）（1项）|[证明](../problems/uv-space-products/paper/UVFiniteGridProducts.md)|
|★★★★★|Tachtsis [Remark 5.27(3)，JSL](https://doi.org/10.1017/jsl.2024.71) 及 2021 Problem 3.17(3)|Remark5.27(3)／2021 P3.17(3)（同一Basic Cohen MA(ℵ₀)问题）（1项）|[证明](../problems/basic-cohen-martin-axiom/paper/BasicCohenMartinAxiom.md)|
|★★★★☆|Luperi Baglini–Šobot [Problems 6.1、6.2](https://arxiv.org/html/2610.16475v1#S6)|P6.1、P6.2 两独立问（超滤指数必要条件与双边纤维反例）（2项）|[证明](../problems/ultrafilter-exponentiation/paper/UltrafilterExponentiationCounterexamples.md)|
|★★★★☆|Cieślak [Q5.5](https://arxiv.org/html/2609.28669v1#S5)|Q5.5（CH下E-Luzin集合连续支配像）（1项）|[证明](../problems/e-luzin-dominating-image/paper/ELuzinDominatingContinuousImage.md)|
|★★★★☆|Elekes–Pálfy [Q14.9](https://arxiv.org/pdf/2610.36265v2#page=49)|Q14.9（Cantor立方体uB测试与CH反例；Q14.3无条件不计）（1项）|[证明](../problems/cantor-cube-universal-baire/paper/CantorCubeUniversalBaireness.md)|
|★★★☆☆|Alam–Chandra [Problem 4.25](https://arxiv.org/pdf/2611.40859v1#page=26)|P4.25（GCH Luzin广义Psi空间反例）（1项）|[证明](../problems/star-rothberger-generalized-psi/paper/StarRothbergerLuzin.md)|
|★★★★★|Karagila [Q10.16](https://doi.org/10.1017/bsl.2025.10126)|Q10.16（Bristol model 无自由超滤）（1项）|[证明](../problems/bristol-free-ultrafilter/paper/BristolNoFreeUltrafilter.md)|
|★★★★☆|Klinga–Nowik [Question 8.13（Uzcátegui survey 2019）](https://arxiv.org/pdf/1902.08677#page=16)|Q8.13（R性质理想中条件收敛及发散正权子级数）（1项）|[证明](../problems/conditional-subseries-ideal/paper/ConditionalSubseriesAndDivergentWeight.md)|
|★★★★★|Ikegami–Viale [Question 1 第一问（2024）](https://arxiv.org/pdf/2412.16546v1#page=15)，同 Khomskii 等 Q3.53|Q1第一问（不可数Cantor乘积拓扑Wadge半线性失败；2016同题不重复）（1项）|[证明](../problems/uncountable-wadge-semilinearity/paper/UniversalBaireWadgeSemilinearity.md)|
|★★★★☆|Kihara–Ng [Problem 6（2026 v2）](https://arxiv.org/pdf/2602.08138v2#page=49)，[后续 Discussion 2.9](https://arxiv.org/pdf/2605.21473v1#page=11)|P6明确concrete test（零密度/调和可和理想游戏化严格分离）（1项）|[证明](../problems/gamified-katotov-density-summable/paper/GamifiedKatetovDensitySummable.md)|
|★★★★☆|Kihara–Ng [Discussion 2.9（2026）](https://arxiv.org/pdf/2605.21473v1#page=11) 及 Problem 6 推广|Discussion2.9独立中间可和理想比较（P6具体题不重复）（1项）|[证明](../problems/gamified-katotov-density-summable/paper/GamifiedKatetovPIdealCollapse.md)|
|★★★★☆|Kihara–Ng [Problem 4（2026）](https://arxiv.org/pdf/2602.08138v2#page=49)，Discussion 4.10|P4（ZF游戏化Katětov与Tukey两个方向不可比，同题合计1）（1项）|[证明](../problems/gamified-katotov-tukey-zf/paper/GamifiedKatetovTukeyInZF.md)|
|★★★★★|Friedman–Gitman–Müller [Q2、Q3（JSL 2023）](https://doi.org/10.1017/jsl.2023.10)|Q2（稳定核心非幂等；Q3部分不计）（1项）|[证明](../problems/stable-core-non-idempotence/paper/StableCoreNonIdempotence.md)|
|★★★★★|Väänänen–Ya’ar [Q35 provable-idempotence 部分（2026）](https://arxiv.org/pdf/2508.07892v3#page=15)|Q35 provable-idempotence明确子问（两Delta内模型同证）（1项）|[证明](../problems/delta-logic-missing-reals/paper/DeltaLogicNonIdempotence.md)|
|★★★★★|[HRRSU §3末第一性质问](https://arxiv.org/pdf/2607.25095v2#page=17)|有限染色图理想具有Nikodym性质；两次有界性定理与随机割。|[证明](../problems/finite-chromatic-ideal/paper/NikodymNotGrothendieck.md)|
|★★★★★|[HRRSU §3末第二性质问](https://arxiv.org/pdf/2607.25095v2#page=17)|有限染色图理想不具有Grothendieck性质；Sikorski延拓与首异位概率。|[证明](../problems/finite-chromatic-ideal/paper/NikodymNotGrothendieck.md)|
|★★★★|[Sobota–Żuchowski Q8.4](https://arxiv.org/pdf/2510.19744v2#page=47)|Fin⊗Fin满足LGBPl但不满足LGBPs。|[证明](../problems/finite-chromatic-ideal/paper/LocalToGlobalSubmeasureSeparation.md)|
|★★★★★|[Hamkins–Yao Q18第一问](https://arxiv.org/pdf/2611.19573v1#page=24)|第一支下全部后继HOD迭代为ZFC地层。|[短合并证明](../problems/iterated-hod-grounds/paper/IteratedHODGroundsShortProof.md)|
|★★★★★|[Hamkins–Yao Q18后明确ZF-ground问](https://arxiv.org/pdf/2611.19573v1#page=24)|全部HOD迭代含极限为ZF地层；不必满足AC。|[证明](../problems/iterated-hod-grounds/paper/IteratedHODLimitGrounds.md)|
|★★★★★|[Hamkins–Yao Q19](https://arxiv.org/pdf/2611.19573v1#page=24)|第一支且有bedrock时，generic multiverse所有ZFC世界HOD迭代最终稳定。|[证明](../problems/iterated-hod-grounds/paper/IteratedHODGroundsShortProof.md)|
|★★★★★|[Cieślak–Gappo–Martínez-Celis–Yamazoe Q3.22](https://arxiv.org/pdf/2601.07428#page=17)|相对ZFC，一致存在tall Borel理想cof*=ℵω<cof*_ω；双核核证。|[证明](../problems/idealized-miller-null/paper/SingularCofinalityTallBorelIdeal.md)|
|★★★★★|[Cieślak–Gappo–Martínez-Celis–Yamazoe Q3.39 第一存在问](https://arxiv.org/pdf/2601.07428#page=21)|相对ZFC一致存在Fσ理想non*=ℵ1<non*_ω=ℵ2，双核确认；原三个指定理想未判。|[证明](../problems/idealized-miller-null/paper/SoleckiSummableJoin.md)|
|★★★★★|[Cardona–Mejía–Rivera-Madrid Q3.10](https://arxiv.org/html/2512.00235v3#S3)|任意区间划分所对应的第一纲加性理想方案 M_I 作为有向偏序均与 M Tukey 等价；不声称覆盖关系相同。|[证明](../problems/meager-additive-scheme/paper/TukeyEquivalence.md)|
|★★★★★|[Wang Q7.9 Hamel 基类别](https://arxiv.org/pdf/2610.09707v3#page=28)|V=L 下联合 Hausdorff／packing 维数组合恰为 0≤s≤t≤1 且 t>0。|[证明](../problems/coanalytic-hamel-measure/paper/JointHausdorffPackingDimensions.md)|
|★★★★★|[Wang Q7.9 超越基类别](https://arxiv.org/pdf/2610.09707v3#page=28)|V=L 下 C 的超越基联合维数组合恰为 0≤s≤t≤2 且 t>0；第三类真子环未解。|[证明](../problems/coanalytic-hamel-measure/paper/JointHausdorffPackingDimensions.md)|
|★★★★★|[Wang Q7.5 第一分问](https://arxiv.org/pdf/2610.09707v3#page=27)|V=L 下两类 coanalytic 基（Hamel 与超越基）在全部原定 Hausdorff 维数范围均可包含非空完美子集；subfield 分问尚未解决。|[证明](../problems/coanalytic-hamel-measure/paper/PerfectSubsetsInBases.md)|
|★★★★★|[Wang Q7.8](https://arxiv.org/pdf/2610.09707v3#page=28)|V=L 下对任意整数 n≥1、可数实子域 K 与 0<s<n，存在 coanalytic Hamel 基，Hausdorff 维数 s 且 s 维测度正而有限。|[证明](../problems/coanalytic-hamel-measure/paper/PositiveFiniteMeasure.md)|
|★★★★★|[Osinski, Compactness beyond choice and HOD Q7.3](https://arxiv.org/html/2609.25291v2#S7)|在 ZF 中以固定有限层级 sort logic 的链紧致性刻画 club Berkeley 基数。|[证明](../problems/choiceless-sort-logic/paper/ClubBerkeleyCompactness.md)|
|★★★★★|[Osinski Q7.4](https://arxiv.org/html/2609.25291v2#S7)|以 OD 理论的固定关系类型一阶链紧致性刻画 ultraexacting 基数（ZFC 及所注明的 ZF OD 谓词定义）。它与 I0 等一致属于已有理论，不是新的 I0 一致性证明。|[证明](../problems/choiceless-sort-logic/paper/UltraexactingCompactness.md)|
|★★★★★|[Boney–Osinski Q4.7](https://arxiv.org/html/2505.15574v2#S4)|一阶逻辑单类型省略紧致性已足以刻画具有指定目标 λ 的 huge 基数。|[证明](../problems/huge-type-omission/paper/FirstOrderHugeCompactness.md)|
|★★★★★|[Karagila–Yuan Q4.1](https://link.springer.com/article/10.1007/s00605-026-02215-0)|临界基数可以有真正的初等超积嵌入而没有所问的闭目标模型；给出分离例子。|[证明](../problems/karagila-yuan-critical-embeddings/paper/UniformSupportConstruction.md)|
|★★★★★|[Karagila–Yuan Q4.2](https://link.springer.com/article/10.1007/s00605-026-02215-0)|上述分离现象的一致性强度不超过单个可测基数；这是上界而非新等一致性论断。|[证明](../problems/karagila-yuan-critical-embeddings/paper/UniformSupportConstruction.md)|
|★★★★★|[Duncan–Karagila–Osinski Q3.3 第二子问](https://arxiv.org/html/2612.26418v1#S3)|ZF 下 DC 等价于 L_{ω₁ω₁} 对良基性的可定义性。仅该明确子问完成。|[证明](../problems/choiceless-sort-logic/paper/WellFoundednessAndDC.md)|
|★★★★★|[Duncan–Karagila–Osinski Q3.4](https://arxiv.org/html/2612.26418v1#S3)|相对一个可测基数，fully critical 不保证所问带良基性量词的链紧致性。|[证明](../problems/choiceless-sort-logic/paper/FullyCriticalNotChainCompact.md)|
|★★★★★|[Duncan–Karagila–Osinski Q6.4](https://arxiv.org/html/2612.26418v1#S6)|ZF 下 rank-indexed sort logic 的表达能力，按原文明示替换方向解决。|[证明](../problems/choiceless-sort-logic/paper/RankIndexedExpressivity.md)|
|★★★★★|[Jackson–Kang Q2.22](https://arxiv.org/html/2612.23502v1#S2.SS3)|可数无限 Prüfer 群的全移位作用具有连续超有限性，反驳对所有无限群的拟推广；非局部有限群则仍满足原不可能性。另强化为任意连续 Prüfer 作用的连续超有限性；uniformly finite 仍不可能。|[证明](../problems/continuous-hyperfiniteness/paper/PruferShift.md)|
|★★★★★|[Calderoni–Sinapova Q5.13](https://arxiv.org/html/2503.14811v4#S5)|Mathias forcing 给出反例，超有限泛型等价关系并不保证 Borel 不变的 Cohen 泛型一致选取。|[证明](../problems/generic-equivalence-uniformization/paper/MathiasCounterexample.md)|
|★★★★★|[Bahrke–Trang Q1](https://arxiv.org/html/2611.14366v1#S2)|仅 ZF+AD 即足够：可数共尾基数上不存在可良序化的所述 reaping 族。|[证明](../problems/determinacy-reaping/paper/CountableCofinalitySplitting.md)|
|★★★★★|[Bahrke–Trang Q3](https://arxiv.org/html/2611.14366v1#S3)|在原文AD和无限集Dedekind无限底公理下，无需DC或理想完备性，任意序数上不存在无限极大独立族；有限赋值计数替代forcing。|[证明](../problems/determinacy-reaping/paper/MaximalIndependenceWithoutDC.md)|
|★★★★★|[Fernández-Bretón 等 Q3.21](https://arxiv.org/pdf/2412.13499v2#page=22)|选择性超滤迭代族的和之秩恰为 ρₚ(u+v)=ρₚ(v)+ρₚ(u)，通常序数加法，次序不可交换。|[证明](../problems/selective-ultrafilter-rank/paper/OrdinalAdditionFormula.md)|
|★★★★★|[Scambler–Straffelini §6 Theorem 33 后](https://arxiv.org/html/2610.31040v1#S6)|完全有向泛型扩张系统的并集不必是一个类坍缩泛型扩张。反例的外部基数不可数；不反驳原 Theorem 33 的初等理论一致性。|[证明](../problems/set-theoretic-inevitability/paper/UncountableConvergentUnion.md)|
|★★★★|[Kuba §2 Remark](https://arxiv.org/html/2612.24541v1)|ZFC 中存在全实定义域函数，其图为稠密复子域，且与实轴相交恰为 Q。|[证明](../problems/evasive-fields/paper/TotalGraphField.md)|
|★★★★|[Holy–Lücke–Müller Q7.4](https://arxiv.org/pdf/2402.15788v2#page=31)|按 Definition 4.3 **正式自然性条件**给出强紧致基数的 outward compactness 刻画。利用形式条件的低参数特性，不声称更强非正式自然性。|[证明](../problems/outward-compactness/paper/FormalStrongCompactnessMeasure.md)|
|★★★★|[Unger–Yung Q5.23 (PDF)](https://arxiv.org/pdf/2611.12505#page=111)|普通 Ellentuck 空间的有限置换给出自然、连续的弱投影但非强投影。|[证明](../problems/ramsey-projections/paper/WeakNotStrong.md)|
|★★★★|[Unger–Yung Q5.24 (PDF)](https://arxiv.org/pdf/2611.12505#page=111)|存在两个 A2 空间，弱投影存在而任何强投影均不存在；还给出更强的两边均有最大元且有普通投影的例子。|[证明](../problems/ramsey-projections/paper/WeakNotStrong.md)|

## 二、模型论与计算模型论（35 项）

|重要性|论文原问|结论及准确范围|证明|
|---|---|---|---|
|★★★★★|[Duarte Maia JSL Q3（arXiv Q5）](https://arxiv.org/html/2603.04599v1#S5)|任意n单二元谓词与PA+真Π_n完全同域定义等价，具有可计算非标准模型；二元涵三元。|[证明](../problems/tennenbaum-definitional-binary/paper/SameDomainGraphReduction.md)|
|★★★★★|[Ackerman等 C8.4](https://arxiv.org/html/2606.14675v1#S8)|源非平凡条件及实际κ测度集中假设下Cohen与随机泛型互斥，完整双向，整体计1。|[证明](../problems/invariant-measure-forcing-conjectures/paper/MutualExclusionUnderConcentration.md)|
|★★★★★|[Ackerman–Freer–Golshani–Mirabi–Patel 2025 C8.1,8.6,8.7](https://arxiv.org/html/2606.14675v1#S8)|Cohen Fraïssé非等价、随机非刚性、一般Borel分离，三独立正式猜想完整候选。|[证明](../problems/invariant-measure-forcing-conjectures/paper/UnaryCounterexamplesAndExchangeableAverages.md)|
|★★★★★|[Kurilić Q4.2](https://arxiv.org/pdf/2609.28606v1#page=11)|纯偏序Ehrenfeucht理论存在，且每n≥3恰n个可数模型，参数自由有限脊链编码保所有初等同价模型。|[证明](../problems/ehrenfeucht-partial-orders/paper/FiniteHeightPosetCoding.md)|
|★★★★★|[Bazhenov 2021 §4](https://doi.org/10.33048/semi.2021.18.070)|closure代数 HKSS-complete，Boolean envelope保全维数、精确度谱和关系谱，双核；2026 Heyting定理明确归因。|[证明](../problems/closure-algebra-hkss-completeness/paper/ComputableBooleanEnvelope.md)|
|★★★★★|[Goranko §8.1](https://arxiv.org/html/2612.30836v1#S8.SS1)／[Saveliev 2013](https://people.dm.unipi.it/dinasso/ultracombinatorics/saveliev.pdf#page=29)|超滤扩张全部原子恒等式有限有序线性化充要判据、任意模型语义刻画；strong/weak分别；独立双核，全文更广FO未全答。|[证明](../problems/ultrafilter-stable-identities/paper/OrderedLinearizationCriterion.md)|
|★★★★★|[Yago Open Problem 2](https://arxiv.org/html/2608.07780v3#S3)|超积嵌入直积的所有结构普适判据恰主超滤；大小≤κ时恰κ⁺完备，单序语言反例，P1部分不计。|[证明](../problems/ultrapower-direct-power-universal-criterion/paper/SharpUltrafilterCriterion.md)|
|★★★★★|[Benediktsson–Macpherson–Adler §6 Grassmann（2026）](https://arxiv.org/html/2610.40054v1#S6)|固定域双大维Grassmann图完整极限、任意模型组件分类、ω稳定、MR ω、非monadic NIP；固定小维补充。独立方向1项。|[证明](../problems/grassmann-graph-limit-theory/paper/LimitModelsAndMorleyRank.md)|
|★★★★★|[Benediktsson–Macpherson–Adler §6（2026）](https://arxiv.org/html/2610.40054v1#S6)|Hamming同时无界及两固定参极限完备，有限支持乘积模型分类、ω稳定，MR ω/ω/d、monadic性质；方向1项。|[证明](../problems/hamming-graph-limit-theory/paper/LimitModelsAndMorleyRank.md)|
|★★★★★|[Acosta–Halevi–Hasson–Johnson–Peterzil Q4.5/Q4.16（2026）](https://arxiv.org/html/2610.03628v1#S4)|弱o-minimal有序群满足exchange，但非估值割局部常映射无限像且估值割映射严格单调；两独立编号否定，field Q4.15未解。|[证明](../problems/weak-o-minimal-exchange-cuts/paper/ExchangeDoesNotControlDefinableCuts.md)|
|★★★★★|[Hongyu Zhu Q8.4/Q8.5（JSL 2026）](https://doi.org/10.1017/jsl.2026.10208)|纯边关系∃₂完备理论具有无界型；真正含三角块的图构造，两原编号（2项），ω稳定及模型数未解。|[证明](../problems/bounded-graph-theory-unbounded-types/paper/PureGraphExistentialUniversalTheory.md)|
|★★★★★|[Ivanov–Jaffrennou B/C/D](https://arxiv.org/pdf/2503.08312v1#page=5)|三个明确问，全秩交错空间Ramsey iff 全投影；onto子空间族及n-space-tuple均Ramsey。|[证明](../problems/classical-form-ramsey-degrees/paper/ProjectionRamseyTheorem.md)|
|★★★★★|Iovino–Tall [§10(2)](https://arxiv.org/html/2612.14132v2#S10)|§10(2)（实现类型与泛双极限不蕴含有限实例统一逼近）（1项）|[证明](../problems/local-stability-finite-definitions/paper/OrdinalStableFiniteDefinitions.md)|
|★★★★★|Iovino–Tall [§10(1)](https://arxiv.org/html/2612.14132v2#S10)|§10(1)（单实例连续定义不蕴含泛双极限）（1项）|[证明](../problems/local-stability-finite-definitions/paper/OrdinalContinuousDefinitionsUnstable.md)|
|★★★★★|Krupiński–Lee–Moconja [Q3.37](https://arxiv.org/html/2609.25132v1#S3)|Q3.37（无限群Stone–Čech ambit非separately finite DRdeg）（1项）|[证明](../problems/infinite-group-definable-ramsey-degree/paper/InfiniteGroupDefinableRamseyDegree.md)|
|★★★★★|Krawczyk–Kruckman–Kubiś–Panagiotopoulos [Q4.6](https://arxiv.org/pdf/1907.09577#page=15)|Q4.6（有限关系语言的可数范畴弱齐性，无SOP且无CAP）（1项）|[证明](../problems/weak-amalgamation-sop/paper/HiddenCliqueColours.md)|
|★★★★★|Ivanov–Jaffrennou [Question A](https://arxiv.org/pdf/2503.08312v1#page=5)|Question A（symplectic/orthogonal/unitary同一明确问题，合计1；F₂辛已有先案）（1项）|[证明](../problems/classical-form-ramsey-degrees/paper/ClassicalSpaceRamseyDegrees.md)|
|★★★★★|[García §3](https://arxiv.org/html/2612.15720v1#S3)|所有有限r≥3存在连通r正则图对应幺模但非伪有限，形式多项式及群作用解释。|[证明](../problems/regular-graph-pseudofiniteness/paper/UnimodularNonpseudofiniteGraphs.md)|
|★★★★★|[Fuchs–Gitman–Hamkins Q4.12](https://arxiv.org/pdf/1501.01918#page=14)|V=HOD的ω非标准模型内部有限代数性不保证参数自由可区分性。|[证明](../problems/internal-algebraic-ehrenfeucht/paper/EhrenfeuchtInternalAlgebraicCounterexample.md)|
|★★★★★|[Daans Q8.6](https://ems.press/content/serial-article-files/26638#page=18)|任意全局分式域的有限生成子环在原带参数环语言中统一10个全称量词足够。|[证明](../problems/global-field-definability/paper/UniformSubringQuantifierBound.md)|
|★★★★★|[Kim v4 Q8.12](https://arxiv.org/html/2609.36394v4#S8)|稳定理论是所有 n-variable consistency/inconsistency dividing lines 的最小元素，Q8.11 ACF为直接推论。|[证明](../problems/n-variable-dividing-lines/paper/StableLeastElement.md)|
|★★★★|[Kim v4 Q10.27](https://arxiv.org/html/2609.36394v4#S10)|按原定义 single-consistency straight pattern 并不总属于高元 n-var 框架，稳定纯相等理论反例；需限制pattern本身。|[证明](../problems/n-variable-dividing-lines/paper/StableLeastElement.md#higher-arity-extension-and-question-1027)|
|★★★★★|[Aubone–Dueñez–Iovino Q31](https://arxiv.org/html/2611.02247v5)|原始实值无穷逻辑中的句子可表示所有有界 Borel、δ-Lipschitz 函数；不需原有有限取值或统一间隔假设。|[证明](../problems/infinitary-real-logic/paper/QuantitativeAnalyticSeparation.md)|
|★★★★★|[Chen–Gonzalez–Harrison-Trainor Conj.3.3 剩余低阶部分](https://arxiv.org/html/2505.00893v2#S3)|给出所问的奇偶精确秩构造，剩余两项按同一个猜想贡献计数。Q1.4 已有先案，不计。|[证明](../problems/back-and-forth-types/paper/ExactParityRanks.md)|
|★★★★★|[Cipriani 等 Q3.10](https://arxiv.org/pdf/2512.09832v2#page=7)|在自然规范族意义下，任意有界元数 Σ₁/Π₁ 关系族不足以实现 cograph jump，而可计算的无界元数模板族充分。|[证明](../problems/cograph-jump/paper/UnboundedArityNecessity.md)|
|★★★★★|[Cipriani 等 Q1.1](https://arxiv.org/pdf/2512.09832v2#page=7)|构造图同构 GI-complete 的遗传图类，却不具有所问固定维第一阶解释归约。|[证明](../problems/cograph-jump/paper/GICompleteWithoutFOInterpretation.md)|
|★★★★★|[Mooney–Foley Q6.7](https://arxiv.org/pdf/2612.27939#page=29)|有效模型论中非 c.e. 年龄的分离：cohesive products 的有限因素可实现所问结构，但年龄内的因素不能实现。|[证明](../problems/mooney-foley-cohesive-products/paper/EffectiveAgeSeparation.md)|
|★★★★|[López-Callejas–Navarro-Castillo Q7.4](https://arxiv.org/html/2604.14461v3#S7)|有限图 Fraïssé 秩增长 N(n)∼2ⁿ，且 2ⁿ−2≤N(n)≤2ⁿ−1，精确到一。|[证明](../problems/fraisse-rank/paper/GraphRankGrowth.md)|
|★★★★|[López-Callejas–Navarro-Castillo Q7.2 后半子问](https://arxiv.org/html/2604.14461v3#S7)|强 amalgamation+FEP 不足以替代 free amalgamation；给出完全图和完全多部图的反例。前半“最弱条件”未解。|[证明](../problems/fraisse-rank/paper/StrongAmalgamationIsNotEnough.md)|

## 三、相关的 7 项，不混入上面 148 项

- ★★★★★ [Nies，Tianyuan Workshop Problem 2.3](https://arxiv.org/pdf/2608.26628v2#page=4)（有效描述集合论/可计算性）：有效闭类的可计算成员构成要求的极大几乎不交族。[证明](../problems/tianyuan-recursive-mad/paper/EffectivelyClosedMAD.md)。
- ★★★★★ [Bradley-Williams 等 Q4.7](https://arxiv.org/pdf/2311.07995#page=10)（模型论相邻的结构扩张/EPPA）：任意 n≥2 顶点图的 EPPA/coherent EPPA 见证规模上界 n·2^{n−2}，原上界减半，回答明确要求改进上界的问句；精确 EPPA 数未解。[证明](../adjacent-math/graph-eppa/paper/ParityValuationWitness.md)。
- ★★★★★ [Isaev §1.1、Corollary 2.33 后](https://arxiv.org/html/2612.34465v1)（无选择/构造测度论）：构造性积分空间不能一般由布尔测度环重建，sheaf 反模型。不是经典 ZFC 反例，Haar 特例仍开。[证明](../problems/choice-free-integration/paper/SheafCountermodel.md)。

- ★★★★★ [Gabelaia–Tognetti §5.3](https://arxiv.org/html/2612.34321v1#S5.SS3)（模态逻辑/拓扑）：加入 universal modality 后，紧多面体类可定义恰等价于对全域面序满 p-morphism 闭合。[证明](../problems/polyhedral-modal-definability/paper/UniversalModality.md)。

- ★★★★ [Khan §8(c)](https://arxiv.org/html/2612.32970v1#S8)（模态逻辑）：Box-T冗余与严格更小等价公理基。[证明](../problems/covering-logic-c3-basis/paper/C3RedundantBoxT.md)。

- ★★★★★ [Elliott–Levine Q5.2](https://arxiv.org/html/2605.14862v1#S5)（代数／模型论邻接）：随机图的自同态幺半群为三个固定交换子幺半群的乘积，原存在问肯定；其余三对象未判定。[证明](../adjacent-math/random-graph-commutative-width/paper/RadoEndomorphismWidth.md)。

- ★★★★★ [Bardyla–Elliott Q6.6](https://arxiv.org/html/2605.26906v1#S6)（拓扑代数／模型论邻接）：End(Rado)满足property XX但顶Green J类非Gδ，FIN连续归约。[证明](../adjacent-math/random-graph-property-xx/paper/PropertyXXNotTopJ.md)。

## 尚未完全解决（不计）

- Bahrke–Trang Q2：有界集合生成 CDM⁺ 的五类族尾部存在性已完成[补充](../problems/determinacy-reaping/paper/SetGeneratedChangModels.md)，完整 Chang 模型未解。

- I1 下的完美集问题高层版本 Q5.1：目前只有条件化间隙迭代；原作者已宣布的低层结果另行归属。
- I0 Q11.3、Icarus Q10.8：分别已有条件性的内模型限制、proper 嵌入推论，但一般问题未解。
- Rank Berkeley 不一致性（Goldberg Q5.1/Q5.2）：无完整证明，不将搜索或有限推论当成不一致性证明。
- Duncan–Karagila–Osinski Q3.3 其余子问、Conj.6.5；Osinski Q7.2；Holy–Lücke–Müller Q7.3；Tianyuan Borel 域 Q5.2；Fazyl–Markhabatov Q6.1；PA 扩张格、自由格刚性等原问：按榜单标注部分或条件。

按和极端大基数的直接联系，我最推荐先独立审阅 Osinski Q7.3/7.4、Boney–Osinski Q4.7、Karagila–Yuan Q4.1/4.2。按模型论技术价值，Aubone–Dueñez–Iovino Q31 特别值得先做外部复核。五星是研究重要性的主观推荐，不是奖项或同行评审保证。

综合独立台账之后，集合论地质学应把 Hamkins–Yao Q18/Q19 提为最高优先级之一。Bristol 模型 Karagila Q10.16/Q10.20、Ryan-Smith Q5.5、稳定核心 Q2、Delta-logic Q35、Hu–Mao–Shen Q6.1/6.2 同样在基础集合论方向尤其值得独立审阅。这里只是理论价值评估；不把题名著名程度或AI复核替代同行审查。
