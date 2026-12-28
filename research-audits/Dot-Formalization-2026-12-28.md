# 2026-12-28 小题狂做｜Lean 形式化核验台账（Dot）

本台账按原题的精确陈述与证明计录，不要求重写论文全文。严格区分 **完整原题形式化**、**引用前提下的条件形式化**、**核心子引理/特殊情形** 与 **有限计算证书**；不得将前三者混称为完整结论。每项注明实际定理名、来源提交、Lean 版本、编译及公理核验。已由其他协作者完成的工作仅注明独立复核，不重复计成果。此表不改变已有纸面证明确认计数，亦非同行评审。

## 独立复核的既有 Lean 成果

| 原题 | 范围 | Lean 文件、正本提交 | 实际检查 |
|---|---|---|---|
| Sato [arXiv:2608.29708v2 P6.31](https://arxiv.org/pdf/2608.29708v2#page=40) | 其他协作者；全称 Ax⊆六个可选模态公理，实际 Hilbert 证明系统的 CK+Ax+EM 与 K 等价，当且仅当包含 N◇ 及 FS2/wCD/CD 至少一个；`SatoClassicalCollapse.problem_6_31`。原文定义与文件陈述相符。 | [ClassicalCollapse.lean](../problems/classical-modal-collapse/lean/ClassicalCollapse.lean) [976431e](https://github.com/Infinilux/xiaoti-kuangzuo/commit/976431efaec89f77cffab1591a571728d99674cc) | 取不可变提交文件逐字节，本地独立 Lean 4.36.0 `-DwarningAsError=true` exit 0；公理 [propext, Classical.choice, Quot.sound]；无 sorry/admit。 |

## 本轮新形式化




### 逐题严格核验的提交

以下各文件均通过 Lean 4.36.0 `-DwarningAsError=true`、退出码 0，主定理 `#print axioms` 仅依赖 Lean 标准公理（propext、Classical.choice、Quot.sound 的子集），无 `sorryAx` 或自定义公理。记录的是独立文件验证，不声称全仓 CI 已通过。P6.31 已在上表记录，不重复列入。

| 原题或独立子问 | 核验定理 | Lean 文件与提交 |
|---|---|---|
| Khan C3 §8(c) | `C3Basis.boxT_redundant; same_theorems; same_consequences` | [Lean](../problems/covering-logic-c3-basis/lean/BoxTRedundant.lean) / [84bb079](https://github.com/Infinilux/xiaoti-kuangzuo/commit/84bb079108d516dc6e25b5cd604f59b70bec1281) |
| Bergman Q5.1 | `PrimeBand.tarski_prime` | [Lean](../adjacent-math/prime-semigroups/lean/PrimeBand.lean) / [de879a5](https://github.com/Infinilux/xiaoti-kuangzuo/commit/de879a5dbc739fa6025329f6ff0de6dd2408516b) |
| Berry–Héam–Jecker §7 | `strict_decomposition_requires_infinite_factors` | [Lean](../adjacent-math/finite-language-decomposition/lean/InfiniteFactors.lean) / [e102bd5](https://github.com/Infinilux/xiaoti-kuangzuo/commit/e102bd5581d4f3fb223a7084ae9b2d63d7e12930) |
| Kumasaka–Kurahashi P7.13(2),(3) | `APSParity.MeetAPS.problem_7_13_2, problem_7_13_3（仅明确子问 2、3）` | [Lean](../problems/aps-parity-fixed-points/lean/APSParity.lean) / [61f7b11](https://github.com/Infinilux/xiaoti-kuangzuo/commit/61f7b11615733ca41f929318c248f9da223864f6) |
| Sobota–Żuchowski Q8.4 | `LocalToGlobalSubmeasureSeparation.question_8_4` | [Lean](../problems/finite-chromatic-ideal/lean/LocalToGlobalSubmeasureSeparation.lean) / [fcf45e2](https://github.com/Infinilux/xiaoti-kuangzuo/commit/fcf45e2b39817277fcf7a549c598aa8798847705) |
| Teoh §5–6 | `ProperSubalgebras.teoh_counterexample` | [Lean](../problems/ramsey-algebra-proper-subalgebras/lean/ProperSubalgebras.lean) / [3714585](https://github.com/Infinilux/xiaoti-kuangzuo/commit/3714585bdc62a014784ccfdb57a52eaa466419f7) |
| Sato P3.10 | `SatoLocalPersistence.problem_3_10_countermodel` | [Lean](../problems/local-modal-persistence/lean/LocalPersistence.lean) / [848ac6d](https://github.com/Infinilux/xiaoti-kuangzuo/commit/848ac6de0b75f4470acc5aed785535c4f051971f) |
| Yago OP2 | `Yago.allEmbedsHigher_iff_principal; boundedCriterion_complete` | [Lean](../problems/ultrapower-direct-power-universal-criterion/lean/SharpUltrafilterCriterion.lean) / [ef5e9bd](https://github.com/Infinilux/xiaoti-kuangzuo/commit/ef5e9bd8e9e613cf5f5e65dade46de1e44ba5525) |
| López-Callejas–Navarro-Castillo Q7.2 第二问 | `CompleteGraphsNoRankProperty.q7_2_counterexample` | [Lean](../problems/fraisse-rank/lean/CompleteGraphsNoRankProperty.lean) / [a4abd64](https://github.com/Infinilux/xiaoti-kuangzuo/commit/a4abd6464e3801d8317e2bbb22bfca6bd1952f4c) |
| Baglini–Šobot P6.1 | `UltrafilterExponentiation.problem_6_1` | [Lean](../problems/ultrafilter-exponentiation/lean/Problem61.lean) / [4c6cfb9](https://github.com/Infinilux/xiaoti-kuangzuo/commit/4c6cfb95470dda061b0ceab1c42a8882a1b2d994) |
| Shahzamanian P3.10 | `FrobeniusNonideal.problem_3_10_counterexample; explicit_nontrivial_character; Iχ_source_definition` | [Lean](../adjacent-math/finite-monoid-determinant/lean/FrobeniusNonideal.lean) / [d459596](https://github.com/Infinilux/xiaoti-kuangzuo/commit/d459596cfeba0e1236d14c4e4c5ee173959ba584) |
| Schembecker Q9 | `NoCofinitaryRepresentation.question_9` | [Lean](../problems/cofinitary-symmetric-group/lean/NoCofinitaryRepresentation.lean) / [89e46b8](https://github.com/Infinilux/xiaoti-kuangzuo/commit/89e46b8c006e3e3479e8dacdb97a1d51ee26023d) |
| Baglini–Šobot P6.2 | `UltrafilterExponentiation62.problem_6_2_full` | [Lean](../problems/ultrafilter-exponentiation/lean/Problem62.lean) / [845f827](https://github.com/Infinilux/xiaoti-kuangzuo/commit/845f8279ed1b7287c257a157342065f40a5bd36e) |
| Sato Q6.30 | `SatoDiamondFragments.problem_6_30; fragment_eq_iff; fragment_iK_iff` | [Lean](../problems/classical-modal-collapse/lean/DiamondFragments.lean) / [98db361](https://github.com/Infinilux/xiaoti-kuangzuo/commit/98db361e768bf25d7b50c6756e54410367fae13b) |
| Cardona–Mejía–Rivera-Madrid Q3.10 | `MeagerAdditiveScheme.question_3_10_as_stated; all_equivalent` | [Lean](../problems/meager-additive-scheme/lean/TukeyEquivalence.lean) / [698d6d2](https://github.com/Infinilux/xiaoti-kuangzuo/commit/698d6d2587b5b26289657b3d65d2a1b1ab8623b8) |
| Kwela–Leonetti Q5 | `StrongDensityLike.question_5; normalize; rescaled_exh; rescaled_lsc` | [Lean](../problems/strong-density-like-ideal/lean/StrongDensityLike.lean) / [86193e9](https://github.com/Infinilux/xiaoti-kuangzuo/commit/86193e9cb964c74672d20d79a9fff8d32ffab1bf) |
| Hart–van Mill Q18 密度零独立子问 | `DensityZeroRemainder.problem_18_density_zero; avoid_iff_positive`（不含 summable 理想或 Q18 一般分类） | [Lean](../problems/density-zero-remainder-open-map/lean/DensityZeroRemainder.lean) / [97ec1e9](https://github.com/Infinilux/xiaoti-kuangzuo/commit/97ec1e945e010d6a31dbff87959fe0ac3b696c14) |
| Teh §7 第一、第二原问 | `TehAdmissible.first_question_counterexample; second_question_answer` | [Lean](../problems/ramsey-algebra-compatible-ultrafilters/lean/AdmissibleFieldsUltrafilters.lean) / [a9d3c29](https://github.com/Infinilux/xiaoti-kuangzuo/commit/a9d3c29f6e57e7d61f88803405389dac3e22b556) |
| López-Callejas–Navarro-Castillo Q7.4 | `GraphRankGrowth.question_7_4; source_N_eq; sigma_class_carrier_iff`（原问增长率；两界差 1，不声称精确逐项值） | [Lean](../problems/fraisse-rank/lean/GraphRankGrowth.lean) / [c30687d](https://github.com/Infinilux/xiaoti-kuangzuo/commit/c30687db3f324cd565dfa99933f1cd0b6f4f9059) |
| Feldvoss–Wagemann Prop.3.7 后的原问及 Remark4.1 推论 | `WeakLeibnizKernel.antisymmetric_kernel_invariant; tzero_invariant` | [Lean](../adjacent-math/leibniz-bimodule-tensors/lean/WeakAntisymmetricKernelInvariant.lean) / [6b87e9f](https://github.com/Infinilux/xiaoti-kuangzuo/commit/6b87e9fe76058040a421b520a411b75fc678872c) |
| Feldvoss–Wagemann Remark4.3 | `LeibnizTruncations.remark_4_3_counterexample; ordinary; truncation_strict` | [Lean](../adjacent-math/leibniz-bimodule-tensors/lean/TwoTruncationsCounterexample.lean) / [340894f](https://github.com/Infinilux/xiaoti-kuangzuo/commit/340894f5093ee9545c1b9a08fff9c9be86f73eeb) |
| Unger–Yung Q5.23、Q5.24 | `UngerYung.actual_A2; question_5_23; question_5_24` | [Lean](../problems/ramsey-projections/lean/WeakNotStrong.lean) / [12e2d1c](https://github.com/Infinilux/xiaoti-kuangzuo/commit/12e2d1c33647ef55e3247b0cbbbb85bad0a14aa3) |
| Jackson–Kang Q2.22 | `ContinuousHyperfinite.question_2_22_counterexample; continuously_hyperfinite_prufer_shift` | [Lean](../problems/continuous-hyperfiniteness/lean/ContinuousHyperfinite.lean) / [ceeb1d9](https://github.com/Infinilux/xiaoti-kuangzuo/commit/ceeb1d9317b39113bb1e4901757319ce6405f6ed) |
| Bathie–Fijalkow–Mascle §§1.2/7 编辑距离同分类猜想 | `EditDistanceCounterexample.classification_counterexample; testerOutput_probability`（否定相同分类，不否定另一种三分类） | [Lean](../adjacent-math/regular-property-testing/lean/EditDistanceCounterexample.lean) / [04c9060](https://github.com/Infinilux/xiaoti-kuangzuo/commit/04c90609b0f65df57c7804fae58d77bde035177d) |
| Kim Q10.27 两分问 | `SingleConsistencyCounterexample.question_10_27_source; no_index_only_condition`（不包括 Q8.12） | [Lean](../problems/n-variable-dividing-lines/lean/SingleConsistencyCounterexample.lean) / [e7bc075](https://github.com/Infinilux/xiaoti-kuangzuo/commit/e7bc075012a3fc62bf1d2dc9f01472d5a102b725) |
| Ramanujan P6.1 | `TwoComponentTMode.problem_6_1_nondeterministic; accepts_iff; block_iff`（实际两组件 t-mode 非正规见证，原文已有 REC 包含） | [Lean](../adjacent-math/distributed-tree-automata/lean/TwoComponentTMode.lean) / [6af2093](https://github.com/Infinilux/xiaoti-kuangzuo/commit/6af2093791a514241e6463932aa7e3df3e10792a) |
| Michalski–Rałowski–Żeberski APAL 2026 P2 | `NullSplittingSums.problem2_counterexample; problem2_all_positive_counterexample; bitMeasure_fair` | [Lean](../problems/splitting-tree-null-sums/lean/NullSplittingSums.lean) / [d530aaf](https://github.com/Infinilux/xiaoti-kuangzuo/commit/d530aaf0a3a4a293b119bbf6fe35d564f6e46a3f) |
| Fritz 等 Def3.1.11 后原问 | `AntidiagonalSigmaSubspace.question_after_definition_3_1_11; cstar_order` | [Lean](../problems/sigma-subspace-closure/lean/AntidiagonalSigmaSubspace.lean) / [34385e5](https://github.com/Infinilux/xiaoti-kuangzuo/commit/34385e5c576615cea95d472f12eaf37908808457) |
| Törnquist–Mammen Q7 | `MammenReapingBound.problem7; problem7_base`（包括空间存在性） | [Lean](../problems/mammen-reaping-bound/lean/MammenReapingBound.lean) / [edeb363](https://github.com/Infinilux/xiaoti-kuangzuo/commit/edeb363adca98b244d372bf33f2e94ee9dd480f6) |
| Goranko §8.1 与 Saveliev 2013 原子恒等式同方向（计一次） | `OrderedLinearization.Atom.valid_ultra_iff_sequence_test; stable_iff_bounded_alignment; saveliev_conjecture` | [Lean](../problems/ultrafilter-stable-identities/lean/OrderedLinearization.lean) / [1c307a3](https://github.com/Infinilux/xiaoti-kuangzuo/commit/1c307a30d2acfbaad7b4f6ac79761ec424fad4ad) |
| Fuchs–Gitman–Hamkins Q4.12 | `HamkinsNative.q412_native_from_zf; vl_vhod; q412_native_from_model（相对模型存在，下游 YesMetaZFC 固定版本，--trust=0）` | [Lean](../problems/internal-algebraic-ehrenfeucht/lean/NativeHODCountermodel.lean) / [d1dc76a](https://github.com/Infinilux/xiaoti-kuangzuo/commit/d1dc76a3367fd9ee88a44c5fabcc81df4414a1ca) |
| Simons Workshop P6.4 | `LeastSquaresEquioscillation.problem_6_4_discrete; problem_6_4_continuous` | [Lean](../adjacent-math/simons-matrix-questions/lean/LeastSquaresEquioscillation.lean) / [9cdce1a](https://github.com/Infinilux/xiaoti-kuangzuo/commit/9cdce1a03cc46f8329c7770b5e54b961da316a03) |


| Ikegami–Viale Q1 第一问 / Khomskii Q3.53 第一问（同一问计一次） | `UncountableWadge.question1_first_clause; explicit_nonsemilinearity` | [Lean](../problems/uncountable-wadge-semilinearity/lean/UniversalBaireWadgeSemilinearity.lean) / [b52cf1a](https://github.com/Infinilux/xiaoti-kuangzuo/commit/b52cf1a68f8010ecec969309688eebb61fece2a7) |
| Ashtab–Fernández-Bretón Q5.2(1) | `AlmostTranslationInvariant.question5_2_1_exact; exists_rightZero_pair` | [Lean](../problems/finitely-additive-almost-translation-invariance/lean/AlmostTranslationInvariant.lean) / [b1b2aaa](https://github.com/Infinilux/xiaoti-kuangzuo/commit/b1b2aaa5c68f328e211263841e598ba069fde50a) |

| Filipów–Kowitz–Kwela AML Q1.2 Ramsey 分问，JSL Q7.8 differential 分问 | `VanDerWaerdenRamsey.question1_2_literal; question7_8_differential; finite_color_ramsey` | [Lean](../problems/van-der-waerden-ramsey-nonreduction/lean/VanDerWaerdenRamsey.lean) / [d36c2eb](https://github.com/Infinilux/xiaoti-kuangzuo/commit/d36c2ebf7e570906f55d77c44164b279c7e92b3c) |
| Elliott–Levine Q5.2 | `RadoEndomorphismWidth.problem_5_2; extension_property; commutative_width_le_three` | [Lean](../adjacent-math/random-graph-commutative-width/lean/RadoEndomorphismWidth.lean) / [f913d31](https://github.com/Infinilux/xiaoti-kuangzuo/commit/f913d318f3c7996f039fb1c035489d5b6070afa8) |

| Benhamou Remark4.7 后较强 conjecture | `NonGalvinFilters.benhamou_conjecture; stationary_blocks; exists_eventuallyDifferent`（不计已有 Q5.4 字面先案） | [Lean](../problems/non-galvin-club-filters/lean/NonGalvinFilters.lean) / [f53adc8](https://github.com/Infinilux/xiaoti-kuangzuo/commit/f53adc8aa093218f7a57cab18fcc35444f7b7085) |

| Alvarez–López-Martínez P6.1(a) | `EndographStrongSensitivity.problem_6_1a_literal; sourceZadeh_closed; zadeh_sup_value` | [Lean](../adjacent-math/fuzzy-dynamics/lean/EndographStrongSensitivity.lean) / [63d1b5d](https://github.com/Infinilux/xiaoti-kuangzuo/commit/63d1b5d527b90a7899fab16c13090bd463e5bbed) |

| Schneider Q7.4（含三色加强） | `question74, question74_three` | [Lean](../problems/horizontal-shift-continuous-coloring/lean/ContinuousHorizontalShiftColoring.lean) / [0a52de0](https://github.com/Infinilux/xiaoti-kuangzuo/commit/0a52de01dde396e024e5767f8dac46cbcf8414e1) |
| Hart–van Mill P47（CH 下完整反例） | `problem47_under_CH, CH_selective` | [Lean](../problems/mutually-continuous-image-ultrafilters/lean/MutualContinuousImages.lean) / [672b040](https://github.com/Infinilux/xiaoti-kuangzuo/commit/672b04007e91e4c9859f4cc188138ef6bd4ff937) |

| Teoh JSL §6 reduced-products | `universal_filter_iff, universal_filter_all_iff, universal_unary_filter_iff, predecessor_iff_finite_countably_complete` | [Lean](../problems/ramsey-algebra-reduced-products/lean/UniversalFilter.lean) / [8d98c63](https://github.com/Infinilux/xiaoti-kuangzuo/commit/8d98c6363e3330b3fa320ddfc63671af6f8b18fe) |

| Kraszewski JSL Cor.2.6 后问题（CH 反例） | `problem_counterexample_CH, Kraszewski_counterexample_CH` | [Lean](../problems/productive-ideal-weak-fubini-cofinality/lean/ProductiveIdealCofinality.lean) / [f53db1e](https://github.com/Infinilux/xiaoti-kuangzuo/commit/f53db1e1eecfa224105b7dc78022cf5422727b7c) |

| Müller–Schlicht–Schrittesser–Weinert Q8.1（ccc 与 shift-density 不等价） | `NonergodicIdeal.question81_counterexample`（不另主张 selector） | [Lean](../problems/nonergodic-shift-density/lean/NonergodicDensity.lean) / [2fa46ea](https://github.com/Infinilux/xiaoti-kuangzuo/commit/2fa46ea0600d3f42505ba028c60a113033112cf8) |

| Anders–Foster-Greenwood–Garcia–Krawzik Q7.1, Q7.2（有限连通简单图） | `wild_one_iff, wild_max_iff_all, color_independent_surjections_iff_tree_or_cycle` | [Lean](../adjacent-math/wild-number/lean/ExtremeWildNumbers.lean) / [857559e](https://github.com/Infinilux/xiaoti-kuangzuo/commit/857559e80dd2731a7cbcf150b31f8dd6f69a0715) |

| Brendle–Parente Q5.3（CH 下随机布尔代数的非 Tukey 最大 UF） | `MeasureAlgebraCHNonmaximal.BrendleParente_Q5_3` | [Lean](../problems/random-algebra-tukey/lean/MeasureAlgebraCHNonmaximal.lean) / [7aae69e](https://github.com/Infinilux/xiaoti-kuangzuo/commit/7aae69e546ec1a3e5bafefa679b04638cabe9fb8) |

| Michalski–Rałowski–Żeberski APAL P1 | `SplittingMeagerSums.problem1_meager_sums, simultaneous_avoidance` | [Lean](../problems/splitting-tree-null-sums/lean/SplittingMeagerSums.lean) / [cb5a234](https://github.com/Infinilux/xiaoti-kuangzuo/commit/cb5a234da197b340a170d1eb6d4bfade0c71c680) |

| Anders–Foster-Greenwood–Garcia–Krawzik Q7.8 | `exists_wild_omitting_vertex_iff, all_covers_wild_iff, wild_iff_connected_quotient_colors, ideal_iff_forest_maximum_partition, edge_cover_size_attained` | [Lean](../adjacent-math/wild-number/lean/EdgeCoverInteraction.lean) / [7c5c4c1](https://github.com/Infinilux/xiaoti-kuangzuo/commit/7c5c4c135805a16ae5a7074d03a25a1d722133cd) |

| Michalski–Rałowski–Żeberski APAL P3 | `ClosedNullSplittingSums.problem3_closed_null_sums, conull_sum_meager` | [Lean](../problems/splitting-tree-null-sums/lean/ClosedNullSplittingSums.lean) / [db431cd](https://github.com/Infinilux/xiaoti-kuangzuo/commit/db431cd8f422a74a686745d027a1abca35e4eba3) |

| Ferrer–Hernández-Muñoz–Hernández-Paricio Q5.22 | `WeakSplitCoproduct.coproduct_weak_split, coproduct_universal, continuous_coproduct_pointed` | [Lean](../adjacent-math/weak-split-extensions/lean/CoproductSections.lean) / [b187d3f](https://github.com/Infinilux/xiaoti-kuangzuo/commit/b187d3f09a0553af23cacfdf0cc7708c44776a2f) |

| Corona-García–Fernández-Bretón–Ramos-García Q6.6 | `ThinIdealPositive.question66, central_FS, homogeneous_cubes, cubes_not_thinIdeal` | [Lean](../problems/z-ramsey-thin-ideal-positive/lean/ThinIdealPositive.lean) / [20b9573](https://github.com/Infinilux/xiaoti-kuangzuo/commit/20b95732e14eb782436e64c330965ce65efaefb2) |

| Yung FM P8.2 | `ArbitraryVectorMAD.Yung_Problem_8_2_real, eventually_different, predictor_avoidance` | [Lean](../problems/arbitrary-vector-mad-nonmeager/lean/ArbitraryVectorMAD.lean) / [0268460](https://github.com/Infinilux/xiaoti-kuangzuo/commit/026846025eb7ff9b156f364e72b45281d7cdb06b) |

| Uzcátegui Q8.13（Klinga–Nowik） | `ConditionalSubseriesIdeal.question813, weight_selection, finite_round, rounded_selection` | [Lean](../problems/conditional-subseries-ideal/lean/ConditionalSubseriesIdeal.lean) / [56e0f08](https://github.com/Infinilux/xiaoti-kuangzuo/commit/56e0f0890f3946edbced406a8bc06c392ab8ae05) |

| Kechris–Marks Problem 8.6（测度及 Baire 两子问） | `MeasurableListEdge.KechrisMarks_Problem_8_6, no_unordered_measurable_list, no_unordered_baire_list` | [Lean](../problems/measurable-list-edge-coloring/lean/MeasurableListEdge.lean) / [89fc19b](https://github.com/Infinilux/xiaoti-kuangzuo/commit/89fc19b7effdc57ebbea39052eb41005eb670d4f) |

| Cieślak Q5.9 两个独立 ZFC 子问（σ-compact 理想、自然理想反例） | `LuzinShiftability.question59_compact, question59_natural`（不计尚未证的其它分问） | [Lean](../problems/luzin-shiftability-nonlocally-compact/lean/LuzinShiftability.lean) / [1d0ffef](https://github.com/Infinilux/xiaoti-kuangzuo/commit/1d0ffefc7e33df4cbb916dd51d302df46b31c801) |

| Cieślak Q5.9 两个 equality ideals 子问（CH） | `LuzinShiftability.question59_equality_CH_card, domega_ideal, iioe_ideal` | [Lean](../problems/luzin-shiftability-nonlocally-compact/lean/EqualityLuzinShiftability.lean) / [3dd89c2](https://github.com/Infinilux/xiaoti-kuangzuo/commit/3dd89c230c3430f03028271b78abc6f536643b2a) |

| Avilés–Rossetto Q4.2 | `TightQuotient.AvilesRossetto_Question_4_2, tight_whole, kernel_P, quotient_rel, no_long_chain` | [Lean](../problems/boolean-tightly-filtered-quotients/lean/CompleteQuotientsNeedNotRetract.lean) / [307fb00](https://github.com/Infinilux/xiaoti-kuangzuo/commit/307fb00601d60542cfb613cff745ac8bd6af0b6f) |

| Tachtsis JSL Remark 5.10 两问（任意 ZF 内部模型；Miller 已知覆盖性质的推论） | `Tachtsis_Remark_5_10_family, Tachtsis_Remark_5_10_real_family, Miller_model_family_consequence` | [Lean](../problems/free-ultrafilter-wellorderable-bases/lean-yesmetazfc/WellOrderableUltrafilterNoIteratedCountableCover.lean) / [7932951](https://github.com/Infinilux/xiaoti-kuangzuo/commit/79329517d53320a320437e0f8f3e19ac4bb0ffd2) |

| Iovino–Tall §10 (2) | `LocalStability.problem2, mainElementary, generic_double_limit, not_finite_approx`（四模块共一原题） | [RankedClopens.lean](../problems/local-stability-finite-definitions/lean/RankedClopens.lean) / [FiniteLocalGames.lean](../problems/local-stability-finite-definitions/lean/FiniteLocalGames.lean) / [LocalTypeSemantics.lean](../problems/local-stability-finite-definitions/lean/LocalTypeSemantics.lean) / [OrdinalStableFiniteDefinitions.lean](../problems/local-stability-finite-definitions/lean/OrdinalStableFiniteDefinitions.lean) / [a3ca1f4](https://github.com/Infinilux/xiaoti-kuangzuo/commit/a3ca1f4c975e4b679b1103a977f0126f99ca94bf) |

| Benediktsson–Macpherson–Adler §6 / thesis §7：Hamming 固定 q≥2、d→∞ 独立 regime | `fixed_q_limit, limitTheory_complete, fixed_q_model_classification, fixed_q_omega_stable, fixed_q_any_model_rank_omega, fixed_q_monadic_not_dependent`（只计此 regime，不计其他两个） | [FixedAlphabetLimit.lean](../problems/hamming-graph-limit-theory/lean/FixedAlphabetLimit.lean) / [SimultaneousTypes.lean](../problems/hamming-graph-limit-theory/lean/SimultaneousTypes.lean) / [FixedAlphabetStability.lean](../problems/hamming-graph-limit-theory/lean/FixedAlphabetStability.lean) / [FixedAlphabetMorley.lean](../problems/hamming-graph-limit-theory/lean/FixedAlphabetMorley.lean) / [FixedAlphabetMorleyLower.lean](../problems/hamming-graph-limit-theory/lean/FixedAlphabetMorleyLower.lean) / [FixedAlphabetMonadic.lean](../problems/hamming-graph-limit-theory/lean/FixedAlphabetMonadic.lean) / [6102838](https://github.com/Infinilux/xiaoti-kuangzuo/commit/6102838099e2954fb4e8fd39c648eaea7814f6e3) |

| Shen Q5.1(1) / Hu–Shen Q5.1（同一题，任意 ZF 模型） | `Shen.Shen_Q5_1_actual, Shen_Q5_1, not_DI_of_partition_ff, closure_exists` | [Lean](../problems/finitary-partition-no-finite-to-one/lean-yesmetazfc/FinitePartition.lean) / [1ae6ffd](https://github.com/Infinilux/xiaoti-kuangzuo/commit/1ae6ffde77e27eaeaf0d5ae7a9bdc54e63e401ad) |

| Aubone–Dueñez–Iovino Q31 | `QuantitativeRepresentation.question31, quantitative_analytic_separation, expr_transforms`（五模块共一原题） | [QuantitativeDiagramSeparation.lean](../problems/infinitary-real-logic/lean/QuantitativeDiagramSeparation.lean) / [CategoryTransforms.lean](../problems/infinitary-real-logic/lean/CategoryTransforms.lean) / [RealValuedStructures.lean](../problems/infinitary-real-logic/lean/RealValuedStructures.lean) / [OriginalInfinitarySyntax.lean](../problems/infinitary-real-logic/lean/OriginalInfinitarySyntax.lean) / [LipschitzLopezEscobar.lean](../problems/infinitary-real-logic/lean/LipschitzLopezEscobar.lean) / [4e4ec3b](https://github.com/Infinilux/xiaoti-kuangzuo/commit/4e4ec3b8504cddf5d2c9e6b654839026f5af6a39) |

| Benediktsson–Macpherson–Adler §6 / thesis §7：Hamming 固定 d≥1、q→∞ 独立 regime | `fixed_d_limit, fixed_d_model_classification, fixed_d_omega_stable, fixed_d_any_model_rank, fixed_d_any_model_sphere_rank, fixed_one_monadically_stable, fixed_d_not_monadic_dependent` | [FixedDimensionLimit.lean](../problems/hamming-graph-limit-theory/lean/FixedDimensionLimit.lean) / [FixedDimensionClassification.lean](../problems/hamming-graph-limit-theory/lean/FixedDimensionClassification.lean) / [FixedDimensionStability.lean](../problems/hamming-graph-limit-theory/lean/FixedDimensionStability.lean) / [FixedDimensionGeometry.lean](../problems/hamming-graph-limit-theory/lean/FixedDimensionGeometry.lean) / [FixedDimensionMorley.lean](../problems/hamming-graph-limit-theory/lean/FixedDimensionMorley.lean) / [FixedDimensionMonadic.lean](../problems/hamming-graph-limit-theory/lean/FixedDimensionMonadic.lean) / [793d9b7](https://github.com/Infinilux/xiaoti-kuangzuo/commit/793d9b769feac40fdd485e137d42a1ab0ed1f1a3) |
| Hamming 固定 q 的球面秩补充（不新增题数） | `fixed_q_any_model_sphere_rank` | [Lean](../problems/hamming-graph-limit-theory/lean/FixedAlphabetSphere.lean) / [f9452eb](https://github.com/Infinilux/xiaoti-kuangzuo/commit/f9452eba47ab263f047abf754cb98beb66280f70) |

| Boney–Osinski [Q4.7](https://arxiv.org/html/2505.15574v1#S4) | `HugeOmission.question4_7`：原文指定 λ、星号指标、普通一阶单型省略 ⇔ 细正规 κ 完备测度（原文 Fact 4.3 前的等价 huge 定义；不重证经典嵌入等价） | [Lean](../problems/huge-type-omission/lean/FirstOrderHugeCompactness.lean) / [42012b9](https://github.com/Infinilux/xiaoti-kuangzuo/commit/42012b97da1e0daa3cd15f62abefd04c2eaf6489) |

| Carroy–Levine–Notaro [Q4.6](https://arxiv.org/html/2507.17503v1#S4) | `HomogeneousEntanglement.question46`: CH ⇒ actual real subset of cardinal ℵ₁, all finite entanglement patterns, subspace/order topology and transitive autohomeomorphisms; all 9 source modules | [Lean](../problems/homogeneous-entangled-orders/lean/Question46.lean) / [62daaf2](https://github.com/Infinilux/xiaoti-kuangzuo/commit/62daaf21e07bdfa1c5ca79f0a8ffd76d47b6b9b8) |

| Benediktsson–Macpherson–Adler Hamming 第三独立参数情形，见[原论文 §6](https://arxiv.org/html/2610.40054v1#S6)及[博士论文 §7](https://etheses.whiterose.ac.uk/id/eprint/30660/1/Thesis.pdf#page=111) | `unbounded_dq_limit`、`unbounded_model_classification`、`unbounded_omega_stable`、`unbounded_any_model_rank_omega`、`unbounded_any_model_sphere_rank`、`unbounded_not_monadically_dependent`：d,q同时趋于无穷，实际 FO、任意模型分类、ω 稳定、MR=ω、球面2r、单一一元谓词 IP | [Lean](../problems/hamming-graph-limit-theory/lean/UnboundedHammingMorley.lean) / [760d90e](https://github.com/Infinilux/xiaoti-kuangzuo/commit/760d90eac955e6709f066d660b96c52899827eec) |

## 复编环境与依赖

- Lean **v4.36.0**，Mathlib 固定提交 `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`。从对应 Mathlib checkout 执行 `lake env lean -DwarningAsError=true /path/to/file.lean`。核验记录为单文件（含所需前置模块）独立复编，不代表整个仓库统一 CI。
- 有仓内依赖的文件：先对 `ClassicalCollapse.lean`、`LocalToGlobalSubmeasureSeparation.lean`、`WeakAntisymmetricKernelInvariant.lean`、`ExtremeWildNumbers.lean`、`SplittingMeagerSums.lean`、`LuzinShiftability.lean` 各自编译生成对应 `.olean`，将它们所在目录加入 `LEAN_PATH`，再分别检查 `DiamondFragments.lean`、`StrongDensityLike.lean`、`TwoTruncationsCounterexample.lean`、`EdgeCoverInteraction.lean`、`ClosedNullSplittingSums.lean`、`EqualityLuzinShiftability.lean`。不需要重做已验证的前置定理。
- `NativeHODCountermodel.lean` 另使用固定 YesMetaZFC `fdf328e5e071457225cbe981b98f7091b7e341b5`；完整依赖、官方 Lean cache 的校验和与 `--trust=0` 复编命令写在文件头。该项为相对模型存在定理，不是无条件证明 ZF 一致性。

- `WellOrderableUltrafilterNoIteratedCountableCover.lean` 使用相同固定 YesMetaZFC `fdf328e5e071457225cbe981b98f7091b7e341b5`，目录附 `lakefile.toml`、`lean-toolchain` 和复编说明，实测 214 项由源码构建及严格内核复编通过。内部模型只假定 ZF；实数按 P(ω) 编码，另有真实内部注入传递定理；Miller 的已知模型覆盖性质不重新构造。

- Iovino–Tall (2) 的四模块依赖按顺序编译 `.olean`：`RankedClopens` → `FiniteLocalGames` → `LocalTypeSemantics` → `OrdinalStableFiniteDefinitions`，将输出目录加入 `LEAN_PATH`；全部严格 `--trust=0 -DwarningAsError=true` 复编。采用等价显式 countable ranked clopen-algebra 构造，不形式化整篇论文。

- Hamming 固定字母数 6 模块按顺序编译：`FixedAlphabetLimit` → `SimultaneousTypes` → `FixedAlphabetStability` → `FixedAlphabetMorley` → `FixedAlphabetMorleyLower` → `FixedAlphabetMonadic`，输出目录加入 `LEAN_PATH`；已从空依赖目录严证。原 thesis §7 明确参数 regime，本结果仅固定 q≥2 而 d→∞，其余不计。

- `FinitePartition.lean` 使用同一固定 YesMetaZFC `fdf328e5e071457225cbe981b98f7091b7e341b5`，目录附独立 Lake 工程及复编说明。任意内部 ZF 模型，闭合全部必要引理，没有内在选择或标准 ω 假设。

- Q31 五模块按顺序编译：`QuantitativeDiagramSeparation` → `CategoryTransforms` → `RealValuedStructures` → `OriginalInfinitarySyntax` → `LipschitzLopezEscobar`，输出目录加入 `LEAN_PATH`，全部严格复编。实际任意可数实值词汇（函数符与实值谓词）、原 approximate BF δ、原 L_{ω₁ω} 有统一有限语法界，未把解析分离或 Vaught 变换当公理。

- Hamming 固定维数六模块依赖已推的固定字母数模块；顺序 `FixedDimensionLimit` → `FixedDimensionClassification` → `FixedDimensionStability` → `FixedDimensionGeometry` → `FixedDimensionMorley` → `FixedDimensionMonadic`，`FixedAlphabetSphere` 另依赖原固定 q 模块，可最后编译。严格复编所有七个文件。固定 q、固定 d 两 regime 各计一次；双参数增长仍未完成。

- Boney–Osinski Q4.7: Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, Lean 4.36.0; root independent strict compile `--trust=0 -DwarningAsError=true` exit 0; axioms [propext, Classical.choice, Quot.sound]; agent additionally exported via leanexport and checked 6948 declarations with nanoda_bin 0.4.17 (exit 0). SHA256 `cf7143b81c02152eb111f3c39e0663845d02ec3872a5fd244577ed436b625b12`. Remote bytes verified.

- Carroy–Levine–Notaro Q4.6: Lean 4.36.0 and Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842. Fresh independent `--trust=0 -DwarningAsError=true` build of CantorPrefix, CantorMixing, GenericMixing, GenericRequirements, CHGenericSequence, DeltaSystem, EntangledFamily, HomogeneousTopology, Question46 returned 0; only [propext, Classical.choice, Quot.sound]. Actual CH premise, not a consistency assertion. Commits 0445852035be12550208890c7e4bc5054de72fe8, 998fb9565a3707febc8e93b7491605fd56b92b87, e4f6f3ea11ab58caf7836d5d5591c2270647b542, 49978903b203a0fa76d0680c6bf0fd990735df6e, 5da145d1191ae2b063898892a6fd52c4393e50ce, 857f9060bf162e3744e451b17bc42f70c679f49b, effdde224d8e2759d3912930da13463f26fee94b, 070beacb4d40cc6b83ef81b4d453f783dad14686, 62daaf21e07bdfa1c5ca79f0a8ffd76d47b6b9b8; all source bytes remotely verified. Final file SHA256 bf08902d6f54ac58421e6d0199cc3886722e2f442f962fa9a42a3c2366ed390e.

- Hamming simultaneous unbounded regime: Lean 4.36.0 / Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842. 13 modules UnboundedHammingBase, UnboundedHammingMatching, UnboundedHammingEF, UnboundedHammingLimit, UnboundedHammingProfiles, UnboundedHammingClassification, UnboundedHammingTypes, UnboundedHammingStability, UnboundedHammingGeometry, UnboundedHammingRankCells, UnboundedHammingMorleyUpper, UnboundedHammingMorleyLower, UnboundedHammingMorley independently replayed with previous fixed-q/d checked dependencies, exit 0 with `--trust=0 -DwarningAsError=true`; standard three axioms only; all remotely byte-verified. Final SHA256 3547ce28e3c626cf38acf287d422fae98c606d3861c3c7b6fa4dc86d03cf7b93. Commits ede3e1420baf505b60ab6e3ee159166ed8dddc07, dae6ee1493a8a1641985611c22473e26bbcae516, fb12b1928f287a9ccbe560a3ee216cc890f3602a, b2adb4e36ce3f8cef6f88a53d27249a57cf1834f, 139f59fad042b9299ed7cd4c752f5412f23f8bb4, ec362a0318e387f92480628ec840bc5d7f2c9364, 2a14e1421a611f320cf21121e81e434094934612, 5a84b1611125d0f3cdca7ec5b9b9646771e6c1ce, efeeade175c3b7ec075496a5e241536111fabe26, 9e83259d1c8fed616afdbbad574a172f3ba02830, a08dbb6654f35f0c7bee29cf8e08a61a94e6aa36, 50de41ba12c5a1c58b613bc67cdc0beda4e3f040, 760d90eac955e6709f066d660b96c52899827eec.
