# 小题狂做 · Mathematical Open Problems & Proofs

从文献中的具体问题出发，整理原题、候选证明、反例和 Lean 核验。重点方向是集合论、内模型、大基数、数理逻辑与模型论。

[**在线索引 · 专题与难度分布**](https://infinilux.github.io/xiaoti-kuangzuo/) · [成果分与 4.20 优先线](https://infinilux.github.io/xiaoti-kuangzuo/?mode=actual#explore) · [已发表定理对照](https://infinilux.github.io/xiaoti-kuangzuo/#scale) · [重要性评分规则 v1.3](score-site/RUBRIC.md)

[**预印本合订本 · 第一卷（5 篇，34 页）**](collected-papers/Collected-Preprints.pdf) · [目录与 Hexagon 状态（2 篇公开，3 篇已提交）](collected-papers/README.md)

[按题号找定理](research-audits/branch-review/questions.md) · [18 组推理核验](research-audits/branch-review/README.md) · [预印本 PDF 与 TeX](research-audits/lean-preprint-cores/preprints/README.md) · [研究记录](ResearchBacklog.zh.md) · [来源与归属](PROVENANCE.md) · [English](#english-introduction)

## 最近核验的三个问题

| 原问 | 论文中的关键推理 | 核验入口 |
|---|---|---|
| [Usuba Q3.12](problems/simultaneous-generic-extendibility/PaperProof.md) | 从两个虚可延拓基数出发，检查保持与提升步骤，得到同一扩张中 ω₁、ω₂ 都泛型可延拓。 | [范围与前提](problems/simultaneous-generic-extendibility/lean/README.md) · [`q312`](problems/simultaneous-generic-extendibility/lean/TwoCardinals.lean#L356) |
| [Enayat–Hamkins Remark 3.8](problems/definable-ordinal-pair-partition-failure/PaperProof.md) | 从假设的齐次类推出理论稳定，再由最小新序数项导出真谓词矛盾。 | [范围与前提](problems/definable-ordinal-pair-partition-failure/lean/README.md) · [`both_colours`](problems/definable-ordinal-pair-partition-failure/lean/OrdinalColouring.lean#L433) |
| [Friedman–Gitman–Müller Q2](problems/stable-core-non-idempotence/paper/StableCoreNonIdempotence.md) | 用编码强迫的弱齐次性计算两次稳定核心，得到严格包含 SC(SC(U)) ⊊ SC(U)。 | [范围与前提](problems/stable-core-non-idempotence/lean/README.md) · [`question2`](problems/stable-core-non-idempotence/lean/StableCore.lean#L329) |

以上三项按回答原问所需的推理核验。文献定理、模型数据和背景引理以各工程所列前提为准。

## 按领域浏览 / Browse by subject

点领域名可在主库直接阅读目录。右栏是只包含该领域材料的分支，适合单独浏览。跨领域问题可以从多个目录找到，条目数只计一次。

| 主库目录 / Index | 条目 | 领域分支 / Branch |
|---|---:|---|
| [内模型、大基数与集合论地质学](research-audits/branch-review/subjects/inner-models.md) | 115 | [inner-models](https://github.com/Infinilux/xiaoti-kuangzuo/tree/topics/inner-models) |
| [集合论、选择公理、强迫与基数不变量](research-audits/branch-review/subjects/set-theory.md) | 136 | [set-theory](https://github.com/Infinilux/xiaoti-kuangzuo/tree/topics/set-theory) |
| [数理逻辑、模型论与可计算结构](research-audits/branch-review/subjects/logic-model-theory.md) | 123 | [logic-model-theory](https://github.com/Infinilux/xiaoti-kuangzuo/tree/topics/logic-model-theory) |
| [描述集合论、Borel 与无穷组合](research-audits/branch-review/subjects/infinite-combinatorics.md) | 71 | [infinite-combinatorics](https://github.com/Infinilux/xiaoti-kuangzuo/tree/topics/infinite-combinatorics) |
| [图论、有限组合与极值问题](research-audits/branch-review/subjects/graph-combinatorics.md) | 59 | [graph-combinatorics](https://github.com/Infinilux/xiaoti-kuangzuo/tree/topics/graph-combinatorics) |
| [代数、群论、交换代数与数论](research-audits/branch-review/subjects/algebra-number-theory.md) | 36 | [algebra-number-theory](https://github.com/Infinilux/xiaoti-kuangzuo/tree/topics/algebra-number-theory) |
| [几何、拓扑与分形](research-audits/branch-review/subjects/geometry-topology.md) | 29 | [geometry-topology](https://github.com/Infinilux/xiaoti-kuangzuo/tree/topics/geometry-topology) |
| [分析、概率、动力系统与优化](research-audits/branch-review/subjects/analysis-probability.md) | 44 | [analysis-probability](https://github.com/Infinilux/xiaoti-kuangzuo/tree/topics/analysis-probability) |
| [算法、计算复杂性与自动机](research-audits/branch-review/subjects/algorithms-complexity.md) | 29 | [algorithms-complexity](https://github.com/Infinilux/xiaoti-kuangzuo/tree/topics/algorithms-complexity) |

本次索引的 **642 个条目**包括 [360 个原题目录](problems/)、[148 个相关研究条目](adjacent-math/) 和 [134 份独立研究稿](research-audits/)。同一问题可能涉及多份材料，一个目录也可能有多个分问。已解题数须逐题核对。

## 证明核验 / Verification

- **读论文**　[九篇预印本合订本](research-audits/lean-preprint-cores/preprints/Nine-Preprints.pdf) · [Mitchell 偏序稿](problems/rank-to-rank-universal-countable-mitchell-posets/paper/Mitchell-CountableOrders.pdf) · [纸面研究记录](research-audits/Dot-2026-12-29.md)
- **查结论**　[逐题范围](research-audits/branch-review/questions.md) 区分原题形式、给定前提的推理、局部结果与仅有纸稿的情况。部分证明位于[公共 Lean 工程](research-audits/lean-preprint-cores/README.md)。
- **复核证明**　在对应工程中按 README 运行构建，核对定理类型、公理依赖和实际检查版本。可参考[历史核验台账](research-audits/Dot-Formalization-2026-12-28.md)。预印本和机器核验记录均须另行接受同行评议。

## 分支与维护

完整正本在 [`main`](https://github.com/Infinilux/xiaoti-kuangzuo/tree/main)。[`formalize/preprint-theorem`](https://github.com/Infinilux/xiaoti-kuangzuo/tree/formalize/preprint-theorem) 用于核验中的改动，发布后与主库对齐。九个 `topics/*` 分支从完整正本生成，只供阅读。修改请提交到完整分支。[分类清单](research-audits/TopicBranchManifest.json) · [同步与检查](research-audits/branch-review/MAINTENANCE.md)

## English Introduction

[Interactive index](https://infinilux.github.io/xiaoti-kuangzuo/) · [Published theorem benchmarks](https://infinilux.github.io/xiaoti-kuangzuo/#scale) · [Importance rubric](https://infinilux.github.io/xiaoti-kuangzuo/#method)

This archive follows specific questions from the literature through written arguments, counterexamples and Lean checks. Start with the [question index](research-audits/branch-review/questions.md), [verification scopes](research-audits/branch-review/README.md) or [preprint drafts](research-audits/lean-preprint-cores/preprints/README.md). Each project states the mathematical inputs and the conclusion checked. The subject indexes count directories and manuscripts. A result may be conditional, partial or awaiting review.

Use `main` for the complete archive. The nine `topics/*` branches are filtered reading copies. For a correction, please include the paper, question number, file, theorem and commit in an [issue](https://github.com/Infinilux/xiaoti-kuangzuo/issues).
