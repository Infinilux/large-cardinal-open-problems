# 小题狂做 · Mathematical Open Problems & Proofs

## 中文介绍

本仓库是一份数学开放问题及其证明的研究集合，旨在从已发表的数学文献中筛选具有明确表述、值得研究的问题，并尝试给出严谨的证明、反例或可验证的部分结果。

研究范围以集合论、数学逻辑、大基数理论（包括 I0、rank-into-rank 与伊卡洛斯基数）为主，同时延伸至组合数学、格论、图论以及其他相关数学方向。每个问题保留独立的研究目录，收录原始问题与出处、纸面证明、相关引理、反例和可复现的 Lean 形式化代码（如适用）。

我们重视数学论证的完整性和可核查性，明确区分完整证明、条件归约、仍需核查的证明稿及尚未解决的问题。Lean 核验的范围以各问题目录中的记录为准，不以抽象引理的通过代替整个定理的形式化。研究成果会随进展持续更新。

来源与历史归属说明见 [PROVENANCE.md](PROVENANCE.md)。

## 按领域浏览

以下分类分支保存相应领域的题目及完整证明文件，`main` 保留全量研究记录。

- [内模型、大基数与集合论地质学](https://github.com/Infinilux/xiaoti-kuangzuo/tree/topics/inner-models)
- [集合论、选择公理、强迫与基数不变量](https://github.com/Infinilux/xiaoti-kuangzuo/tree/topics/set-theory)
- [数理逻辑、模型论及可计算结构](https://github.com/Infinilux/xiaoti-kuangzuo/tree/topics/logic-model-theory)
- [描述集合论、Borel 与无穷组合](https://github.com/Infinilux/xiaoti-kuangzuo/tree/topics/infinite-combinatorics)
- [图论、有限组合与极值问题](https://github.com/Infinilux/xiaoti-kuangzuo/tree/topics/graph-combinatorics)
- [代数、群论、交换代数与数论](https://github.com/Infinilux/xiaoti-kuangzuo/tree/topics/algebra-number-theory)
- [几何、拓扑与分形](https://github.com/Infinilux/xiaoti-kuangzuo/tree/topics/geometry-topology)
- [分析、概率、动力系统与优化](https://github.com/Infinilux/xiaoti-kuangzuo/tree/topics/analysis-probability)
- [算法、计算复杂性与自动机](https://github.com/Infinilux/xiaoti-kuangzuo/tree/topics/algorithms-complexity)

[分类清单与同步规则](research-audits/TopicBranchManifest.json) · [新成果台账](research-audits/Dot-2026-12-27.md)

## English Introduction

This repository is a research collection of mathematical open problems and their proofs. Its goal is to identify precisely formulated, worthwhile questions from the mathematical literature and develop rigorous arguments, counterexamples, or verifiable partial results.

The main focus is set theory, mathematical logic, and large-cardinal theory (including I0, rank-into-rank axioms, and Icarus sets), with additional work in combinatorics, lattice theory, graph theory, and related areas of mathematics. Each problem has its own directory containing source references, written arguments, supporting lemmas, counterexamples, and reproducible Lean formalizations where applicable.

The collection prioritizes correctness, clarity, and verification. Complete proofs, conditional reductions, preliminary arguments awaiting review, and unresolved questions are distinguished explicitly. Lean verification is documented at the level actually checked; verification of an abstract lemma is not presented as a formalization of an entire theorem. The repository is updated as the research progresses.

See [PROVENANCE.md](PROVENANCE.md) for source attribution and history.
