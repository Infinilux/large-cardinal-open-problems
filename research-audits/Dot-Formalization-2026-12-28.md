# 2026-12-28 小题狂做｜Lean 形式化核验台账（Dot）

本台账按原题的精确陈述与证明计录，不要求重写论文全文。严格区分 **完整原题形式化**、**引用前提下的条件形式化**、**核心子引理/特殊情形** 与 **有限计算证书**；不得将前三者混称为完整结论。每项注明实际定理名、来源提交、Lean 版本、编译及公理核验。已由其他协作者完成的工作仅注明独立复核，不重复计成果。此表不改变已有纸面证明确认计数，亦非同行评审。

## 独立复核的既有 Lean 成果

| 原题 | 范围 | Lean 文件、正本提交 | 实际检查 |
|---|---|---|---|
| Sato [arXiv:2608.29708v2 P6.31](https://arxiv.org/pdf/2608.29708v2#page=40) | 其他协作者；全称 Ax⊆六个可选模态公理，实际 Hilbert 证明系统的 CK+Ax+EM 与 K 等价，当且仅当包含 N◇ 及 FS2/wCD/CD 至少一个；`SatoClassicalCollapse.problem_6_31`。原文定义与文件陈述相符。 | [ClassicalCollapse.lean](../problems/classical-modal-collapse/lean/ClassicalCollapse.lean) [976431e](https://github.com/Infinilux/xiaoti-kuangzuo/commit/976431efaec89f77cffab1591a571728d99674cc) | 取不可变提交文件逐字节，本地独立 Lean 4.36.0 `-DwarningAsError=true` exit 0；公理 [propext, Classical.choice, Quot.sound]；无 sorry/admit。 |

## 本轮新形式化

等待各独立问题完成核验后逐项追加。
