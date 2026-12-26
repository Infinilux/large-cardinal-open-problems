# 小型开问题候选榜（2026-12-27）

评分为当前研究策略的主观判断，不是可解性证明。重要性、易攻度均为 1–5（越高越适合优先）；优先研究明确、近期原文列为未解、已有部分结果可利用的子问题。不能保证没有其他研究者或最新未索引的解答；开工前再检索。

|方向|原问题|重要性|易攻度|首个约化任务|
|---|---|---:|---:|---|
|有限图论／优化|[Grigoriev–Faulkner, §3.2 连续顶点覆盖松弛比](https://arxiv.org/pdf/2501.14554#page=7)|3|5|**纸面证明完成**：β(G)≤2β₁(Γ(G))，且同论文 §3.1 的独立集比值精确为 ⌊n/2⌋（n≥2）。[证明](adjacent-math/continuous-graph-relaxation/paper/RelaxationGaps.md)；首版 [Lean 核心](adjacent-math/continuous-graph-relaxation/lean/RelaxationCore.lean) 已云端核查，完整形式化按用户要求后续统一做。|
|无限组合／格论|[Notaro, A solution to Ditor's problem, Q4](https://arxiv.org/pdf/2606.28844#page=22)|4|4|**暂缓，未解决**：[纸面正例、相对拼接反例及全局商链归约](problems/notaro-ladders/paper/LocalExtraction.md)，已证明可缩薄并保留可数锚点；仍缺保留 ℵ₁ 锚点的全局融合。另有[同论文 Q5 的标准坍缩归约](problems/notaro-ladders/paper/MaximalityCollapseReduction.md)。独立研究后暂缓。|
|大基数理想|[Cody Q7.2](https://arxiv.org/pdf/2102.09591#page=35)；[Cody–Holy Q10.8](https://www.cambridge.org/core/journals/journal-of-symbolic-logic/article/ideal-operators-and-higher-indescribability/6A6CD19BC5C6D7BA99EBE9A1077D9A87)|4|3|**暂缓，部分证明**：[所有可由一元及二元着色组合而成的任意有限元着色](problems/cody-pre-ramsey/paper/TwoCoordinateReflection.md) 已证，并保留全部高阶不可描述性。一般多坐标仍缺迭代降元；独立研究未闭合。同论文 Q7.3 有[条件性非饱和判据](problems/cody-pre-ramsey/paper/SubtleIdealSaturationConditions.md)，不计完整解答。|
|ZF 临界基数|[Karagila–Yuan, Critical embeddings, Q4.1](https://link.springer.com/article/10.1007/s00605-026-02215-0)|5|3|**纸面证明完成、独立核查通过**：Q4.1 肯定；Q4.2 不高于单个可测基数。统一支持滤子和轨道拼名：[完整证明](problems/karagila-yuan-critical-embeddings/paper/UniformSupportConstruction.md)。原有界支持版本的[障碍](problems/karagila-yuan-critical-embeddings/paper/EastonSupportObstruction.md)；Q4.3 有[限制性闭包判据](problems/karagila-yuan-critical-embeddings/paper/RestrictedClosureCriterion.md)，未声称一般解。未外审，Lean 待统一。|
|广义描述集合论|[Dimonte–Iannella–Lücke, Q5.1](https://arxiv.org/pdf/2311.00376#page=20)|4|3|把 I2 的完美集论证减弱至一列 <lambda-supercompact。分离第一个参数范围与更强参数版本。|
|I1|[同文 Q5.2](https://arxiv.org/pdf/2311.00376#page=20)|5|2|I0 可推出目标，I2 不能普遍推出；先处理 Σ1 参数的首问，不提前声称整个多层问题。|
|伊卡洛斯|[Dimonte, I0 and rank-into-rank axioms, Q10.8](https://arxiv.org/pdf/1707.02613#page=63)|5|2|在单参数 L(X,V_(lambda+1)) 中分离 weakly proper 和 proper；不能把已知 L(N) 构造当答案。|
|I0 内模型|[同文 Q11.3](https://arxiv.org/pdf/1707.02613#page=65)|5|2|判断 V 是否一定不同于 L(V_(lambda+1))[U_j]；避免隐含使用 V=HOD 或选择公理在内模型成立。|
|强迫/正则性|[MA(I) and a Failure of Separation on the third Level, Q3](https://arxiv.org/pdf/2507.01187#page=17)|4|2|从不可达基数出发同时保持所有投射集 Lebesgue 可测和分离失败。|
|证明论|[Le Houérou–Patey–Yokoyama, Q1.1](https://arxiv.org/pdf/2404.18974#page=2)|5|1|Ramsey pairs 的保守性剩余 ∀Π^0_5 层，2026 年修订版已达 ∀Π^0_4；不重复已知证明。|

优先：先核对 Dimonte LD 两条不等式的纸面证明；然后选择一个清晰的独立子问题。跨领域候选归档于此，具体研究成果应保持独立目录。不能将有条件结论、有限枚举或未复核论文稿标记为完全解决。

## 排除、更新记录

- Chen–He–Lai–Li Conj. 6.1：发现[公开的完整 Lean 证明报告](https://the-omega-institute.github.io/trureturing-mdbook/Problems/chen-he-lai-li-2026-local-average-dominating-stem.html)，不重复攻这道题；该报告未在这里独立复编译。
- Notaro 原论文 Ditor 主问题已在[2026 年后续论文](https://arxiv.org/abs/2606.28844)给出相对 Mahlo 基数的一致性反例；改为此文新 Q4，不把旧问题的结论当未进展。
- Erdős 整数无和子集的 n/3+无界增量问题已由 [Bedert 2025](https://arxiv.org/abs/2502.08624)解决，不列入新榜。

- 2026-12-27 更新：Dimonte 两条小不等式和连续图两条松弛比已有纸面成果；完整自由性与 Notaro Q3/Q4/Q5 仍开放。新题全部纸面优先，Lean 待后续统一完成。
- 2026-12-27 01:27 更新：Cody Q7.2 完成可分解着色特例，原题暂缓；Karagila–Yuan Q4.1/Q4.2 两条纸面证明经独立复核完成。下一项 Dimonte–Iannella–Lücke Q5.1。
