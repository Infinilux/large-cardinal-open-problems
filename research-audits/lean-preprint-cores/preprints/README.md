# 九篇预印本草稿

[合订本 PDF，共 55 页](Nine-Preprints.pdf) · [Lean 证明范围及复核命令](../README.md)

每一份 PDF 对应同名的独立 XeLaTeX 源文件。合订本首页的目录和书签可以直接跳到正文。各篇从第 1 页独立编号。

| 编号 | 题目 | 独立 PDF | 源文件 | 合订本起始页 | Lean 入口 |
| --- | --- | --- | --- | --- | --- |
| 4 | ZF 中二阶逻辑的紧致性 | [共 4 页](04-SecondOrderCompactness.pdf) | [TeX](04-SecondOrderCompactness.tex) | 2 | `DKO.corrected` |
| 5 | I0 基数的非 Magidor 极限 | [共 8 页](05-NonMagidorLimit.pdf) | [TeX](05-NonMagidorLimit.tex) | 6 | `Magidor.common_condition` |
| 6 | 全局 GCH 保持 ultrahuge | [共 8 页](06-UltrahugeGCH.pdf) | [TeX](06-UltrahugeGCH.tex) | 14 | `Ultrahuge.preserve` |
| 7 | ZFC 中无 P-point 的半选择余理想 | [共 4 页](07-SemiselectiveCoideal.pdf) | [TeX](07-SemiselectiveCoideal.tex) | 22 | `Cano.Stationary.coideal` |
| 8 | GL 与 Grz 一致插值的精确指数阶 | [共 8 页](08-UniformInterpolation.pdf) | [TeX](08-UniformInterpolation.tex) | 26 | `Modal.gl_grz` |
| 9 | 可测 Laver 钻石的定义域反例 | [共 4 页](09-MeasurableLaverDomains.pdf) | [TeX](09-MeasurableLaverDomains.tex) | 34 | `Laver.canonical` |
| 10 | 随机代数几乎加细序的 Tukey 型 | [共 4 页](10-RandomAlgebraTukey.pdf) | [TeX](10-RandomAlgebraTukey.tex) | 38 | `RandomPart.equivalence` |
| 11 | 全局 GCH 下两类正确目标的保留 | [共 6 页](11-CorrectTargets.pdf) | [TeX](11-CorrectTargets.tex) | 42 | `Correct.global / FiniteLift.ultrastrong` |
| 12 | 强紧性的 Woodin 极限端点 | [共 8 页](12-WoodinLimit.pdf) | [TeX](12-WoodinLimit.tex) | 48 | `WSC.reduction` |

## 复编和范围

在一个独立目录中，用 XeLaTeX 对同一源文件连续编译两次即可。字体使用 TeX Gyre Pagella 及 TeX Gyre Pagella Math，图表和参考文献均写入源文件。合订本与单篇的正文相同。

各篇最后的 Verification and scope 给出 Lean 定理、使用的外部输入和验证范围。第 4 篇只保留修订后的 ZF 结论。第 6 篇只讨论 ultrahuge 分支。第 8 篇对有限框架上按不同子公式计数的 DAG 大小给出形式证明。第 10 篇的 RandomPart.Coin.reduced_power 包含同题约化幂的两条指标族推论。第 11 篇合并两个分支。第 12 篇按定理 4.2 处理 Q5.4，保留 GCH，并另述字面交叉引用。

作者栏沿用仓库英文稿件 Suhan Li。各篇标明 AI 协助及尚未外审。编译稿未提交任何预印本平台。
