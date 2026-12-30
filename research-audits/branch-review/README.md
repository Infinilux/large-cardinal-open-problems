# 全分支核对与形式化入口

本页核对 2026 年 12 月 30 日的 [main 正本](https://github.com/Infinilux/xiaoti-kuangzuo/tree/27d6272105ea4f6893bdc27ea3587c1be432cd22)、[开发分支](https://github.com/Infinilux/xiaoti-kuangzuo/tree/20c295db4ffca87f5b37916498181366f6c0cb64) 和全部 9 个领域镜像。精确版本见 [snapshot.json](snapshot.json)。[逐题表](focus.tsv) 记录题号、具体分支、Lean 入口和假设范围。本轮已纳入 [main 新增的 16 个文件](https://github.com/Infinilux/xiaoti-kuangzuo/commit/27d6272105ea4f6893bdc27ea3587c1be432cd22)。每条记录可展开查看同路径的实际源码。

## 选题时先分开三个问题

1. **在哪个领域找。** [领域清单](../TopicBranchManifest.json) 把每个路径分配给一个镜像。[补充表](subjects.tsv) 给清单外的目录与研究稿建议检索位置，[交叉索引](crosswalk.tsv) 另列交叉领域和七处主类调整建议。保留原路径和来源，不回并筛选过的镜像。
2. **论文回答了哪一问。** 一个题号可以有多个分支。一套论证也可以覆盖两问。补充、已知结果的独立重证和已撤稿件分别说明。重要性只引[原榜](../../ResearchBacklog.zh.md)对应行。旧榜整数、后续小数评分和单独的主观推荐不能合成精确全库名次。一个目录若同时有不同子问题，保留各条原始链接。
3. **Lean 实际证明了什么。** 先查正本、开发分支、公共工程、独立检查和压缩包。再读定理及其假设，用对应版本的构建和公理记录确认。单个文件、通过构建、有限框架语义的定理、给定接口的推论、原题形式的定理是不同层次。本盘点没有逐一重新编译全库。

## 全部分支的文件差异

在各镜像的清单路径内按相对路径和 Git blob 逐文件比较。表中“看不到”指正本同路径含 Lean，镜像内一份 Lean 都没有的条目。源码包括检查文件，排除压缩包内部的成员。

| 镜像 | 清单条目 | 仓库正本 .lean | 镜像 .lean | 少的 .lean | 看不到 |
|---|---:|---:|---:|---:|---:|
| inner-models | 89 | 1,255 | 655 | 600 | 3 |
| set-theory | 103 | 167 | 2 | 165 | 37 |
| logic-model-theory | 58 | 199 | 8 | 191 | 15 |
| infinite-combinatorics | 50 | 47 | 1 | 46 | 17 |
| graph-combinatorics | 51 | 80 | 76 | 4 | 3 |
| algebra-number-theory | 33 | 63 | 39 | 24 | 9 |
| geometry-topology | 27 | 35 | 12 | 23 | 4 |
| analysis-probability | 38 | 22 | 16 | 6 | 4 |
| algorithms-complexity | 26 | 16 | 11 | 5 | 5 |
| 合计 | 475 | 1,884 | 820 | 1,064 | 97 |

- 正本共有 1,962 个 .lean 文件，其中 78 个在上述清单路径之外。开发分支有 1,957 个 .lean 文件。两分支按路径取并集为 1,973 个。正本独有 16 个，开发分支独有 11 个，两边都有的文件中有两份内容不同（公共工程的入口与审计）。
- 475 个路径的分配无重叠，与镜像实际路径相符。104 个条目有文件差异。镜像共少 1,219 个文件，另有 2 个文件内容不同，均属于 Karagila–Yuan 的说明与检查脚本。共同路径上的 Lean 源码无内容差异。集合论镜像首页标 104 项，实际与清单同为 103 项。分析镜像的首页没列出 invariant-sigma-algebra-periodicity 和 stone-perfect-measures，算法镜像的首页没列出 tree-admissible-matchings。
- 5 个 ZIP 共 98 份 Lean 源码，按原始字节去重 96 份。两个 PS1C 包里的 PS1CProofCheck 与 PS1CLiftCheck 各重复一次。另有 17 个条目同路径无源码，在公共工程、其他目录或压缩包能找到关联证明。
- 额外 7 个目录和 130 份独立研究稿没有进入原清单。另排除 10 份台账。合计 612 个检索路径。原稿、加强稿、源码目录、同题多份子稿可能分别占行，不能换算成解决题数。

## 开发分支中单独核对的题目

- [Garti Q3.3](../../problems/all-successors-cube-in-cube-negative/lean/Cube.lean) 的后继基数立方结论只需基数无限。独立工程有 4 个 Lean 源文件。
- [Hamkins–Yao Q18、Q19](../../problems/iterated-hod-grounds/lean/README.md) 共用同一份证明。给定相对迭代定理和地基背景，验证普通迭代的极限步骤及有基岩时的稳定性。未把 Q20 计入。
- 公共工程增加了 6 个 Lean 文件。其中 [Q6.6 的 super n-huge 分问](../lean-preprint-cores/Cores/SuperHuge.lean) 与原清单的 ultrahuge 分开。另 5 个给出 [Q3.16 的约化幂推论](../lean-preprint-cores/Cores/ReducedPower.lean)，不另计原问题。

## 会影响研究判断的几处更正

- [DKO Q4.4](../../problems/dko-q44-rank-berkeley-strength/PaperProof.md) 以修订后的 §§1–3 为准。旧台账写的秩伯克利等一致性已撤回。实际检查的是 [DKO.corrected](../lean-preprint-cores/Cores/DKO.lean)。[DKO Q3.3 第二问](../../problems/choiceless-sort-logic/lean-yesmetazfc/README.md) 是另一题。
- [第 4–12 项公共 Lean 工程](../lean-preprint-cores/README.md) 横跨数个领域。GL 与 Grz 同一定理的两种有限框架语义算一个任务组。Cano 稿件和两篇模态逻辑稿件在 research-audits 下。Q6.6 的 ultrahuge、super n-huge 和补强版本分别查。Q3.17 两个分支也分别查。
- [Garti Q3.3](../../problems/all-successors-cube-in-cube-negative/lean/README.md) 是三维分割关系。[Garti–Hayut Q3.4](../../problems/magidor-i0-nonlimit/PaperProof.md) 是 I0 与 Magidor 性。[BHP Q3.16](../../problems/random-algebra-almost-refinement/PaperProof.md) 讨论分割的几乎加细。[Brendle–Parente Q5.3](../../problems/random-algebra-tukey/paper/MeasureAlgebraCHNonmaximal.md) 则讨论 CH 下的非 Tukey 极大超滤子。
- [Mitchell 偏序](../../problems/rank-to-rank-universal-countable-mitchell-posets/lean/README.md) 有一套有界编码的主证明、两个含分段核查的 ZIP，以及独立的有限种子计算和永久间隙论证。Q5.1、Q5.2 共用主构造。旧下降二叉树稿不重复计。[PS1C](../../problems/ps1c-supercompact-powerset-definability/PaperProof.md) 和 [Abelian Nielsen–Schreier](../../problems/abelian-nielsen-schreier-choice/PaperProof.md) 都有目录外验证。
- [Osinski Q7.4](../../problems/choiceless-sort-logic/lean-ultraexacting-native/README.md) 的已检版本使用统一常量扩张。任意词汇版需另核。[Bahrke–Trang Q1](../../problems/determinacy-reaping/lean-yesmetazfc/README.md) 的源码不能替代同目录的 Q3。Karagila–Yuan 两个工程也不能仅凭源码规模判为完成。

## 复现

在有完整历史和上述提交的副本里，用 Python 3.10 或以上版本执行以下命令。脚本只读 Git 对象，输出到指定目录，不检出、更新或推送任何分支。

~~~sh
python -B research-audits/branch-review/review.py ../branch-report
python -B research-audits/branch-review/review.py ../branch-live --current
~~~

第一条复现固定提交，第二条使用本地最新的 origin/* 引用。需要更新远端状态时先单独执行 git fetch origin。打开生成的 index.html 可按学科、路径、题号和证明入口检索。entries.tsv 记录目录和稿件，changes.tsv 记录每个文件的变化，archives.tsv 记录包内源码路径与 SHA-256，report.json 含完整数据。没有匹配到代码只能作为下一步人工核查的条件。
