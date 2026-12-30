# 论文问题与 Lean 核验

[回到首页](../../README.md) · [按题号找定理](questions.md) · [预印本 PDF 与源文件](../lean-preprint-cores/preprints/README.md) · [分支维护](MAINTENANCE.md)

## 本批核验

**18 组研究主题，10 个 Lean 工程。** 原清单第 4–12 项共用一个工程，其余九组各有独立工程。按论文回答问题所需的推理划定范围。文献结论和模型背景可作为显式输入，每个入口列出了具体前提。不同分问、条件和补充结论见[逐题说明](questions.md)。

| 主题 | 入口 | 核验提交 |
|---|---|---|
| 原第 4–12 项 | [Cores，九组推理范围](../lean-preprint-cores/README.md) | [75a16a39](https://github.com/Infinilux/xiaoti-kuangzuo/commit/75a16a3968b80e9b35309bb93b27fde7f40b63b4) |
| Ben-Neria–Müller Q5.1、Q5.2 | [有界编码的树序实现](../../problems/rank-to-rank-universal-countable-mitchell-posets/lean/README.md) · [预印本](../../problems/rank-to-rank-universal-countable-mitchell-posets/paper/Mitchell-CountableOrders.pdf) | [3a9865b5](https://github.com/Infinilux/xiaoti-kuangzuo/commit/3a9865b5df6225abe25063e7a5f1189aa747875b) |
| Garti Q3.3 | [后继基数立方](../../problems/all-successors-cube-in-cube-negative/lean/README.md) | [017b0633](https://github.com/Infinilux/xiaoti-kuangzuo/commit/017b063337a995317c0ecf3a57d55d65d00f6063) |
| Hamkins–Yao Q18、Q19 | [迭代 HOD 地基与稳定化](../../problems/iterated-hod-grounds/lean/README.md) | [20c295db](https://github.com/Infinilux/xiaoti-kuangzuo/commit/20c295db4ffca87f5b37916498181366f6c0cb64) |
| Bahrke–Trang Q3 | [无限独立族的严格扩张](../../problems/determinacy-reaping/lean-q3/README.md) | [1bca626a](https://github.com/Infinilux/xiaoti-kuangzuo/commit/1bca626a7d47f38cbabd9eb2fbe58972720c6f8f) |
| Feller–Holy Q29(1)、(4) | [排除 ℵ_{ω₁} 与 L 中的不可达下界](../../problems/compact-cardinal-consistency-strength/lean/README.md) | [e3835b39](https://github.com/Infinilux/xiaoti-kuangzuo/commit/e3835b39e81690738d6f6f717d181e6ded782d28) |
| Chan–Jackson–Trang Q8.1(ii) | [超积的 Łoś 障碍](../../problems/determinacy-supercompact-measure-los-failure/lean/README.md) | [fdab304b](https://github.com/Infinilux/xiaoti-kuangzuo/commit/fdab304bbf713f6295eb76eb0b4fcaec764e1bc4) |
| Usuba Q3.12 | [次完全提升与两个泛型可延拓基数](../../problems/simultaneous-generic-extendibility/lean/README.md) · [定理](../../problems/simultaneous-generic-extendibility/lean/TwoCardinals.lean#L356) | [762924dd](https://github.com/Infinilux/xiaoti-kuangzuo/commit/762924dd72bbc3dfc9d6cf7e0a01540decf6ce57) |
| Enayat–Hamkins Remark 3.8 | [序数对着色、旧见证与真谓词矛盾](../../problems/definable-ordinal-pair-partition-failure/lean/README.md) · [定理](../../problems/definable-ordinal-pair-partition-failure/lean/OrdinalColouring.lean#L433) | [b3132542](https://github.com/Infinilux/xiaoti-kuangzuo/commit/b31325423d47fe1168971d08b7b2fd788e9d13ac) |
| Friedman–Gitman–Müller Q2 | [稳定核心的严格下降](../../problems/stable-core-non-idempotence/lean/README.md) · [定理](../../problems/stable-core-non-idempotence/lean/StableCore.lean#L329) | [00f85aaf](https://github.com/Infinilux/xiaoti-kuangzuo/commit/00f85aaf9c9c54d2883c3f9b0de7f27696961f2d) |

上表指向各工程经过构建、检查公理依赖和 `leanchecker --fresh` 重放的版本。Lean 版本为 4.36.0。Mitchell 项限于有界编码和树序主证明。部分工程还需要匹配版本的 Mathlib，请在各自目录中按说明复现。

## 如何理解结论

- **定理范围**　[逐题数据](focus.tsv) 还列出其他工程、纸稿和不同分支，以便区分同一目录下的多道题。这里的 18 组以表中任务计，不能直接换算成独立开放问题数量。
- **逻辑前提**　`#print axioms` 显示 Lean 常量的公理依赖。模型、语义、选择原理或文献定理若作为参数传入，仍须阅读定理类型。
- **发表状态**　预印本草稿和证明检查分别记录。检索未找到先例不能确立优先权，机器检查也不能替代对照原论文和专家评审。

## 容易混淆的结果

- [DKO Q4.4](../../problems/dko-q44-rank-berkeley-strength/PaperProof.md) 以修订后的 §§1–3 为准。旧台账写的秩伯克利等一致性已撤回。实际检查的是 [DKO.corrected](../lean-preprint-cores/Cores/DKO.lean)。[DKO Q3.3 第二问](../../problems/choiceless-sort-logic/lean-yesmetazfc/README.md) 是另一题。
- [第 4–12 项公共 Lean 工程](../lean-preprint-cores/README.md) 横跨数个领域。GL 与 Grz 同一定理的两种有限框架语义算一个任务组。Cano 稿件和两篇模态逻辑稿件在 research-audits 下。Q6.6 的 ultrahuge、super n-huge 和补强版本分别查。Q3.17 两个分支也分别查。
- [Garti Q3.3](../../problems/all-successors-cube-in-cube-negative/lean/README.md) 是三维分割关系。[Garti–Hayut Q3.4](../../problems/magidor-i0-nonlimit/PaperProof.md) 是 I0 与 Magidor 性。[BHP Q3.16](../../problems/random-algebra-almost-refinement/PaperProof.md) 讨论分割的几乎加细。[Brendle–Parente Q5.3](../../problems/random-algebra-tukey/paper/MeasureAlgebraCHNonmaximal.md) 则讨论 CH 下的非 Tukey 极大超滤子。
- [Mitchell 偏序](../../problems/rank-to-rank-universal-countable-mitchell-posets/lean/README.md) 有一套有界编码的主证明、两个含分段核查的 ZIP，以及独立的有限种子计算和永久间隙论证。Q5.1、Q5.2 共用主构造。旧下降二叉树稿不重复计。[PS1C](../../problems/ps1c-supercompact-powerset-definability/PaperProof.md) 和 [Abelian Nielsen–Schreier](../../problems/abelian-nielsen-schreier-choice/PaperProof.md) 都有目录外验证。
- [Osinski Q7.4](../../problems/choiceless-sort-logic/lean-ultraexacting-native/README.md) 的已检版本使用统一常量扩张。任意词汇版需另核。[Bahrke–Trang Q1](../../problems/determinacy-reaping/lean-yesmetazfc/README.md) 的源码只验证 Q1。Q3 另有有限计数论证。[Karagila–Yuan 的 Mathlib 定理](../../problems/karagila-yuan-critical-embeddings/lean/KYPortableQ42Complete.lean#L87) 与 [YesMetaZFC 路线](../../problems/karagila-yuan-critical-embeddings/lean-yesmetazfc/README.md) 分列。此轮对前者只核对入口。
- [稳定核心 Q2](../../problems/stable-core-non-idempotence/lean/README.md) 只需一个严格下降例子。Q3 的充分条件另记为部分纸面结果。Enayat–Hamkins 的图复杂度补充和 Usuba 的次适当强迫补充也单独保留。

## 全库查找

2026 年 12 月 30 日整理时以 [762924dd](https://github.com/Infinilux/xiaoti-kuangzuo/commit/762924dd72bbc3dfc9d6cf7e0a01540decf6ce57) 为研究文件来源。未改动的领域保留前次内容一致的来源提交。版本见 [snapshot.json](snapshot.json)，[整理前的比较](https://github.com/Infinilux/xiaoti-kuangzuo/blob/a53aa1a168f93aff5c80e0690be6b599573fb044/research-audits/branch-review/README.md) 可追溯此前的遗漏和两边独有的工作。

| 范围 | 核对结果 |
|---|---|
| [主领域清单](subjects.tsv) | 612 个研究条目，每个有且仅有一个主领域。另单列 10 份综合记录。 |
| [交叉索引](crosswalk.tsv) | 29 个条目有跨领域入口。按原问选主领域，其他领域给出链接和理由。 |
| 九个领域分支 | 清单下 3,160 个文件与完整正本逐一相同，其中 1,923 个 Lean 源文件。 |
| 主库公共材料 | 58 个 Lean 文件独立存放，包括公共工程、PFA 工程和单文件核查。正本共 1,981 个 Lean 文件。 |
| ZIP 内材料 | 5 个压缩包内有 98 个 Lean 文件，按内容去重后为 96 个。压缩包成员与上面的文件数分开统计。 |

有 17 个条目的源码只在其他目录或压缩包中匹配到。台账评分保留原行及原尺度。文件盘点和逐题重放范围不同，本轮没有重编全库。

## 生成可搜索的本地目录

在包含所有分支历史的完整副本内，使用 Python 3.10 以上版本和 Git。以下命令从仓库根目录运行。

~~~sh
python -B research-audits/branch-review/check_snapshot.py
python -B research-audits/branch-review/review.py ../branch-report
~~~

打开生成的 `../branch-report/index.html`，可按作者、题号、领域、定理名或文件名检索。目录含 `entries.tsv`、`changes.tsv`、`archives.tsv` 和 `report.json`。要看本地的最新远端引用，可改用 `review.py ../branch-live --current`。
