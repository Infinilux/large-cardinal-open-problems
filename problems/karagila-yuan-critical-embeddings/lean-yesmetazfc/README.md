# Karagila–Yuan Q4.1 / Q4.2 的 YesMetaZFC 形式化

本目录是独立的 Lean 4.36.0 工程。与 [Mathlib 工程](../lean/) 共享数学问题和证明思路，两个工程没有互相导入。以下结论使用 YesMetaZFC 的一阶集合论语言和推导关系。

**Q4.2 的预备模型、相对泛型存在性以及具体 Easton 对称系统的构造和 ZF 保持定理已经证明。完整上界仍未形式化。** 最适合从 [Ready.lean](KY/Ready.lean) 的 `KY.ready` 开始读。它只有一个前提，即 `Consistent Source`。这里没有要求外部良基性、标准自然数、可数传递模型、初始正规测度、局部 GCH 或给定泛型滤子。

## 已证明的相对一致性结论

| Lean 定理 | 精确范围 |
| --- | --- |
| [`preparedEquiconsistent`](KY/Prepared.lean) | ZFC + 存在可测基数，与 ZFC + 存在同一个 κ 上的正规测度和局部等式 2^κ = κ⁺ 等一致。 |
| [`criticalEquiconsistent`](KY/Positive.lean) | ZF + 存在临界点为 κ 的内部初等嵌入 V_{κ+1} → Y，Y 传递，与 ZFC + 存在可测基数等一致。这里的结论没有超幂不闭合条款。 |
| [`targetLower`](KY/Sentence.lean) | 本工程的一阶充分条件 `Target` 的一致性推出 `Source` 的一致性。 |
| [`constructionTransfer`](KY/Construction.lean) | ZF 加上构造数据的单个闭句的一致性推出 `Target` 的一致性。 |
| [`preparedUpper`](KY/Ready.lean) | 若能给出 `PreparedRequests` 的证明，则 `Consistent Source → Consistent Target`。此处的前提仍未解除。 |

### 从可测基数到局部 GCH

取源模型中的非主 κ 完备超滤子 U，转入它的谓词 Jensen 内模型 J[U]。在这个内模型中仅使用它自己的幂集。由 [Inner.lean](KY/Inner.lean) 的 `traceExists`、`traceUltra`、`traceComplete` 和 `traceMeasurable`，U 在该幂集上的迹 u 是内模型中的集合，并见证同一个 κ 可测。

[Jensen.lean](KY/Jensen.lean) 的 `tracedUniverse` 证明内模型的每一个集合均出现在内模型以 u 为谓词计算的 Jensen 层级中。关键是把内层级沿包含映射送回原模型，在该层上比较两个谓词并用层的唯一性。接着 `predicatePower` 在内模型中应用 YesMetaZFC 的谓词子集凝聚和层的大小界。令 θ 为 κ 的 Hartogs 数。每个 κ 的子集均在第 θ 层出现，该层可注入 θ，故幂集与 θ 等势。最后在内模型中正规化测度。

这条证明通过换模型完成预备步骤，不要求源模型本身的幂集保持不变。其结论只涉及该 κ 的局部等式。[Prepared.lean](KY/Prepared.lean) 给出纯一阶闭句、模型构造、两个方向的一致性推导及外部可数模型。[Ready.lean](KY/Ready.lean) 进一步取出实际的内部双射图 κ⁺ → P(κ)。

## 泛型和提升

* [`Order.externalThrough`、`Order.traceIff`](KY/Traces.lean) 给出任意正条件上的外部滤子，并证明全局稠密迹与条件以下的局部泛型定义相互转换。每个测试集由地面模型中的一个对象编码。`Order.outside` 证明在无原子情形下，该滤子在正条件上的成员关系不可能由地面集合编码。
* [`genericFromCon`](KY/Generic.lean) 同时给出整个泛型扩张满足 ZFC 和外部可数性。对称子模型的 ZF 证明见下节。
* [`liftsFromCon`](KY/MeasuredGeneric.lean) 与 `ready` 对每个内部 κ-cc 的偏序和指定正条件构造地面泛型及正规超幂泛型。通过内部极大反链证明拉回的滤子泛型，再以名字的像得到初等提升。这里的链条件要求每个内部反链能注入某个 μ ∈ κ。
* [`Split.chooseTail`、`Split.afterTail`](KY/TailFirst.lean) 和 [`tailFirstLift`](KY/SplitLift.lean) 给出另一条路线。在给定精确积序分解和嵌入作用时，先选择一个尾部滤子，再对任意指定头部条件构造合适的头部泛型。尾部滤子也可以由外部指定，只须满足截面条件。这不保证尾部滤子在地面模型中有编码。
* [Guard.lean](KY/Guard.lean)、[Submodel.lean](KY/Submodel.lean) 和 [LiftGeneric.lean](KY/LiftGeneric.lean) 处理可定义的非空遗传名字类。通过名字商构造模型，证明原子语义、任意标准公式的真值引理和提升的初等性。[splitForcingIff](KY/SplitTransfer.lean) 允许固定尾部后只测试相容的头部泛型。

## 对称子模型的 ZF 证明

[`Basis.zf`](KY/Basis.lean) 从地面 ZF、相对泛型和一个支撑基推出遗传对称名字模型满足 ZF，包括带任意有限参数的全部分离和收集模式。`Basis` 的定义只涉及名字和偏序。群是一个地面集合，群元素是条件自同构图，保持一个最大正条件。基非空、可共同细化，且在共轭下可细化。原始名字谓词的读法是“某一层的所有自同构都固定该名字”。层指标可以使用模型自己的自然数。

| 证明环节 | Lean 实现 |
| --- | --- |
| 遗传闭包 | [Hereditary.lean](KY/Hereditary.lean) 用一个对子名字封闭的地面集合见证遗传性，证明对子名字、父名字构造及自同构像的封闭。 |
| 群作用与支撑 | [Symmetry.lean](KY/Symmetry.lean) 证明所有受限强迫公式在自同构下不变。[Supports.lean](KY/Supports.lean) 从有限个参数的共同支撑推出分离名字受支撑。 |
| 收集 | [OrbitHull.lean](KY/OrbitHull.lean) 在地面模型内把有界名字集扩成群轨道的并。[WitnessBound.lean](KY/WitnessBound.lean) 对每个名字、条件和固定参数组合，在地面模型内给出统一见证界。无需在对称模型里同时选代表。 |
| 分离与幂集 | [Cuts.lean](KY/Cuts.lean) 构造分离名字。[PoolSets.lean](KY/PoolSets.lean) 对每个子集以成员关系再切一次原名字，得到位于同一个地面幂集中的代表，由此证明幂集公理。 |
| 无穷与完整 ZF | [SymmetricZF.lean](KY/SymmetricZF.lean) 在地面模型中用内部归纳处理检查名字。[PoolZF.lean](KY/PoolZF.lean) 逐项验证一阶 ZF。 |

[`Basis.pair`](KY/SymmetricTransfer.lean) 把这套证明用于正规超幂和内部 κ-cc 偏序，得到一对满足 ZF 的对称商模型及其初等提升。[`conditionAfterTail`](KY/FromLift.lean) 在有积序分解、指定尾部和提升的几何数据时，给出加强条件，强迫全部 ZF 及构造闭句。

一般转移入口是 [`symmetricUpper`](KY/SymmetricTransfer.lean)。在每个外部可数预备模型中证明 `ForcesOnBasis M constructionSentence` 即可。它把尚待证明的部分写成一个偏序、一个可定义支撑基和一个强迫构造闭句的正条件。构造闭句要求内部临界秩图、在 κ 的子集上一致的任意高秩限制、可数分层和轨道列数据。导出超幂及不闭合结论的步骤见 [Construction.lean](KY/Construction.lean)。

## 具体的 Easton 对称系统

[`Product.fromCon`](KY/EastonGround.lean) 只假设 `Consistent Source`。它构造外部可数的预备模型，给出同一 κ 上的正规测度、局部 GCH，以及下述偏序和支撑基。每个正条件都属于某个相对泛型滤子，相应的遗传对称名字商满足 ZF。[`Product.upper`](KY/EastonGround.lean) 把构造偏序和支撑基的工作从 `symmetricUpper` 的调用方移去，余下的命题是对这个具体系统找到一个强迫 `constructionSentence` 的正条件。

* [EastonStages](KY/EastonStages.lean) 从 κ 以下的不可达点集 T 中分离出 A，即存在与 T 不交的闭无界集的不可达点。给定 β < κ，取 β 以上最小的不可达点 α，区间 (β,α) 见证 α ∈ A。内部宽度由 Hartogs 数 α⁺ 给出，已证明正则且严格小于 κ。截点为 κ 以下的正则基数和 κ 本身。
* [EastonSeed](KY/EastonSeed.lean) 和 [Paper.gap](KY/EastonGround.lean) 证明正规超幂的恒等种子 k 不属于 j(A)。对 k 上的任意内部 club 取地面迹，把其极限点公式沿正规测度反射，在 T 中得到一个这样的极限点。其像属于该 club，也属于 j(T)。这里 k 的成员恰为 j 作用在 κ 的成员上的像。
* [EastonCells](KY/EastonCells.lean) 和 [EastonOrder](KY/EastonOrder.lean) 在地面中编码 (α,n,ξ,δ,b) 的集合，b 用空集和 ω 标记。偏序是逆包含序，空条件为最大元。每个活跃 α 的所有行、位指标有一个公共的 α⁺ 以下界，对每个正则截点另有支撑界。
* [EastonGroup](KY/EastonGroup.lean) 在条件集的平方的幂集中分离出保块的行作用自同构图，要求正反向的行传送、逐坐标有界移动和 Easton 支撑。[EastonTower](KY/EastonTower.lean) 用一个地面关系编码统一的 Hₙ，并证明共轭保持同一层。关系加上空集作为被排除标签，标签不属于条件集，也不会增加关系条目。[EastonBasis](KY/EastonBasis.lean) 用固定的一阶公式读取这条链，构造 `Guarded.Basis` 并证明每个遗传对称名字都有一个内部自然数支撑。

## 还缺什么

1. 将超幂中种子处的空缺推进为整个偏序和群的头尾分解，落实尾部泛型的地面编码或给出满足同一提升要求的替代证明。外部尾部滤子存在本身不足以保证这种编码。
2. 在同一个对称模型中验证提升的目标包含、集合限制图、临界点、支撑作用和 Cohen 族。具体输入见 [`Geometry`](KY/FromLift.lean) 和 [`Realization`](KY/Assembly.lean)。[InternalTruth.lean](KY/InternalTruth.lean) 已处理模型内部认作公式的非标准编码，无须把它们译成外部有限语法。
3. [Sentence.lean](KY/Sentence.lean) 的 `Target` 是单独给出的充分条件。它要求同一 κ 上的临界秩图、正规测度、可数分层、代表族的极小元条件及对所有内部临界秩图的遗漏性质。[globalMeaning](KY/Global.lean) 对任意具有源模型内集合限制图的临界初等映射和成员封闭的传递内目标，构造在整个目标外的 ω 序列。[`noClosedBelow`](KY/Definable.lean) 进一步证明，对可由源模型的一阶公式和任意有限个集合参数定义的坍塌后映射，限制图由 ZF 自动给出。它排除了所有这类临界初等映射的目标在 κ 的内部 Hartogs 数以下的相对闭性。这里测试的是源模型拥有的函数图，只要求各值分别落在目标里。仍需把具体超幂的坍塌表示与这个可定义性条件对接。不能把这里的 `Target` 与另一个工程的 `PhiKY false` 直接视为定义相等。
4. [FiniteTransfer.lean](KY/FiniteTransfer.lean) 从 Hilbert 证明中抽取实际有限支持。[DenseTransfer.lean](KY/DenseTransfer.lean) 的 `requestIff` 给出源理论上逐片段推导与可数模型中稠密实现的等价。[Ready.lean](KY/Ready.lean) 中的 `PreparedRequests` 和 `semanticUpper` 分别给出预备理论之后的语法与语义证明任务。两条路线都还需要具体构造。

## 复核

依赖固定在 [YesMetaZFC fdf328e5](https://github.com/lanxinge/YesMetaZFC/tree/fdf328e5e071457225cbe981b98f7091b7e341b5)。使用已安装的 Lean 4.36.0 和 Python 3.9 以上版本，在本目录执行以下命令。

```sh
lake update
lake build KY
lake env python -X utf8 check.py
```

也可将已编译的该版本 YesMetaZFC 的 `lib/lean` 加入 `LEAN_PATH`，直接运行 `python -X utf8 check.py`。本次本地验证使用这一方式。[check.py](check.py) 在新的临时目录中逐个重编译本目录所有 Lean 文件，执行 `lean --trust=0 -DwarningAsError=true` 和 [Audit.lean](Audit.lean) 的公理依赖检查。脚本拒绝源码中的 `sorry`、`admit`、`axiom`、`native_decide`、`unsafe`，只允许审计声明依赖 `propext`、`Classical.choice`、`Quot.sound` 的子集。元理论中的选择不替代对称模型内部的选择原则。

与另一工程的分工和预备模型证明细节见 [MATHLIB-HANDOFF.md](MATHLIB-HANDOFF.md)。改写自上游的证明在相应模块中标注，见 [NOTICE](NOTICE) 和 [LICENSE-YesMetaZFC](LICENSE-YesMetaZFC)。
