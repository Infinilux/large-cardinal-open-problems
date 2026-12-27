# Basic Cohen Model 中 MA(ℵ₀) 失败

**原题来源。** Eleftherios Tachtsis, *On Free Ultrafilters on ω with Well-Orderable Bases in ZF*, Journal of Symbolic Logic (online 2025), [DOI 10.1017/jsl.2024.71](https://doi.org/10.1017/jsl.2024.71), Remark 5.27(3) 末尾（[期刊论文 PDF 第 23 页](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/B6BC8DDE55EE586AE76A29479F01521F/S0022481224000719a.pdf/on_free_ultrafilters_on_omega_with_wellorderable_bases_in_mathsf_zf.pdf#page=23)），明确仍问 Basic Cohen Model 是否不满足 MA(ℵ₀)，并指向其较早的 *MA(ℵ₀) restricted to complete Boolean algebras and choice*, Mathematical Logic Quarterly 67(4) (2021), 420–431, [DOI 10.1002/malq.202000031](https://doi.org/10.1002/malq.202000031), Problem 3.17(3)。

原文 Definition 1.2 中的可数性约定及 MA 的 Notation (10) 中的 ccc 是每个反链都可数；MA(ℵ₀) 是每个非空 ccc 偏序以及至多可数多个稠密子集拥有共同相交的滤子，而**不要求偏序自身可数**。我们证明该模型甚至对 σ-centered complete Boolean algebras 的相应版本都不满足。

## 1. Basic Cohen Model 的一个拓扑性质

在带选择的背景宇宙 `V` 中，令
```text
Q = Fn(ω×ω,2,<ω)
```
是添加可数多个 Cohen 实数的有限部分函数 forcing，越大的函数越强。取 `V`-generic filter `G⊆Q`，设
```text
x_i(n) = (⋃G)(i,n)       (i,n∈ω)。
```

令 `M` 是 Basic Cohen Model，即坐标置换群 `Sym(ω)` 作用在第一坐标、正规滤子由有限坐标点态稳定子群生成的遗传对称名解释模型。这里同样可以用所有有限移动的坐标置换群。写 `dot x_i` 为标准坐标名，置
```text
A = {x_i:i∈ω}。
```
每个坐标名受单点支持，且整套集合名在置换下不变，故 `A∈M`。整个按 `ω` 编号的列不需要属于 `M`。

这些实数在背景 forcing 扩张中两两不同：给定不同 `i,j`，条件可以在新数字位给两坐标不同值，故强迫它们不同的条件稠密。对每个有限二进制字 `s∈2^{<ω}`，记 `[s]={x∈2^ω:s⊆x}` 为基本 cylinder。对任意自然数 `m`，可在一条给定有限条件未使用的 `m` 个不同坐标上填入 `s`，强迫至少 `m` 个不同的 `x_i` 属于 `[s]`。故每个 cylinder 与 `A` 的交都无限。这一性质也在内部成立：若其交内部有限，则在外部也有限，矛盾；而且所有有限索引选出的有限坐标实数集合均在模型中。

**引理（不可分为两个稠密子集）。** 在 `M` 中不存在 `B⊆A` 使 `B` 和 `A\B` 都与每个基本 cylinder 相交。

**证明。** 假设存在这样的 `B`。取其遗传对称名 `dot B` 与一个有限坐标支持 `E⊆ω`，即任意固定 `E` 的坐标置换 `π` 都满足 `π dot B=dot B`。

因为 `B` 与每个 cylinder 相交，它在背景中不可能只包含有限多个坐标实数：有限集合可由一个非空基本 cylinder 避开。特别可取 `i∉E` 使 `x_i∈B`。由普通 forcing 真值引理（在完整扩张 `V[G]` 中，名 `dot B` 的值正是 `B`），有实际条件 `p∈G` 使
```text
p ⊩_Q dot x_i ∈ dot B。
```

取有限二进制字 `s⊆x_i`，令其长度足以包含 `p` 在第 `i` 坐标上指定的所有数字位。若 `p` 未指定该坐标，可取空字。令
```text
K = E ∪ supp(p) ∪ {i}，
supp(p) = {j : ∃n ((j,n)∈dom(p))}。
```
它是有限的。

现在对任意 `j∉K` 且 `x_j∈[s]`，取换位 `π=(i j)`。因为 `i,j∉E`，该置换固定 `dot B`；且 `π dot x_i=dot x_j`。forcing 对称引理给出
```text
πp ⊩_Q dot x_j ∈ dot B。
```
关键是这里可以直接证明 **实际的** `πp∈G`，并不只知道条件相容：
- `j∉supp(p)`，故 `πp` 在第 `i` 坐标不含任何要求；
- `p` 在第 `i` 坐标的有限要求被移到第 `j` 坐标，由 `x_j∈[s]` 全部满足；
- 其他所有坐标的要求与 `p∈G` 相同，当然满足。

因此 `πp⊆⋃G`。因为条件有限，`G` 的向下有向性及向上闭合保证任何包含于 `⋃G` 的有限条件都属于 `G`：分别为其有限多个要求取 `G` 内条件，再在 `G` 内取共同加强即可。于是 `x_j∈B`。

这就得到
```text
(A ∩ [s]) \ B  ⊆  {x_j:j∈K}，
```
即在该 cylinder 中除了至多有限个实数外，`A` 都属于 `B`。在 `[s]` 中取一个更长、避开这些有限实数的非空基本 cylinder `[t]`（有限集合不能覆盖一个基本 cylinder）。它完全不与 `A\B` 相交，矛盾。

这里全部 forcing 推理只使用外部有限坐标支持与实际扩张；所推出的模型内部不可能性不需要内部枚举 `A` 或运用选择公理。□

## 2. 一个内部 σ-centered 偏序

以下在 `M` 中进行构造。令
```text
P = Fn(A,2,<ω),       p≤q ⇔ p⊇q。
```
`P` 是模型内的全部有限部分二染色组成的非空偏序。它是 σ-centered，且可以在 ZF 内不靠任何选择地证明。

对每个 `p∈P`，取最小自然数 `n`，使不同的 `a,b∈dom(p)` 有不同的长度 `n` 前缀。由于定义域有限、实数两两可由某一位区分，这样的 `n` 存在（空或单元素定义域可取 0）。令
```text
u_p : {a↾n:a∈dom(p)} → 2，
u_p(a↾n)=p(a)。
```
其定义域是 `2^n` 的有限子集。把 `(n,u_p)` 按固定的显式自然数编码记为 `code(p)∈ω`。这个编码函数在模型内定义。

若有限多个条件有同一编码，那么重叠定义域中的任何同一实数都被赋相同颜色，故其有限并是它们的共同加强。所以 `P` 是可数多个 centered 集合的并。任一反链上，`code` 是单射到 `ω` 的函数，因此反链至多可数。这个 ccc 论证特别避免了在任意反链或非空集合族上选取代表。

对于每个 `s∈2^{<ω}` 和 `k∈{0,1}`，定义
```text
D_{s,k} = {p∈P : ∃a∈dom(p)∩[s], p(a)=k}。
```
因为 `A∩[s]` 无限，任一条件的有限域外都还存在这样的 `a`；添加一个赋值 `(a,k)` 得加强条件。所以 `D_{s,k}` 稠密。所有 `D_{s,k}` 组成至多可数的内部集合 `D`，因为由纯可数索引集 `2^{<ω}×2` 通过明确定义枚举（若出现重复，取最小索引即可得到单射到 `ω`）。

若 MA(ℵ₀) 在 `M` 中成立，则存在滤子 `H⊆P` 与所有 `D_{s,k}` 相交。由滤子有向性，`c=⋃H` 是一个部分函数，取值在 2。定义模型内集合
```text
B = {a∈dom(c):c(a)=1} ⊆ A。
```
与每个 `D_{s,1}` 相交保证 `B∩[s]≠∅`。与每个 `D_{s,0}` 相交保证 `(A\B)∩[s]≠∅`：在那个交点被赋予 0，且有向性排除了同时取 1。故 `B,A\B` 都与每个 cylinder 相交，违反第 1 节引理。

所以 **`M ⊨ ¬MA(ℵ₀)`**。□

## 3. 完备布尔代数版本也失败

为同时覆盖原作者 2021 年的 complete Boolean algebra 版本，不能只从 `P` 的 ccc 直接对其完备化使用未经验证的选择论证。这里给出同一反例的完备化以及内部 ccc 检验。

在 `M` 中令 `T=2^A` 是所有从 `A` 到 `{0,1}` 的函数，赋予 usual product topology；有限部分函数 `p∈P` 的对应基本 clopen cylinder 记为
```text
C_p={f∈T:p⊆f}。
```
每个 `C_p` 非空，因为将 `p` 在未定义处补为 0 就得到一个内部总函数。两个 cylinders 相交当且仅当两条件一致；非空开集必包含某个这样的 cylinder。

取 `L=RO(T)` 为内部所有正规开集的布尔代数，以包含为偏序。正规开集构成完备布尔代数在 ZF 中成立：任意元素族的 join 是其普通并的闭包的内部，补是集合补的内部，有限 meet 为交，meet 的任意版本由补和 join 定义。这些均为显式集合构造，无选择原则。所有 `C_p` 属于 `L^+=L\{∅}` 并在其中稠密。

**内部 σ-centered 检验。** 对 `U∈L^+` 定义
```text
m(U)=min{code(p):p∈P, C_p⊆U}∈ω。
```
集合非空，所以最小值合法。不需要同时选择使极小值实现的 `p`。若有限多个 `U` 有相同的最小编码，其各自包含具有该编码的某个 cylinder。仅这有限多个见证可在 ZF 中同时选出（有限次非空选择是 ZF 的定理）。这些 cylinders 有公共非空 cylinder，因此有限多个 `U` 的交非空。于是 `L^+` 也是 σ-centered；特别对于反链，`m` 为单射到 `ω`。故完成化严格保持了所需的内部 ccc，没有暗用对一个可能不可数反链的选择。

对每个 `s,k` 令
```text
E_{s,k}={U∈L^+:∃p∈D_{s,k}, U⊆C_p}。
```
它稠密：非空 `U` 包含某一 `C_q`，在 `P` 中加强 `q` 到某 `p∈D_{s,k}`，便有 `C_p⊆C_q⊆U` 且 `C_p∈E_{s,k}`。这仍是至多可数的稠密集合族。

若 `L^+` 有滤子 `H'` 与所有 `E_{s,k}` 相交，令 `H={p∈P:C_p∈H'}`。其任何两条件一致，因为不相容则相应的 cylinders 不交，而 `H'` 是非零元素上的有向滤子。对每个 `s,k`，取 `U∈H'∩E_{s,k}`，存在 `p∈D_{s,k}` 使 `U⊆C_p`，由向上闭合得 `C_p∈H'`，即 `H∩D_{s,k}≠∅`。于是同样由相容部分函数的并得到 `B⊆A` 使两个颜色都与所有 cylinder 相交，违反引理。

这证明 Basic Cohen Model 连 MA(ℵ₀) restricted to complete Boolean algebras 都不成立，实际反例是模型内部一个 σ-centered complete Boolean algebra。

作为同一论证的拓扑表述，`2^A` 也不是 Baire 空间：对每个 `s,k` 要求某个 `a∈A∩[s]` 的函数值为 `k` 的开集均稠密，但这些可数多个稠密开集的交为空。该表述不是对整个一般 MA 与 Baire 性等价关系的断言，只是此反例的直接后果。□

## 文献与查重

1. E. Tachtsis, [On free ultrafilters on ω with well-orderable bases in ZF](https://doi.org/10.1017/jsl.2024.71), Remark 5.27(3)，以及 Definition 1.2/Notation (10)。正式 PDF 第 1592 页（PDF 第 23 页）仍明确将 Basic Cohen Model 的 MA(ℵ₀) 状态列为开问。
2. E. Tachtsis, [MA(ℵ₀) restricted to complete Boolean algebras and choice](https://doi.org/10.1002/malq.202000031), MLQ 67(4) (2021), 420–431, Problem 3.17(3)（由 2025 论文明确交叉引用）。
3. T. Jech, *The Axiom of Choice* (1973), §5.3 中的 Basic Cohen Model 构造及 §5.5 的相关讨论。

2026-12-27 检索原作者公开发表清单、2025 后续相关成果、Basic Cohen Model 与 MA/complete Boolean algebra/irresolvability 的公开检索及已下载的 WRS paper-answer 两份索引，未发现本指定问题的后续解答。公开查重不完全，需独立审阅；本文没有声称一般的“可数选择是否推出 MA(ℵ₀)”这一其他困难问题得到解决。Basic Cohen Model 自身不满足可数选择。
