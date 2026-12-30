# UV-spaces 范畴积的有限网格空间刻画
## Bezhanishvili–Holliday Remark 8.26

**原题。** Nick Bezhanishvili and Wesley H. Holliday, *Choice-free Stone duality*, J. Symbolic Logic 85(1) (2020), 109–148；作者 [arXiv:2112.06859v1](https://arxiv.org/abs/2112.06859v1) 第 36 页 Remark 8.26，提出如何在 UV-map 范畴中直接刻画 UV-spaces 的积。作者已经知道它代数上对偶于布尔代数 coproduct，并指出其底集通常不是两个底集的 Cartesian product。本文给出只由两个输入空间的有限紧正规开划分构成的点集、拓扑、投影及配对映射，并证明范畴积性质。全程在 ZF 内进行，不用布尔素理想定理或超滤子存在性。

为避免原文排版 RO 的两种记号引起混淆，下文用 `RO_up(X)` 表示空间的 specialization order 所生成的 upset topology 中的正规开集代数，`CORO(X)` 表示其中又是原空间紧开集的那些元素。由原文 Proposition 5.3，它是布尔代数，meet 是交，negation 和 join 用 upset topology 的 interior、closure：
```text
¬U = int_up(X\U),       U∨V = int_up cl_up(U∪V)。
```
特别是 join 不应误用普通集合并。

原文 Definition 5.1 与 Theorems 5.4、6.7 给出的无选择表示及对偶定理将被用于验证构造：
- `UV(A)` 是布尔代数 `A` 的 proper filters 空间，以 `{F:a∈F}` 为基本开集。
- 对 UV-space `X`，映射 `x↦{U∈CORO(X):x∈U}` 是 `X≅UV(CORO(X))` 的自然同胚。
- UV-map 与逆像布尔同态相对应；对布尔同态 `i:A→B`，对偶 UV-map 在点上是 `F↦i⁻¹[F]`。

### 1. 直接定义有限网格空间

设 `X,Y` 非空。若其中一个为空，积直接取空 UV-space；任一到空空间的映射只能来自空空间，所以范畴积泛性质显然成立。

令 `Part(X)` 为由 `CORO(X)` 非零元素构成的有限布尔划分的集合，即有限集合 `P⊆CORO(X)\{∅}`，其不同元素的交为空，且布尔 join 为 `X`。注意这些元素的普通并不必等于 `X`。对 `Y` 同样定义 `Part(Y)`。

若 `P′` 细化 `P`，表示每个 `U′∈P′` 都包含于唯一一个 `U∈P`，以 `r:P′→P` 记这个映射。它满射，且各个细块在一个粗块下的布尔 join 等于该粗块。理由是将 `∨P′=X` 与粗块 `U` 作分配，只有包含在 `U` 内的细块有非零交。任意有限多个划分都有共同细化：取逐块有限交中的非空元素。因此 `Part(X)×Part(Y)` 在坐标细化下是有向的。

定义实际空间 `G(X,Y)` 的点为如下相容关系族：
```text
R = (R_{P,Q})_{(P,Q)∈Part(X)×Part(Y)},
∅ ≠ R_{P,Q} ⊆ P×Q。
```
每当 `P′,Q′` 分别细化 `P,Q`，要求相容性
```text
(r×s)[R_{P′,Q′}] = R_{P,Q}。                  (1)
```
这里等式必须是精确的像，不只是一个方向的包含。这是一个由 ZF 幂集与分离构造的集合；所有 `R_{P,Q}=P×Q` 也是一族点，因为细化映射满射，故非空性未使用任何无限积紧致性。

对任意 `W⊆P×Q` 定义基本开集
```text
[P,Q;W] = {R∈G(X,Y): R_{P,Q}⊆W}。            (2)
```
赋予由这些集合生成的拓扑。共同细化保证两基本开集的交仍为这一形式：取细化后两个 `W` 的逆像之交，并利用 (1)。所以它们确实是基。

这一定义仅涉及原空间的紧正规开集、有限布尔划分和有限关系，不需要预先构造抽象布尔 coproduct，也不需要任何 Stone space 的超滤子。

### 2. 具体矩形正规开代数

为验证上述空间，取 `X×Y` 的坐标 specialization order 所生成的 upset topology，记此辅助拓扑空间为 `S`。它恰好等于两个 upset topology 的普通有限乘积，因为点的最小开邻域为两个坐标主上集的乘积。

令 `A=CORO(X), B=CORO(Y)`。以下是从它们到 `RO(S)` 的布尔嵌入：
```text
i_X(U)=U×Y,      i_Y(V)=X×V。
```
例如 `(U×Y)^c=(X\U)×Y`，且其 upset interior 为 `int_up(X\U)×Y`；closure 也按同一方式计算。故矩形的这个映射保持正规开、补、交以及 0、1，进而保持布尔 join。非空性保证嵌入为单射。另一个坐标相同。每个 `U×V=i_X(U)∩i_Y(V)` 为正规开。

对一对有限划分 `P,Q`，记
```text
a_{P,Q}(W) = ⋁_{(U,V)∈W} (U×V) ∈ RO(S)
```
（空 join 为 ∅）。矩形网格的每个格子非空，因为 `U,V` 各自非空；不同的格子不交。全部格子的布尔 join 是
```text
(⋁_{U∈P} i_X(U)) ∧ (⋁_{V∈Q} i_Y(V)) = X×Y。
```
所以这些矩形构成布尔划分。映射 `a_{P,Q}: P(P×Q)→RO(S)` 是有限布尔代数的嵌入：它保持运算，而非空格子还保证若 `W≠W′`，取一个恰只属于其中一个的格子，与两边作交可区分两者。更具体地，
```text
a_{P,Q}(W)⊆a_{P,Q}(W′)  ⇔  W⊆W′。            (3)
```

写 `C_{P,Q}` 为其像。细化时，粗网格的每个矩形是覆盖它的细矩形的布尔 join，故
```text
a_{P,Q}(W) = a_{P′,Q′}((r×s)⁻¹[W])。         (4)
```
由共同细化，`C=⋃_{P,Q}C_{P,Q}` 是 `RO(S)` 中的布尔子代数：任何有限个元素同属一个细网格代数，在那里就已经能够做所有布尔运算。它由 `i_X[A]∪i_Y[B]` 生成，因为每个网格元素是有限矩形 join，而任一 `i_X(U)` 或 `i_Y(V)` 可由该元素与补组成的有限划分网格表示（去掉 ∅；0、1 直接表示）。这些描述全是具体子集及正规开运算，不是抽象自由积的符号定义。

### 3. 相容关系族恰好是该具体代数的 proper filters

给定 `C` 的 proper filter `F`，对每个网格，它与 `C_{P,Q}` 的交是该有限布尔代数的 proper filter。有限布尔代数的 proper filter 由唯一非零最小元素生成（对全部有限滤子元素取 meet 即得最小元素）。故由 (3) 存在唯一非空 `R_{P,Q}⊆P×Q` 使
```text
a_{P,Q}(W)∈F  ⇔  R_{P,Q}⊆W。                 (5)
```
细化时，(4) 与 (5) 给出
```text
R_{P,Q}⊆W  ⇔  R_{P′,Q′}⊆(r×s)⁻¹[W]
            ⇔  (r×s)[R_{P′,Q′}]⊆W。
```
这对所有 `W` 成立，取相应两个集合自身作为 `W` 就得到 (1)。

反之，给定满足 (1) 的关系族，对每个网格定义 proper filter
```text
F_{P,Q} = {a_{P,Q}(W): R_{P,Q}⊆W}。
```
(4) 和 (1) 保证细网格滤子在粗网格代数上的限制恰好等于粗网格滤子。令 `F_R=⋃_{P,Q}F_{P,Q}`。任两网格有共同细化，所以同一个 `C` 元素的所有网格表示在这个定义下给出一致的 membership。所有网格滤子包含 1、不含 0；任意有限个元素同时放进一个共同细网格就验证 meet 闭合与向上闭合。故 `F_R` 是 `C` 的 proper filter。

以上两个构造互逆，且由 (5) 显然把 (2) 的基本开集对应到 `{F:a_{P,Q}(W)∈F}`。因为 `C` 的每个元素都有网格表示，得到同胚
```text
G(X,Y) ≅ UV(C)。                              (6)
```
原文 Theorem 5.4(1) 立即保证 `G(X,Y)` 自身是 UV-space。这一步没有借用有限离散空间的无限乘积紧致性，也未要求任何超滤子。

### 4. 点上的投影：关系的边缘

给点 `R∈G(X,Y)`，定义其第一边缘族为
```text
M_P = pr_X(R_{P,{Y}}) ⊆ P。
```
第二边缘族为 `N_Q=pr_Y(R_{{X},Q})⊆Q`。由 (1)，这些正是任一另一坐标划分下相应关系的投影，与另一坐标的划分无关。

对 `U∈A` 取 `P_U={U,¬U}\{∅}`，定义
```text
H_X(R)={U∈A : M_{P_U}⊆{D∈P_U:D⊆U}}。
```
对于 0，该条件为假；对于 1 为真。由 (5)，此式恰好是
```text
H_X(R)=i_X⁻¹[F_R]。
```
所以它是 `A` 的 proper filter。原文 Definition 5.1 和表示定理保证存在唯一 `x∈X` 满足
```text
H_X(R)={U∈A:x∈U}。
```
定义 `π_X(R)=x`；`π_Y` 由第二边缘同理构造。这是只用有限关系边缘即可确定的实际投影。

在 (6) 和原空间的自然表示同胚下，投影正是布尔嵌入 `i_X,i_Y` 所对偶的 inverse-filter-image 映射，所以由原文 Theorem 6.7 它们是 UV-maps。特别 `π_X⁻¹[U]` 是 (2) 的网格开集；无需假设任意连续的乘积投影都自动满足 p-morphism 条件。

### 5. 配对映射与范畴积泛性质

设 `Z` 是 UV-space，`f:Z→X, g:Z→Y` 是两条 UV-maps。若 `Z` 为空，只有唯一空映射；以下也可统一处理非空情形。

令 `D=CORO(Z)`，由原文 Theorem 6.7，`f⁻¹:A→D` 与 `g⁻¹:B→D` 是布尔同态。对 `C` 的每个网格元素定义
```text
h*(a_{P,Q}(W)) =
    ⋁_{(U,V)∈W} (f⁻¹[U] ∩ g⁻¹[V]) ∈ D。     (7)
```
这是定义良好的布尔同态，理由如下。

第一，在固定网格内，`f⁻¹[U]∩g⁻¹[V]` 的全体构成两两不交、join 为 1 的有限布尔划分，但允许其中元素为 0。对有限集合 `W` 取上述 join 即是从 `P(P×Q)` 到 `D` 的布尔同态。第二，细化下旧格子的像恰好是所有相应细格子像的 join，因为两条逆像同态保持有限 join，且 meet 分配。因此 (4) 之下的各个定义相容。第三，若不同网格表示同一 `C` 元素，取共同细化，它们对应细格子集合相等（由 (3)）；故 (7) 的像相等。由于有限个输入总能放进共同细网格，(7) 在全 `C` 上保持布尔运算。

此外 `h*∘i_X=f⁻¹`、`h*∘i_Y=g⁻¹`，由 `C` 的生成性，这是具有该性质的唯一布尔同态。也即我们已直接验证具体矩形代数的 coproduct 泛性质（不只是从存在性倒推）。

令 `z∈Z`，配对映射的第 `(P,Q)` 个关系可以直接写成
```text
R_{P,Q}(z) = {(U,V)∈P×Q :
       ∃ z′≥z，f(z′)∈U 且 g(z′)∈V}。         (8)
```
这里 `≥` 是 `Z` 的 specialization order。下面验证 (8) 的含义及其与 (7) 的一致性。令 `F_z={T∈D:z∈T}`，`F=(h*)⁻¹[F_z]`，它是 `C` 的 proper filter。由第 3 节，`F` 在网格上的有限关系 `R_{P,Q}` 包含某格子 `(U,V)` 当且仅当该格子的布尔补 `a_{P,Q}((P×Q)\{(U,V)})` 不属于 `F`。由 (7)，这等价于
```text
z∉¬(f⁻¹[U]∩g⁻¹[V])。
```
在 upset topology 中，`z` 属于一个集合补的 interior，恰好是整个主上集 `↑z` 都不与该集合相交。因此上式等价于 (8)。特别 (8) 自动给出非空和精确相容的关系族，而不是只给出潜在的边界配对。

定义 `h:Z→G(X,Y)` 为 (8)。它在 (6) 的表示下恰是 `z↦(h*)⁻¹[F_z]`，即 (7) 的对偶 UV-map，所以 `h` 是 UV-map。利用实际边缘定义或同态等式，得到
```text
π_X∘h=f,      π_Y∘h=g。
```
最后，若另一个 UV-map `k:Z→G(X,Y)` 也满足两等式，通过 (6) 及 `CORO(UV(C))≅ C`，其逆像布尔同态对应某个 `k*:C→D`，满足 `k*∘i_X=f⁻¹` 和 `k*∘i_Y=g⁻¹`。由上述唯一性有 `k*=h*`。UV-space 的 `CORO` 紧正规开基区分不同点，因此逆像同态相同的映射相等，得 `k=h`。

这证明了由 (1)、(2) 直接构造的 `G(X,Y)`，连同其边缘投影，是所求范畴积。□

### 6. 校验有限例子以及无选择性

原文 Remark 8.26 特别指出，两个 `UV(4)` 的底集都是三个点，但 Cartesian product 有九个点，不可能是一个 UV-space 的底集。我们的构造在每个坐标的两个布尔原子的最细划分处，点恰为四个网格格子的任意非空子集，其他划分的关系由精确像唯一确定。因此有 `2⁴−1=15` 个点，而不是 9；对应 `UV(16)`。其拓扑就是这些非空子集的有限上 Vietoris topology。这也展示了为什么不能只记录左右两个边缘：不同关系可以有完全相同的边缘。

构造及证明仅用集合的有限划分、有限布尔操作、正规开代数、proper filters 以及原论文已经在 ZF 中证明的 UV 表示与对偶性。没有假设布尔代数滤子可延伸至超滤子，没有依赖任意无限个紧空间的 Cartesian product 紧致性，不使用选取无限多个细化数据的选择函数。所有公共细化均由有限非空交直接定义；所需坐标滤子最小元由有限 meet 唯一决定，相容族也整体明确定义。

### 文献查重说明

- 原题：[arXiv:2112.06859v1](https://arxiv.org/abs/2112.06859v1)，§8.6 Remark 8.26；[期刊 DOI 页面](https://www.cambridge.org/core/journals/journal-of-symbolic-logic/article/abs/choicefree-stone-duality/C6734C6ECEB33C717A4991ECDBD0E4C4)。
- 相关后续：G. Massas, *Choice-Free de Vries Duality*, [AiML 2022 §7.1](https://www.aiml.net/volumes/volume14/32-Massas.pdf)，已用紧正规 frame 的 coproduct 与对偶性给出 dV-spaces 的抽象 choice-free product；这不是上述由两个 UV-space 的有限 CORO 网格给出的直接点集和配对映射。又查阅 [Canonical completion and duality for cylindric ortholattices and cylindric Boolean algebras](https://arxiv.org/abs/2507.17715) 的相关 UV-space 推广结果。
- 截至 2026-12-27 已核对原作者 arXiv/期刊此前版本、关于 UV-space product/finite partition/inverse limit 的公开检索及已下载 WRS paper/answer 两份索引，未见相同有限网格点集刻画。此查重并不完备，稿件只作为待独立复核的纸面证明。
