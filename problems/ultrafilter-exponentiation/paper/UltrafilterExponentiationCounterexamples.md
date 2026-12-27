# 超滤指数的两个反例：必要条件不充分，双边纤维中的消去性不迫使函数图

**结论（ZFC，完整纸面反例）**：Lorenzo Luperi Baglini 与 Boris Šobot, *Remarks on ultrafilters exponentiation*, [arXiv:2610.16475v1](https://arxiv.org/abs/2610.16475v1), 2026-10-12, §6 第 12 页 [PDF](https://arxiv.org/pdf/2610.16475v1#page=12)，Problem 6.1、Problem 6.2 均有否定回答。反例仅需自由超滤、张量积和唯一素因数分解。两题使用不同超滤，彼此独立；并非完成一般指数等式的分类。

## 1. 原定义与问题

取正整数集 $\mathbb N=\{1,2,\ldots\}$。对函数 $F:X\to Y$ 和 $X$ 上超滤 $u$，写
\[
 F_*u=\{B\subseteq Y:F^{-1}[B]\in u\}.
\]
若 $u,v$ 分别是 $X,Y$ 上超滤，则张量积满足
\[
 C\in u\otimes v
 \iff\{x\in X:\{y\in Y:(x,y)\in C\}\in v\}\in u.
\]
原文 Definition 1.2 定义的两种指数以如下顺序量化：
\[
\begin{aligned}
 E_1(p,q)&=\{B:\{a:\{b:a^b\in B\}\in q\}\in p\},\\
 E_2(q,p)&=\{B:\{b:\{a:a^b\in B\}\in p\}\in q\}.
\end{aligned}
\]
这里 $p$ 始终是底数的边缘超滤，$q$ 始终是指数的边缘超滤；交换的是量化顺序。记 $\odot$ 为 $\beta\mathbb N$ 的乘法，即乘法函数对张量积的推前。

原文 Definition 1.3 中，factor-picking 函数 $f:\mathbb N\to\mathbb N$ 满足 $f(a)\mid a$ 以及对所有正整数 $a,b$ 有 $f(a^b)=f(a)$。其精确指数为
\[
 e_f(a)=
 \begin{cases}1&f(a)=1,\\
 \max\{m\in\mathbb N:f(a)^m\mid a\}&f(a)>1.
 \end{cases}
\]
因此 $f$ 并非可任意依指数选取因子的函数，也无须假设它乘法性。原文的 $f(p),e_f(p)$ 分别是对应的推前；数字 $1$ 也代表在 $1$ 集中的主超滤。

**Problem 6.1** 问 Theorem B 的两条条件合在一起是否充分推出 $E_1(p,q)=E_2(q,p)$。我们甚至对每个满足 $f_*p\ne1$ 的 factor-picking 函数同时证明
\[
\tag{I}
 \forall g:\mathbb N\to\mathbb N,\quad
 \{a:g(f(a))<e_f(a)\}\in p,
\qquad
\tag{II}
 (e_f)_*p\odot q=q\odot(e_f)_*p,
\]
但两种指数不同。

**Problem 6.2** 问：对
\[
 T_p=\{u\in\beta(\mathbb N^2):
 (\pi_1)_*u=(\pi_2)_*u=p\},
\]
若指数函数 $E(a,b)=a^b$ 的推前 $E_*$ 在 $T_p$ 上单射，是否必定有 Theorem 5.7 的生成元形式：$p$ 由某 $\alpha^{\,{}^*f(\alpha)}$ 生成，其中 $\alpha\in{}^*\mathbb N$ 不是完美幂，$f:\mathbb N\to\mathbb N$ 为标准函数？按原文 Definition 2.1，非标准整数 $\gamma$ 为 $p$ 的生成元，指对每个 $B\in p$ 都有 $\gamma\in{}^*B$。我们给出一个在整个 $T_p$ 上具备所问单射性、但任何生成元均无所述形式的反例。

## 2. Problem 6.1：满足所有适用的必要条件但指数不同

令 $P$ 为素数集，在 $P$ 上选自由超滤 $R$。取 $\mathbb N$ 上含每个倍数集 $m\mathbb N$ 的自由超滤 $S$。后者存在，因为有限多个倍数集的交仍是无限倍数集，它们与所有余有限集组成的族有有限交性质。用超滤引理延拓即可。

定义
\[
 b(r,k)=r^{2^k},\quad c(k)=2^k,\qquad
 p=b_*(R\otimes S),\quad q=c_*S.
\]
两者均自由：$c$ 单射；$b$ 由唯一素因数分解也是单射，且 $R\otimes S$ 不含单点。

### 2.1 两条条件同时对所有适用的 $f$ 成立

固定任意 factor-picking 函数 $f$。对素数 $r$ 和正整数 $k$，
\[
 f(r^{2^k})=f(r)\in\{1,r\}.
\]
第一等式正是定义中的幂不变性，第二个包含关系用到 $r$ 是素数。设 $P_f=\{r\in P:f(r)=r\}$。若 $P_f\notin R$，则对 $R$-几乎所有 $r$ 及所有 $k$，$f(b(r,k))=1$，于是 $f_*p=1$。反之若 $P_f\in R$，等式 $f(b(r,k))=1$ 的逆像不属于 $R\otimes S$，故 $f_*p\ne1$。

故当 $f_*p\ne1$ 时，$P_f\in R$，而在 $P_f\times\mathbb N$ 上
\[
 f(b(r,k))=r,\qquad e_f(b(r,k))=2^k,
\]
因为 $r^m\mid r^{2^k}$ 恰当 $m\le2^k$。

任给标准函数 $g:\mathbb N\to\mathbb N$。对每个固定 $r\in P_f$，$\{k:g(r)<2^k\}$ 余有限，故属于 $S$。再按 $R$ 的外层量化，即得 (I)。特别地，$p$ 对所有 $f_*p\ne1$ 的 $f$ 都是 $f$-highly exponential。

还可精确计算：对任意 $B\subseteq\mathbb N$，
\[
 B\in(e_f)_*p\iff\{k:2^k\in B\}\in S\iff B\in q,
\]
因为在 $R$-大的 $P_f$ 上内层截面完全相同。于是 $(e_f)_*p=q$，(II) 两端都等于 $q\odot q$。这里未假设 $q$ 乘法幂等或处于乘法半群中心。

### 2.2 一个集合区分两种指数

取
\[
 B=\{r^{2^h}:r\in P,\ h\in\mathbb N,\ r!\mid h\}.
\]
由唯一素因数分解及 $h\mapsto2^h$ 的单射性，对于 $r\in P$ 及 $k,\ell\in\mathbb N$，
\[
 (r^{2^k})^{2^\ell}=r^{2^{k+\ell}}\in B
 \iff r!\mid(k+\ell).
\]
展开 $E_1(p,q)$ 中的推前和张量积：
\[
 B\in E_1(p,q)\iff
 \{r\in P:\{k:\{\ell:r!\mid k+\ell\}\in S\}\in S\}\in R.
\]
固定 $r$ 后，$S$ 含 $r!\mathbb N$。对每个 $k\in r!\mathbb N$，全部 $\ell\in r!\mathbb N$ 都满足条件，故内层截面属于 $S$；这些 $k$ 的集合又属于 $S$。因此每个 $r\in P$ 都满足外层条件，故 $B\in E_1(p,q)$。

另一量化顺序则给出
\[
 B\in E_2(q,p)\iff
 \{\ell:\{r\in P:\{k:r!\mid k+\ell\}\in S\}\in R\}\in S.
\]
对于任意固定正整数 $\ell$，余有限多个素数 $r$ 满足 $r!>\ell$，从而 $r!\nmid\ell$。若 $k\in r!\mathbb N$，便有 $r!\nmid k+\ell$。由于 $r!\mathbb N\in S$，这些 $r$ 上的内层截面均不属于 $S$。因此对每个 $\ell$，中层所取素数集合不属于 $R$；最外层集合为空，不属于 $S$。于是
\[
 \boxed{B\in E_1(p,q)\setminus E_2(q,p).}
\]
与 §2.1 合起来，Problem 6.1 的回答为否。反例体现：各 factor-picking 指数的边缘分布即使全都等于 $q$，也未记录与非主素数底之间的联合信息。量化顺序仍可被依赖底数 $r$ 的模 $r!$ 条件辨别。

## 3. Problem 6.2：双边纤维中的消去性不迫使生成元是函数图

将素数集分成互不相交的两个无限集合 $P_0,P_1$，例如按递增素数枚举的奇偶位置划分。选取其上的自由超滤 $R_0,R_1$，令
\[
 A=\{r^k:r\in P_0,\ k\in P_1\},\qquad
 d(r,k)=r^k,\qquad p=d_*(R_0\otimes R_1).
\]
显然 $p$ 自由且 $A\in p$。

### 3.1 指数在 $A\times A$ 上实际单射

任意 $a=r^k,b=s^\ell\in A$，其中 $r,s\in P_0$、$k,\ell\in P_1$。有
\[
 E(a,b)=r^{k s^\ell}.
\]
先对结果作唯一素因数分解，恢复其唯一素底 $r$ 与指数 $M=k s^\ell$。再对 $M$ 作唯一素因数分解：其唯一属于 $P_1$ 的素因子是 $k$（重数恰为 1），唯一属于 $P_0$ 的素因子是 $s$（重数恰为 $\ell$）。由于 $P_0\cap P_1=\varnothing$，即使 $r=s$ 或 $k=\ell$ 也不造成歧义。因此可从 $E(a,b)$ 唯一恢复有序对 $(a,b)=(r^k,s^\ell)$。这证明 $E$ 在 $A\times A$ 上单射。

现在任取 $u,v\in T_p$ 且 $u\ne v$。双边边缘条件分别给出 $A\times\mathbb N$ 和 $\mathbb N\times A$ 同时属于 $u,v$，故 $A\times A$ 也属于二者。取 $C\subseteq\mathbb N^2$ 使 $C\in u$ 而 $C\notin v$，令 $D=C\cap(A\times A)$。则 $D\in u,D\notin v$，后者由 $D\subseteq C$ 得出。

令 $H=E[D]$。由上述实际单射，
\[
 E^{-1}[H]\cap(A\times A)=D.
\]
于是 $E^{-1}[H]\in u$（包含 $D$），但 $E^{-1}[H]\notin v$（否则与 $A\times A\in v$ 取交会得 $D\in v$）。所以 $H\in E_*u$ 而 $H\notin E_*v$。由此对全部不同的 $u,v\in T_p$ 证明了
\[
 E_*u\ne E_*v.
\]
无需假设这些超滤是张量积；覆盖原题整个纤维 $T_p$。

### 3.2 任意生成元都不具有所问形式

对任意标准函数 $f:\mathbb N\to\mathbb N$，定义标准集合
\[
 G_f=\{r^k:r\in P_0,\ k\in P_1,\ k=f(r)\}.
\]
由素因数分解和 $p$ 的定义，对每个固定 $r\in P_0$，$d^{-1}[G_f]$ 在 $r$ 上的截面是 $\{k\in P_1:k=f(r)\}$，至多一个点，不属于自由超滤 $R_1$。于是外层集合为空，故 $G_f\notin p$。

沿用原文非标准模型及转移原则。假设 $\gamma$ 是 $p$ 的一个生成元，且 $\gamma=\alpha^{\,{}^*f(\alpha)}$，其中 $\alpha$ 不是完美幂、$f$ 是标准函数。由 $A\in p$，有 $\gamma\in{}^*A$，故存在 $r\in{}^*P_0,k\in{}^*P_1$ 使 $\gamma=r^k$。

对大于 1 的正整数，素数幂 $r^k$ 的非完美幂底唯一是 $r$、相应指数唯一是 $k$：若 $r^k=a^m$，每个素因子只能为 $r$，于是 $a=r^j$；当 $a$ 不是完美幂时必有 $j=1$，且 $m=k$。将这个普遍算术断言转移到非标准模型，就得到 $\alpha=r$ 和 $\,{}^*f(r)=k$。注意 $\gamma>1$，已自动排除底数 $1$。

因此 $\gamma\in{}^*G_f$。但是 $G_f\notin p$，所以 $\mathbb N\setminus G_f\in p$，而生成元必须位于 $\,{}^*(\mathbb N\setminus G_f)$。矛盾。

我们已对每个标准函数 $f$、每个生成元 $\gamma$ 同时证明：不存在所问的非完美幂底 $\alpha$ 使 $\gamma=\alpha^{\,{}^*f(\alpha)}$。该 $p$ 又满足 §3.1 的整个 $T_p$ 消去性。故 Problem 6.2 的回答为否。

## 4. 范围与复核

- 两个反例均在 ZFC 中成立。唯一非构造性的选取是自由超滤或具有指定倍数集的自由超滤的存在，均由超滤引理保证。
- Problem 6.1 使用原题 Theorem B 的全部 factor-picking 函数量词与原始 $E_1(p,q),E_2(q,p)$ 顺序，不误写成 $E_2(p,q)$。
- Problem 6.2 使用原题的**两个**边缘均为 $p$ 的纤维；并未声称只有第一边缘为 $p$ 的全纤维上仍单射，因而不与 Theorem 5.7 冲突。该 $p$ 的任何生成元均不具有任意标准函数的所问形式。
- 原文 Example 4.5 分别展示 Theorem B 每一条件单独不充分，仍在 §6 提出两条件合取的 Problem 6.1。本稿不同之处在于同时对所有适用 $f$ 满足两条件，并用联合的信息区分两种指数。
- 2026-12-27 检查了 arXiv 源的 v1、作者名和原题编号的公开搜索；未找到这两个具体反例的后续论文、aiXiv/Hexagon 项目结果和所检查的 World Research State 公开问题/答案索引或本仓库中的精确先案。非穷尽文献核查不表示已获独立同行认可。
- 状态：完整纸面反例；未做 Lean 形式化。
