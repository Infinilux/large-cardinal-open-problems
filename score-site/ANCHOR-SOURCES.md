# 小题狂做 · 六个已发表定理的评分参照

这六个例子按[重要性规则 v1.3](RUBRIC.md)试评。另六个原有参照见[校准记录](CALIBRATION.md)。读者可以沿下文链接核对原问题、论文中的实际结论及应用。分数由一名 AI 评阅者给出，未经独立复评。作者和期刊没有为这些分数背书。本次核对了所引命题和文献位置，未做整篇论文的独立形式化核验。尤其是 5.00，它是历史量级的示例，尚无 v1.3 规定的双评。

**怎么读表**　每行只评一项明确的数学工作。$K$ 看原题在主领域的位置，$A$ 看实际回答的范围，$I$ 比较先案，$D$ 看独立后果，$T$ 看证明方法的实际迁移。下文标出了后续论文的证据，便于区分原文已经给出的结果和后来可见的应用。证明难度、篇幅和期刊均不计分。

| 评估对象 | 主领域 | K | 原始 A | 计入 A | I | D | T | 未舍入总分 |
|---|---|---:|---:|---:|---:|---:|---:|---:|
| [Alon–Zheng 的等分割谱界复证](#alon-zheng) | 图论 | 2.3 | 5.0 | 3.30 | 0.0 | 3.0 | 1.5 | **2.02** |
| [Corsten–Frankl 的 135° 障碍](#corsten-frankl) | 离散几何 | 2.5 | 3.0 | 2.10 | 2.5 | 2.9 | 2.7 | **2.54** |
| [Karagila–Schlicht 的有限判定准则](#karagila-schlicht) | 集合论 | 2.5 | 5.0 | 3.50 | 2.8 | 3.2 | 3.4 | **3.08** |
| [Goldstern–Kellner–Mejía–Shelah 的 Cichoń 最大分离](#gkms) | 集合论 | 4.2 | 5.0 | 5.00 | 4.3 | 3.2 | 4.0 | **4.14** |
| [Huang 的超立方体诱导子图锐界](#huang) | 图论 | 4.1 | 5.0 | 5.00 | 4.5 | 3.7 | 3.9 | **4.24** |
| [Cohen 强迫法的基本定理，现代陈述](#cohen) | 集合论 | 5.0 | 5.0 | 5.00 | 5.0 | 5.0 | 5.0 | **5.00** |

计入幅度为 $A_{\mathrm{eff}}=A\min(5,K+1)/5$，总分为 $(K+A_{\mathrm{eff}}+I+D+T)/5$。例如第二行的计算是 $(2.5+2.1+2.5+2.9+2.7)/5=2.54$。这些参照单列在成果榜之外，不参与题量或达线数统计。

<a name="alon-zheng"></a>

## 2.02　正则图等分割谱界的复证

*A reproof of the spectral bisection bound* · Noga Alon、Kai Zheng · [Advances in Combinatorics 2020, 11，DOI 10.19086/aic.17912](https://doi.org/10.19086/aic.17912)

**问题与范围**　在 $n$ 阶 $d$ 正则图中，$n$ 为偶数，邻接特征值按降序排列。将顶点平分成两组，至少有多少条边跨组？[命题 4.3 和紧随其后的应用](https://arxiv.org/pdf/2003.04926#page=9)给出下界 $n(d-\lambda_2)/4$。这里评的是该文对已知不等式的复证及使用。

- **K 2.3**　问题限定于正则图的等分割，关注一个可直接使用的谱估计。
- **A 5.0**　给两侧分别赋 $+1,-1$ 得向量 $f$，则 $f\perp\mathbf 1$，且 $f^\top A_G f=nd-4e(U,V\setminus U)\le n\lambda_2$。这覆盖全部等分割。
- **I 0.0**　[Alon–Milman 1985，注 2.2，页 78](https://www.cs.tau.ac.il/~nogaa/PDFS/Publications2/lambda%20%20isoperimetric%20inequalities%20for%20graphs%20and%20superconcentrators.pdf#page=6)已给出同一界。其拉普拉斯矩阵的第二小特征值在正则图中正是 $d-\lambda_2$。
- **D 3.0**　文中的 $Q_+^4$ 有 16 个顶点、度数 5、第二特征值 1，故等分割至少有 16 条跨边。由两个副本及其间完美匹配形成的图会有一个仅 8 条跨边的等分割。这一步排除了[Belardo 等问题 3.24](https://arxiv.org/pdf/1907.04349#page=13)中的既有构造，配合作者[另行构造的实正交赋号](https://arxiv.org/pdf/2003.04926#page=8)给出新例子。
- **T 1.5**　该处将标准二次型估计用于一个具体图。没有把论文中另行发展的酉赋号方法算在这条复证名下。

<a name="corsten-frankl"></a>

## 2.54　直径 Ramsey 三角形的 135° 障碍

*The 135° obstruction for diameter-Ramsey triangles* · Jan Corsten、Nóra Frankl · [European Journal of Combinatorics 71 (2018), 51–54，DOI 10.1016/j.ejc.2018.02.036](https://doi.org/10.1016/j.ejc.2018.02.036)

**问题与范围**　[Frankl、Pach、Reiher、Rödl 的问题 4.7](https://math.nyu.edu/~pach/publications/diameterhypergraph102515.pdf#page=12)询问是否存在具有直径 Ramsey 性质的钝角三角形。该性质要求对任意有限色数，有一个与原形直径相同的有限点集，使其任何相应染色都含有单色全等副本。这里按 2018 年论文对该问的推进评估。

- **K 2.5**　原问面向三角形的分类，是欧氏 Ramsey 理论中有明确几何约束的一支。
- **A 3.0**　[定理 1.2、推论 1.3](https://arxiv.org/pdf/1708.07373#page=2)排除了最大角严格大于 $135^\circ$ 的全部三角形。该文对 $90^\circ<\alpha\le135^\circ$ 的情形没有给出分类。
- **I 2.5**　[此前定理 4](https://math.nyu.edu/~pach/publications/diameterhypergraph102515.pdf#page=2)排除的是大于 $150^\circ$。新判据比较共球点集的外接半径与直径的 $1/\sqrt 2$ 倍。论文注 1.6 还记载了另一组作者独立得到相似证明的消息，故只计相对于上述先案的增量，不判首创归属。
- **D 2.9**　同一半径判据配合移动正单形顶点的构造，给出近正单形仍可能不具有直径 Ramsey 性质的例子，见[推论 1.4 的证明及问题 3.2](https://arxiv.org/pdf/1708.07373#page=3)。
- **T 2.7**　[定理 1.5](https://arxiv.org/pdf/1708.07373#page=2)对任意有限共球点集给出与环境维数无关的分层染色。它把三角形之外的对象纳入了同一种半径障碍，适用范围仍受几何条件限定。

<a name="karagila-schlicht"></a>

## 3.08　Cohen 强迫的有限判定准则

*Finite decisions for Cohen forcing* · Asaf Karagila、Philipp Schlicht · [Proceedings of the Royal Society A 476 (2020), 20190782，DOI 10.1098/rspa.2019.0782](https://doi.org/10.1098/rspa.2019.0782)

**问题与范围**　在 ZF 中固定无限戴德金有限集 $A$，即不存在从 $\omega$ 到 $A$ 的单射。令 $\operatorname{Add}(A,1)$ 为从 $A$ 到 $\{0,1\}$ 的有限部分函数所成的强迫，以延长为加强。这里单独评价[定义 6.6 与引理 6.7](https://arxiv.org/pdf/1910.14480#page=9)中的问题。何时对每个带名字参数的强迫语句，按包含关系极小、能迫使该语句成立的条件只有有限多个？

- **K 2.5**　原问连接无选择公理时的有限集合组合性质与一种特定强迫的行为。
- **A 5.0**　充要条件是 $[A]^{<\omega}$ 本身戴德金有限。两方向均针对上述有限部分函数强迫，未推广到任意目标集的坍缩强迫。
- **I 2.8**　[Goldstern–Klausner 引理 1.3](https://cmuc.karlin.mff.cuni.cz/pdf/cmuc2001/goldkla.pdf#page=2)控制固定定义域大小的反链。极小迫真条件可以相容，原来的反链计数并不足够。新证明以任意大的有限向日葵逼出一个更小的公共迫真条件。
- **D 3.2**　[引理 6.10](https://arxiv.org/pdf/1910.14480#page=11)将有限判定用于序数的逐点成员关系。若一个新的序数集需要无限支撑，就能按序数顺序抽出可数列互不相交的非空有限子集，矛盾。因此该条件下不添加序数集。
- **T 3.4**　后续 [Karagila–Schilhan，论断 6.2](https://www.cambridge.org/core/journals/canadian-mathematical-bulletin/article/sequential-and-distributive-forcings-without-choice/3091B1B28B91617CE7207685AF8FAA76)把有限判定用于序列名字的初段，证明该强迫具有 $\sigma$-序列性。迁移的是判定初段的手段，强迫对象仍相同。

<a name="gkms"></a>

## 4.14　无需大基数假设的 Cichoń 最大分离

*Cichoń’s maximum without large cardinals* · Martin Goldstern、Jakob Kellner、Diego A. Mejía、Saharon Shelah · [Journal of the European Mathematical Society 24 (2022), 3951–3967，DOI 10.4171/JEMS/1178](https://ems.press/journals/jems/articles/3375044)

**问题与范围**　[Goldstern、Kellner、Shelah 的原文 §3(a)](https://annals.math.princeton.edu/wp-content/uploads/annals-v190-n1-p02-s.pdf#page=27)询问能否去掉相容性证明所用的大基数。Cichoń 图中去掉由其他量决定的两项以后，十项含 $\aleph_1$ 与连续统。结论是这十项两两不同的相容性只需 ZFC 的相容性。**点估 4.14，未达 4.20。**

- **K 4.2**　这一步确定了整组实数基数特征同时分离所需的相容强度。
- **A 5.0**　[定理 3.1](https://ems.press/content/serial-article-files/32761#page=9)在 GCH 下构造满足可数链条件的强迫。取参数 $\mu_i=\aleph_{i+1}$，$1\le i\le9$，前八项正则且 $\mu_9^{\aleph_0}=\mu_9$，即可使十项严格递增。对相容性问题，GCH 的起点不增加相对于 ZFC 的强度。
- **I 4.3**　[2019 年的构造](https://annals.math.princeton.edu/2019/190-1/p02)用了四个强紧致基数，原文 §3 还记载了削弱假设的其他进展。新证明将预备强迫与初等子模型取交，取代了原先的布尔超幂步骤，完全去掉大基数假设。
- **D 3.2**　上面的指定值还回答了同一原文的独立问题 §3(b)。最大分离本身并不保证这些值恰为连续的后继基数。作者在[§5](https://ems.press/content/serial-article-files/32761#page=15)分别列出这两问。
- **T 4.0**　换用不同的预备强迫后，[定理 4.1](https://ems.press/content/serial-article-files/32761#page=13)实现第二种排列。截取方法还用于[控制更多特征的构造，定理 7.4](https://arxiv.org/pdf/2006.09826#page=21)。这些应用仍在基数特征的强迫方法范围内。

<a name="huang"></a>

## 4.24　超立方体诱导子图的最大度锐界

*Sharp degree bound for induced subgraphs of the cube* · Hao Huang · [Annals of Mathematics 190 (2019), 949–955，DOI 10.4007/annals.2019.190.3.6](https://annals.math.princeton.edu/2019/190-3/p06)

**问题与范围**　从 $n$ 维超立方体取超过一半的顶点，诱导子图的最大度能有多小？[定理 1.1](https://annals.math.princeton.edu/wp-content/uploads/annals-v190-n3-p06-s.pdf#page=1)证明选取 $2^{n-1}+1$ 个顶点就必有最大度至少 $\sqrt n$。**点估 4.24，达到 4.20。**

- **K 4.1**　原问题是极值图论中的定量障碍。此前 Gotsman–Linial 已把超立方体上的相关界同布尔函数灵敏度联系起来，见[文中定理 1.3](https://annals.math.princeton.edu/wp-content/uploads/annals-v190-n3-p06-s.pdf#page=3)。
- **A 5.0**　度数为整数，故下界可写为 $\lceil\sqrt n\rceil$。结合已知构造，最小可能值精确确定。更多顶点的情形由取子集得到相同下界。
- **I 4.5**　[Chung、Füredi、Graham、Seymour 1988，定理 1.1 与式 (1.2)](https://fanchung.ucsd.edu/ron/papers/88_06_induced_cube.pdf#page=1)给出对数级下界和小于 $\sqrt n+1$ 的例子。Huang 用递归带符号矩阵及特征值交错补齐差距。
- **D 3.7**　[定理 1.4、1.5](https://annals.math.princeton.edu/wp-content/uploads/annals-v190-n3-p06-s.pdf#page=3)经已有桥梁得到 $\deg(f)\le s(f)^2$，再结合 Tal 的不等式得到 $\mathrm{bs}(f)\le s(f)^4$。这条推论链只计一次。后来 [Alon–Zheng 定理 1.1 与 §2](https://arxiv.org/pdf/2003.04926#page=3)还通过等大纤维的线性映射，将度数界用于初等阿贝尔 2 群的 Cayley 图。
- **T 3.9**　[Alon–Zheng 定理 1.2 与 §3](https://arxiv.org/pdf/2003.04926#page=2)把实正交赋号拓展成复酉赋号，覆盖了另一族生成集。这里衡量矩阵方法的迁移，与上面的投影推论分开。

<a name="cohen"></a>

## 5.00　集合强迫基本定理的现代陈述

*The set forcing theorem* · Paul J. Cohen 的强迫法 · [1963 年论文 I](https://doi.org/10.1073/pnas.50.6.1143) 和 [1964 年论文 II](https://doi.org/10.1073/pnas.51.1.105)。原文给出独立性结果。这里选取后来标准化的强迫定理作为参照，用 [Holy、Krapf、Lücke、Njegomir、Schlicht 的表述](https://www.math.uni-bonn.de/people/krapf/ForcingTheorem.pdf#page=1)定位定理，不把现代陈述逐字归于原文。

**问题与范围**　设 $M$ 为 ZFC 的可数传递模型，$\mathbb P\in M$ 是集合强迫，$G$ 是 $M$ 上的 $\mathbb P$ 泛型滤子。怎样在 $M$ 中用条件判断扩张 $M[G]$ 的真值？对每个固定的一阶公式 $\varphi$，其强迫关系在 $M$ 中可定义。对 $M$ 中的名字 $\vec\tau$ 有

$$
M[G]\models\varphi(\vec\tau^G)
\quad\Longleftrightarrow\quad
\exists p\in G\ \bigl(p\Vdash_M\varphi(\vec\tau)\bigr).
$$

这是一族按公式分别陈述的断言。这里未断言 ZFC 能证明存在这样的传递模型，也未推广到任意类强迫。

- **K 5.0**　如何在保持集合论公理的同时控制新模型中语句的真值，直接关系到公理系统的表达能力及其边界。
- **A 5.0**　可定义性与真值引理覆盖上述范围的全部集合强迫、公式和名字。没有将特定强迫的一次应用当成全部结论。
- **I 5.0**　[Gödel 的可构造宇宙](https://plato.stanford.edu/entries/set-theory/)给出选择公理和广义连续统假设同时成立的内模型。强迫把泛型对象加入模型，并能在原模型内控制扩张真值，开启了一整类相反方向的相对相容性证明。
- **D 5.0**　配合适当的可数链条件强迫及基数保持，得到相对于 ZFC 的 ¬CH 相容性，参见 [Han–van Doorn 关于 CH 的形式化](https://florisvandoorn.com/papers/flypitch-cpp-2020.pdf#page=1)。配合置换和对称子模型，得到相对于 ZF 的 ¬AC 相容性，参见[选择公理独立性史及构造说明](https://plato.stanford.edu/entries/axiom-choice/)。第二项还要取对称子模型，从 ZFC 出发的完整集合强迫扩张仍满足选择公理。
- **T 5.0**　对名字、条件和泛型对象的统一处理可反复用于不同偏序及其迭代。[Solovay–Tennenbaum 的迭代强迫](https://annals.math.princeton.edu/1971/94-2/p01)将这一框架用于 Souslin 问题。这里计方法在后续构造中的迁移，未把前述两个独立性结果再计一次。

**核验状态**　历史文献和现代陈述可查。5.00 是五项各 5.0 的示例暂评，不是某个接近 5 的数四舍五入所得。所引 CH 形式化仅支持对应结论，不能当作上述全部文献、对称模型论证或重要性分数的核验。
