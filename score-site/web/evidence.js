'use strict';
// Per language: primary field, then one reason for each of K, A, I, D and T.
// Link to the statement itself. The DOI and longer provenance live alongside it.
const Evidence = {
  'alon-zheng': {
    paper: 'https://arxiv.org/pdf/2003.04926#page=9',
    zh: [
      '图论',
      '问题限定在偶数阶正则图的等分割，是一个具体的谱估计。',
      '命题 4.3 对所有等分割给出至少 n(d − λ₂)/4 条跨边。',
      'Alon–Milman 已有此界。此处只复证该不等式，定理增量为零。',
      '在 Q₄⁺ 上至少有 16 条跨边，排除了两个副本间只有 8 条匹配边的构造。',
      '本次使用标准二次型估计。论文另行发展的酉赋号不计入这项复证。'
    ],
    en: [
      'Graph theory',
      'A local spectral estimate for bisections of even-order regular graphs.',
      'Proposition 4.3 covers every bisection, with at least n(d − λ₂)/4 crossing edges.',
      'Alon and Milman already proved this inequality, so the reproof earns zero theorem increment.',
      'The bound gives at least 16 crossing edges in Q₄⁺, excluding a construction with only 8 matching edges.',
      'This argument uses a standard quadratic form. The paper’s separate unitary signing method receives no credit here.'
    ]
  },
  'corsten-frankl': {
    paper: 'https://arxiv.org/pdf/1708.07373#page=2',
    zh: [
      '离散几何',
      '原问考察钝角三角形的直径 Ramsey 性质，属欧氏 Ramsey 分类问题。',
      '定理 1.2 和推论 1.3 排除最大角严格大于 135° 的情形，没有覆盖所有钝角。',
      '此前排除的范围是大于 150°。原文还记载了独立的相似证明。',
      '同一半径判据配合移动顶点，给出不具该性质的近正单形。',
      '分层染色适用于更一般的有限共球点集，仍有明确几何限制。'
    ],
    en: [
      'Discrete geometry',
      'The question asks which obtuse triangles are diameter Ramsey in Euclidean Ramsey theory.',
      'Theorem 1.2 and Corollary 1.3 rule out angles strictly over 135°, leaving part of the obtuse range open in that paper.',
      'The prior threshold was above 150°. The authors also acknowledge independent similar work.',
      'The radius criterion and a perturbation give almost regular simplices lacking the property.',
      'The layered colouring works for other finite cospherical sets, subject to geometric restrictions.'
    ]
  },
  'karagila-schlicht': {
    paper: 'https://arxiv.org/pdf/1910.14480#page=9',
    zh: [
      '集合论',
      '在 ZF 下，原问连接戴德金有限性与特定 Cohen 强迫的行为。',
      '对无限戴德金有限集 A，引理 6.7 证明有限判定性等价于 A 的有限子集族戴德金有限。',
      '极小迫真条件可能相容。向日葵论证越过了只控制反链的限制。',
      '引理 6.10 用逐点判定证明在此条件下不添加序数集。',
      'Karagila–Schilhan 进一步把判定用于序列初段，仍使用同一种强迫。'
    ],
    en: [
      'Set theory',
      'The ZF question links Dedekind finiteness to a specific Cohen forcing.',
      'For infinite Dedekind-finite A, Lemma 6.7 equates finite decisions with Dedekind finiteness of the family of finite subsets of A.',
      'Minimal forcing conditions can be compatible. The sunflower argument goes beyond bounds on antichains.',
      'Lemma 6.10 uses pointwise decisions to rule out new sets of ordinals under this hypothesis.',
      'Karagila and Schilhan adapt decisions to initial segments of sequences for the same forcing.'
    ]
  },
  molloy: {
    paper: 'https://arxiv.org/pdf/1701.09133#page=1',
    zh: [
      '图论',
      '局部稀疏性如何控制着色数，是图着色的主要问题。',
      '定理 1 对充分大最大度 Δ 给出 (1 + ε)Δ / ln Δ 的列表着色上界。该文未确定最优常数。',
      '在 Johansson 的同阶结果上，把渐近上界的主项常数降到 1。',
      '相关论证还简化了更一般的禁团图已知上界。',
      '熵压缩方法延伸到排除更大团的图，适用范围仍在稀疏图着色。'
    ],
    en: [
      'Graph theory',
      'How local sparsity controls colouring is a central question in graph colouring.',
      'For sufficiently large maximum degree Δ, Theorem 1 gives the list-colouring bound (1 + ε)Δ / ln Δ. Optimality was unsettled there.',
      'Improves the leading constant in Johansson’s order-of-growth bound to 1.',
      'The work also simplifies an established upper bound for more general clique-free graphs.',
      'Entropy compression adapts to excluding larger cliques within sparse graph colouring.'
    ]
  },
  ghk: {
    paper: 'https://arxiv.org/pdf/1904.04190#page=13',
    zh: [
      '集合论',
      '这是二阶集合论中类选择与平稳类相互作用的专门分离问题。',
      '定理 13 在 KM 相容的前提下，给出 KM 加类 Fodor 原理失败的相对相容性。',
      '在有类选择时的正结论之外，证明仅靠 KM 无法推出该原理。',
      '推论 14 给出类 club 滤子可以不具可数闭性的模型。',
      '改变构造可指定失败参数，定理 16 进一步区分弱化形式。'
    ],
    en: [
      'Set theory',
      'A separation problem about class choice and stationary classes in second-order set theory.',
      'Theorem 13 gives relative consistency of failure of the class Fodor principle over KM.',
      'Separates what follows with class choice from what KM alone proves, assuming consistency.',
      'Corollary 14 gives a model in which the class club filter is not countably closed.',
      'Variants change the failure parameter and separate weaker versions in Theorem 16.'
    ]
  },
  bu: {
    paper: 'https://arxiv.org/pdf/1509.01191#page=11',
    zh: [
      '模型论',
      '抽象初等类的类型局部性何时能反推大基数紧致性，是非初等模型论的重要问题。',
      '取不可数正则 κ，推论 4.10(2) 在每个 μ < κ 都有 μ^ω < κ 时，从所有 LS(K) < κ 的抽象初等类都 <κ-驯顺推出 κ 几乎强紧致。',
      '从大基数推出驯顺性的已知方向出发，构造测试类恢复逆向蕴含。',
      '推论 4.14 将全局版本同可达范畴的强像问题联系起来。',
      '测试类机制可适配不同紧致性质。这里不外推到奇异基数。'
    ],
    en: [
      'Model theory',
      'Recovering large cardinal compactness from locality of types is a central question for abstract elementary classes.',
      'For uncountable regular κ with μ^ω < κ for every μ < κ, Corollary 4.10(2) recovers almost strong compactness from <κ-tameness of every AEC with LS(K) < κ.',
      'Test classes establish a converse to known implications from large cardinals to tameness.',
      'Corollary 4.14 links a global version to powerful images in accessible categories.',
      'The test-class construction adapts to different compactness notions. Singular cases are outside this comparison.'
    ]
  },
  viale: {
    paper: 'https://arxiv.org/pdf/math/0509633',
    zh: [
      '集合论',
      '核心问题是强迫公理能在多大程度上控制奇异基数算术。',
      '定理 1 在 PFA 下得到完整的奇异基数假设 SCH。',
      '利用 Moore 的映射反射原理，将此前的 PFA⁺ 假设减弱到 PFA。',
      '定理 2 在嵌套 MRP 模型基数相同且保留指定平稳集时，排除新增序数的可数序列。',
      '反射论证从基数算术迁移到模型间的保持问题。'
    ],
    en: [
      'Set theory',
      'A central question concerns how much forcing axioms determine singular cardinal arithmetic.',
      'Theorem 1 obtains the full singular cardinals hypothesis from PFA.',
      'Moore’s mapping reflection principle allows PFA in place of PFA⁺.',
      'Theorem 2 rules out new countable ordinal sequences between nested MRP models with the same cardinals and the stated stationarity preservation.',
      'The reflection argument adapts from cardinal arithmetic to preservation between models.'
    ]
  },
  gkms: {
    paper: 'https://ems.press/content/serial-article-files/32761#page=9',
    zh: [
      '集合论',
      '原问要求确定 Cichoń 图中十项同时分离的相容强度。',
      '定理 3.1 从 GCH 出发给出 ccc 强迫。对相对相容性问题，这覆盖了以 ZFC 为起点的完整要求。',
      '对预备强迫取初等子模型截取，去掉先案中的大基数假设。',
      '还可令十项取连续的后继基数值，回答原文 §3(b) 的另一问。',
      '定理 4.1 实现第二种排列，截取方法还可控制更多基数特征。'
    ],
    en: [
      'Set theory',
      'Determines the consistency strength of separating ten entries in Cichoń’s diagram.',
      'Theorem 3.1 constructs a ccc forcing over GCH, sufficient for the full relative consistency question over ZFC.',
      'Intersecting a preparatory forcing with elementary submodels eliminates the earlier large cardinal assumptions.',
      'Consecutive successor values answer a separate question in §3(b) of the earlier paper.',
      'Theorem 4.1 gives a different ordering. Related constructions control additional cardinal characteristics.'
    ]
  },
  huang: {
    paper: 'https://annals.math.princeton.edu/wp-content/uploads/annals-v190-n3-p06-s.pdf#page=1',
    zh: [
      '图论',
      '原题给出超立方体的极值障碍。Gotsman–Linial 已把它与布尔函数敏感度相连。',
      '取 2ⁿ⁻¹ + 1 个顶点时，下界取整为 ⌈√n⌉。结合已知构造，最小可能最大度得到精确确定。',
      '带符号矩阵和特征值交错把对数级下界提高到锐界。',
      '经已有桥梁导出 deg(f) ≤ s(f)²，再用 Tal 的不等式导出 bs(f) ≤ s(f)⁴。这条推论链只计一次。',
      'Alon–Zheng 把正交赋号推广为酉赋号，用于二元 Cayley 图的另一族生成集。'
    ],
    en: [
      'Graph theory',
      'Gotsman and Linial had already connected this extremal cube question to Boolean sensitivity.',
      'At 2ⁿ⁻¹ + 1 vertices, rounding up gives ⌈√n⌉. Together with a known construction this settles the exact minimum possible maximum degree.',
      'Signed matrices and eigenvalue interlacing improve a logarithmic lower bound to the sharp bound.',
      'An earlier bridge yields deg(f) ≤ s(f)². Tal’s inequality then yields bs(f) ≤ s(f)⁴. This chain counts once.',
      'Alon and Zheng adapt orthogonal signings to unitary signings for another family of generators of binary Cayley graphs.'
    ]
  },
  moore: {
    paper: 'https://pi.math.cornell.edu/~justin/Ftp/Lspace.pdf#page=2',
    zh: [
      '拓扑学',
      'ZFC 是否能构造 L 空间，是集合拓扑的经典存在问题。',
      '定理 1.3 给出不可分且遗传 Lindelöf 的空间，完整回答存在性。',
      '去掉此前构造对附加集合论假设的依赖。',
      '加强的构造还给出不可数拓扑空间的任何基族大小严格大于 ℵ₁ 的结论。',
      '振荡技术还用于负分划关系和二元关系的反链。'
    ],
    en: [
      'Topology',
      'Existence of an L space in ZFC is a classical problem of set-theoretic topology.',
      'Theorem 1.3 gives a nonseparable hereditarily Lindelöf space, settling existence.',
      'Eliminates the extra set-theoretic assumptions used in earlier constructions.',
      'The strengthened construction yields a lower bound above ℵ₁ for any basis for uncountable topological spaces.',
      'Oscillations also handle negative partition relations and antichains of binary relations.'
    ]
  },
  ms: {
    paper: 'https://arxiv.org/pdf/1208.5424#page=6',
    zh: [
      '模型论',
      '共尾谱统一了模型论和基数不变量中的长期障碍。沿用 v1.3 的校准分。',
      '主定理 9.1 对每个共尾谱问题排除相应阈值以下的切口。',
      '把先前分离的两类问题归到同一个无切口定理。',
      '定理 11.11 给出 SOP₂ 在 Keisler 序中的极大性，定理 14.1 给出 𝔭 = 𝔱。',
      '同一框架用于正则超滤子和拓扑基数，定理 10.25 给出好性的等价刻画。'
    ],
    en: [
      'Model theory',
      'The framework unifies longstanding questions about models and cardinal invariants. The v1.3 example is retained.',
      'Central Theorem 9.1 excludes the relevant cuts below the specified threshold for every cofinality spectrum problem.',
      'A single no-cut theorem unifies previously separate obstacles.',
      'Theorem 11.11 gives SOP₂ maximality in Keisler’s order. Theorem 14.1 gives 𝔭 = 𝔱.',
      'The framework applies to regular ultrafilters and cardinal invariants. Theorem 10.25 characterizes goodness.'
    ]
  },
  cohen: {
    paper: 'https://www.math.uni-bonn.de/people/krapf/ForcingTheorem.pdf#page=1',
    zh: [
      '集合论',
      '在保持公理的同时控制新模型中的真值，关系到公理系统的边界。',
      '对集合强迫和每个固定的一阶公式，强迫关系可定义，扩张真值等价于泛型滤子中有条件迫使该公式成立。',
      '在 Gödel 内模型方法之外，强迫提供加入泛型对象并控制真值的统一方法。',
      '配合链条件和基数保持得到 ¬CH 的相对相容性。再用对称子模型技术可得 ZF + ¬AC 的相对相容性。',
      'Solovay–Tennenbaum 用迭代强迫研究 Souslin 问题。这里用现代陈述作历史量级暂评，尚未经双评。'
    ],
    en: [
      'Set theory',
      'Controlling truth in new models while preserving axioms probes the limits of the axiomatic framework.',
      'For set forcing and each fixed formula the forcing relation is definable. Truth in the extension is witnessed by a condition in the generic filter.',
      'Beyond Gödel’s inner models, forcing offers a general way to adjoin generic objects and control truth.',
      'Chain conditions and preservation yield relative consistency of ¬CH. Symmetric submodels additionally give relative consistency of ZF + ¬AC.',
      'Solovay and Tennenbaum used iterated forcing on Souslin’s problem. The modern formulation is a provisional historical reference without dual review.'
    ]
  }
};
if (typeof module !== 'undefined') module.exports = Evidence;
