'use strict';
// Published results and the archive sample use the same axis order and formula.
// Single-reader estimates only. Never write them back into the source ratings.
const Calibration = (() => {
  const axes = ['K', 'A', 'I', 'D', 'T'];
  const eligible = new Set(['complete', 'subquestion', 'scoped', 'conditional']);
  const valid = x => Number.isFinite(x) && x >= 0 && x <= 5;
  const bounds = x => Array.isArray(x) && x.length === 2 && x.every(valid) && x[0] <= x[1];
  // On the rubric's 0.1 grid, use integer numerators until the final divide.
  const tenth = x => Number.isInteger(x * 10);
  const scopeUnits = (k, a) => a * 10 * Math.min(50, k * 10 + 10);
  function effectiveA(k, a) {
    if (!valid(k) || !valid(a)) return null;
    return tenth(k) && tenth(a) ? scopeUnits(k, a) / 500 : (a * Math.min(5, k + 1)) / 5;
  }
  // Threshold decisions precede display rounding. An interval takes precedence.
  function priority(value, range) {
    if (bounds(range)) return range[0] >= 4.2 ? 'yes' : range[1] >= 4.2 ? 'pending' : 'no';
    return valid(value) ? (value >= 4.2 ? 'yes' : 'no') : null;
  }
  function formatEffective(value) {
    if (!valid(value)) return '—';
    return value.toFixed(Number(value.toFixed(2)) === value ? 2 : 3);
  }
  function formatScore(value) {
    if (!valid(value)) return '—';
    if (value < 5 && value >= 4.95) return value >= 4.995 ? '<5.0' : value.toFixed(2);
    const digits = value >= 4.1 - 1e-9 && value <= 4.3 + 1e-9 ? 2 : 1;
    return (value + 1e-10).toFixed(digits);
  }
  function score(v) {
    if (v.length !== 5 || !v.every(valid)) return null;
    const [k, a, i, d, t] = v;
    if (v.every(tenth)) return (50 * (k * 10 + i * 10 + d * 10 + t * 10) + scopeUnits(k, a)) / 2500;
    return (k + effectiveA(k, a) + i + d + t) / 5;
  }
  function estimate(v) {
    if (v.length !== 5 || !v.every(x => valid(x) || bounds(x))) throw Error('Invalid assessment');
    return [0, 1].map(side => score(v.map(x => (bounds(x) ? x[side] : x))));
  }
  const newNotes = new Set(['cohen', 'huang', 'gkms', 'karagila-schlicht', 'corsten-frankl', 'alon-zheng']);
  const anchors = [
    [
      'cohen',
      'Cohen',
      '集合强迫基本定理',
      'The set forcing theorem',
      '10.1073/pnas.51.1.105',
      [5, 5, 5, 5, 5],
      '按集合强迫的现代陈述评估。强迫关系在基模型可定义，真值由泛型滤子中的条件见证。应用包括 ¬CH 的相对相容性，以及借助对称子模型得到的 ¬AC 相对相容性。',
      'Modern set forcing formulation. Definability and the truth lemma underpin relative consistency proofs for ¬CH over ZFC and, via symmetric submodels, ¬AC over ZF.'
    ],
    [
      'huang',
      'Huang',
      '超立方体诱导子图的锐界',
      'Sharp degree bound in the cube',
      '10.4007/annals.2019.190.3.6',
      [4.1, 5, 4.5, 3.7, 3.9],
      '定理 1.1 将过半顶点诱导子图的最大度下界提高到 √n，导出敏感度猜想。赋号方法还可用于二元 Cayley 图。',
      'Theorem 1.1 gives the sharp √n maximum-degree lower bound above half the vertices, implying the sensitivity conjecture. The signing method also extends to binary Cayley graphs.'
    ],
    [
      'gkms',
      'Goldstern–Kellner–Mejía–Shelah',
      '无需大基数假设的 Cichoń 最大分离',
      'Cichoń’s maximum without large cardinal assumptions',
      '10.4171/JEMS/1178',
      [4.2, 5, 4.3, 3.2, 4],
      '定理 3.1 从 GCH 出发，用 ccc 强迫实现最大分离。初等子模型方法还给出另一种排列。',
      'Starting from GCH, Theorem 3.1 uses ccc forcing to achieve Cichoń’s maximum. The elementary submodel method also works for a second order.'
    ],
    [
      'karagila-schlicht',
      'Karagila–Schlicht',
      'Cohen 强迫的有限判定准则',
      'Finite decisions for Cohen forcing',
      '10.1098/rspa.2019.0782',
      [2.5, 5, 2.8, 3.2, 3.4],
      '引理 6.7 在 ZF 下刻画无限戴德金有限集 A 的 Add(A,1) 何时有有限判定性，并用于分析是否添加序数集。',
      'For infinite Dedekind-finite A in ZF, Lemma 6.7 characterizes finite decisions for Add(A,1), used to analyze new sets of ordinals.'
    ],
    [
      'corsten-frankl',
      'Corsten–Frankl',
      '直径 Ramsey 三角形的 135° 障碍',
      'The 135° diameter-Ramsey obstruction',
      '10.1016/j.ejc.2018.02.036',
      [2.5, 3, 2.5, 2.9, 2.7],
      '推论 1.3 排除最大角大于 135° 的三角形，将当时的 150° 门槛降低。外接半径判据还处理近正单形。',
      'Corollary 1.3 improves the earlier 150° obstruction to angles strictly above 135°. The circumradius criterion also applies to near-regular simplices.'
    ],
    [
      'alon-zheng',
      'Alon–Zheng',
      '正则图等分割谱界的复证',
      'Reproof of a spectral bisection bound',
      '10.19086/aic.17912',
      [2.3, 5, 0, 3, 1.5],
      '命题 4.3 复证 Alon–Milman 已有的界，原始幅度 5，定理增量 0。谱界另用于排除 Q₄⁺ 的等分匹配割。',
      'Proposition 4.3 reproves a bound of Alon–Milman. Full scope, zero theorem increment. The bound excludes a balanced matching cut in Q₄⁺.'
    ],
    [
      'ms',
      'Malliaris–Shelah',
      '共尾谱主定理',
      'Cofinality spectrum theorem',
      '10.1090/jams830',
      [4.7, 5, 4.8, 4.4, 4.6],
      '§9 的统一定理同时导出 𝔭 = 𝔱 和 SOP₂ 极大性。定理 10.25 还刻画了好正则超滤子。',
      'The §9 theorem yields both 𝔭 = 𝔱 and SOP₂ maximality. Theorem 10.25 also characterizes good regular ultrafilters.'
    ],
    [
      'moore',
      'Moore',
      'ZFC 中的 L 空间',
      'An L space in ZFC',
      '10.1090/S0894-0347-05-00517-5',
      [4.3, 5, 4.6, 3.9, 4.2],
      '定理 1.3 完整解决存在性。振荡方法还给出基数下界与负分划关系。',
      'Thm 1.3 settles existence. Oscillations also yield a basis lower bound and a negative partition relation.'
    ],
    [
      'viale',
      'Viale',
      'PFA 蕴含 SCH',
      'PFA implies SCH',
      '10.2178/jsl/1146620153',
      [4.3, 5, 4.3, 3, 3.4],
      '从 PFA⁺ 降至 PFA。定理 2 在额外保持条件下控制模型间的可数序列。',
      'Weakens PFA⁺ to PFA. Thm 2 controls countable sequences between models under preservation hypotheses.'
    ],
    [
      'bu',
      'Boney–Unger',
      '从驯顺性推出大基数',
      'Large cardinals from tameness',
      '10.1090/proc/13555',
      [4.1, 4.2, 4.2, 3.3, 4],
      '推论 4.10(2) 的正则基数情形保留算术假设，从全体小 LS 数的抽象初等类的驯顺性推出几乎强紧致。',
      'For regular cardinals, Corollary 4.10(2) derives almost strong compactness from AEC tameness under cardinal arithmetic assumptions.'
    ],
    [
      'ghk',
      'Gitman–Hamkins–Karagila',
      'KM 不证明类 Fodor 原理',
      'KM does not prove class Fodor',
      '10.4064/fm725-9-2020',
      [3.5, 5, 3.7, 3, 3.1],
      '定理 13 给出相对于 KM 的反例模型，推论 14 表明类 club 滤子可以不具可数闭性。',
      'Theorem 13 gives a relative consistency result over KM. The class club filter can also fail countable closure.'
    ],
    [
      'molloy',
      'Molloy',
      '无三角形图的列表着色上界',
      'List colouring triangle-free graphs',
      '10.1016/j.jctb.2018.06.007',
      [4, 4.1, 3.9, 2, 3.5],
      '主项常数降至 1，该文未确定最优常数。另给出禁团图已知界的新证明。',
      'Leading constant reduced to 1 without settling optimality. Also reproves a known clique-free bound.'
    ]
  ]
    .map(([id, author, zh, en, doi, v, whyZh, whyEn]) => ({
      id,
      author,
      zh,
      en,
      doi,
      v,
      whyZh,
      whyEn,
      notes: newNotes.has(id) ? 'ANCHOR-SOURCES.md' : 'CALIBRATION.md',
      total: score(v)
    }))
    .sort((a, b) => b.total - a.total);
  // Supplied rubric examples. These are worked calculations, not four new results.
  const examples = [
    ['Q3.16 · 粗估', 'Q3.16 · rough estimate', [2.2, 5, 2.3, 1.5, 1.2]],
    [
      '完美类性质勘误 · 已有 Krapf 先案',
      'Perfect class correction · prior work by Krapf',
      [3, 4.5, 2.5, 2.7, 2.8]
    ],
    ['Garti–Hayut Q3.4 · 仓库候选稿', 'Garti–Hayut Q3.4 · archive candidate', [4.2, 4.6, 4.4, 3.9, 4]],
    [
      'Malliaris–Shelah · 共尾谱主定理',
      'Malliaris–Shelah · cofinality spectrum',
      anchors.find(a => a.id === 'ms').v
    ]
  ].map(([zh, en, v]) => ({ zh, en, v, total: score(v) }));
  // Totals on the v1.3 grid are multiples of 1/2500. Compare integer
  // ten-thousandths so a difference such as 4.30 - 4.20 remains exactly 0.10.
  function isClose(value, benchmark, range) {
    if (!valid(value) || !valid(benchmark)) return false;
    const gap = Math.abs(Math.round(value * 10000) - Math.round(benchmark * 10000));
    return gap < 1000 || (bounds(range) && range[0] <= benchmark && benchmark <= range[1]);
  }
  function nearest(value) {
    if (!valid(value)) return null;
    return anchors.reduce((best, a) => (Math.abs(value - a.total) < Math.abs(value - best.total) ? a : best));
  }
  // The nine raw scores >= 4 on the 525a0b8 snapshot. Match original axes
  // before displaying a comparison, so a later re-rating is not silently replaced.
  const sample = new Map(
    [
      [
        'boney-unger-arithmetic-tameness',
        [4.4, 4.6, 4.4, 4.3, 4.4],
        [3.9, 4.4, 3.9, 3.4, 4],
        'bu',
        '固定 LS 的算术限制有实质进展，弱紧致仍有基数限制。保留 AP 迁移与界的应用，不重计全局刻画。',
        'Fixed-LS arithmetic improves, but weak compactness retains a size restriction. Credit AP and threshold transfers, excluding the prior global result.'
      ],
      [
        'goldberg-rank-derived-ultrapower-range',
        [4.5, 4.5, 4.6, 3.4, 4.6],
        [3.6, 4.2, 3.9, 3, 3.3],
        'ghk',
        '一般逆命题有相对反例，传递集合和指定幂集仍未解。不同支撑下的迁移限于同类超积。',
        'Relative counterexample to the general converse. Transitive sets and the specified power set remain open. Support changes stay within related ultrapowers.'
      ],
      [
        'magidor-i0-nonlimit',
        [4.2, 4.6, 4.4, 3.9, 4],
        [3.5, 5, 3.6, [0, 2.9], 2.4],
        'viale',
        '保留完整相对一致性结论。旧评直接引用预设分。未定位独立下游应用，D 保留区间。',
        'Full relative answer retained. The old rationale cites preset scores. No separate downstream application located, so D stays an interval.'
      ],
      [
        'super-n-huge-global-gch-preservation',
        [4.7, 4.6, 4.2, 3.2, 4.1],
        [3.6, 5, 3.7, 3, 3.5],
        'viale',
        '两支按同一原问计。混合种子法有秩正确性推广，尚无跨方向框架的证据。',
        'Both branches count once. Mixed seeds extend to rank correctness, without evidence of a cross-field framework.'
      ],
      [
        'cn-global-superstrong-gch-preservation',
        [4.5, 4.7, 4.3, 3.1, 4.1],
        [3.5, 5, 3.6, 3, 3.4],
        'viale',
        '同一经典迭代的两支保持。下游计超巨大基数补充，迁移计两类提升中的秩引理。',
        'Two preservation branches for one iteration. Count the ultrahuge supplement for D and the rank lemma across two lifts for T.'
      ],
      [
        'dko-q55-quasi-strong-rank-berkeley',
        [4.7, 4.6, 4.3, 3, 3.9],
        [3.7, 5, 3.8, 3, 3.1],
        'ghk',
        '计精确等相容与第 4 节反射间隙，不计为证明 rank-Berkeley 自身相容。',
        'Credit equiconsistency and §4 reflection gaps. This does not prove rank-Berkeley consistency.'
      ],
      [
        'erdos598-subcompact-upper',
        [4.2, 4, 3.9, 3.9, 4.2],
        [4, 3.4, 3.8, 3.1, 3.5],
        'moore',
        '计相容强度上界与外部闭 Chang 应用。精确强度和另一基数情形仍未定。',
        'Credit a consistency upper bound and a closed Chang application. Exact strength and another cardinal case remain open.'
      ],
      [
        'reinhardt-arbitrarily-large-tree-prikry-lift',
        [4.7, 4.4, 3.8, 3.5, 3.8],
        [3.8, 4.6, 3.5, 3.2, 3.2],
        'ghk',
        '保留指定嵌入提升与 DKO 应用。已有预告限制新颖性判断，迁移限邻近保持问题。',
        'Credit the prescribed lift and DKO use. Earlier announcements limit novelty credit. Transfers concern related preservation problems.'
      ],
      [
        'set-002',
        [4, 5, 4.3, 3, 3.7],
        [3.7, 5, 3.8, 3, 3.4],
        'ghk',
        '原 D 理由复述结论。改据第 6 节纯核等价计 D，第 5 节固定环推广计 T。',
        'The old D explanation repeats the conclusion. Use the pure-kernel equivalence (§6) for D and the fixed-ring extension (§5) for T.'
      ]
    ].map(([id, original, v, anchor, zh, en]) => [id, { original, v, anchor, zh, en, range: estimate(v) }])
  );
  function review(r) {
    const raw = axes.map(k => r[k]),
      total = eligible.has(r.status) && r.score_status !== 'suspended' ? score(raw) : null;
    const flags = [];
    if (total === null) return { total, flags };
    const discrepancies = axes.filter(k => {
      const span = r.component_ranges?.[k];
      return bounds(span) && (r[k] < span[0] || r[k] > span[1]);
    });
    if (discrepancies.length) flags.push('inconsistent');
    const languages = ['zh', 'en'];
    const clean = x =>
      String(x ?? '')
        .normalize('NFKC')
        .replace(/\s+/g, ' ')
        .trim()
        .toLowerCase();
    const repeated = languages.some(lang => {
      const result = clean(r['result_' + lang]),
        d = clean(r['reasons_' + lang]?.[3]);
      return result && d.includes(result);
    });
    if (r.D >= 3 && repeated) flags.push('repeat');
    if (
      languages.some(lang =>
        /用户校准锚点|preset score|user.calibrated anchor/i.test(String(r['reasons_' + lang]))
      )
    )
      flags.push('preset');
    if (total >= 4.5 && r.score_status !== 'dual_review') flags.push('second');
    const s = sample.get(r.id);
    const trial = s && s.original.every((x, j) => x === raw[j]) ? s : null;
    return { total, flags, trial, discrepancies };
  }
  function compare(rows, cut) {
    const out = { above: 0, tied: 0, n: 0, intervals: 0, lower: 0, upper: 0, entries: new Set() };
    for (const r of rows) {
      if (!eligible.has(r.status) || r.score_status === 'suspended') continue;
      const value = score(axes.map(k => r[k]));
      if (value !== null) {
        out.n++;
        if (value > cut + 1e-9) out.above++;
        else if (Math.abs(value - cut) <= 1e-9) out.tied++;
        if (value >= cut - 1e-9) out.entries.add(r.entry);
      } else if (bounds(r.score_range)) {
        out.intervals++;
        if (r.score_range[0] >= cut - 1e-9) out.lower++;
        if (r.score_range[1] >= cut - 1e-9) out.upper++;
      }
    }
    return out;
  }
  return {
    axes,
    anchors,
    examples,
    nearest,
    isClose,
    sample,
    score,
    review,
    compare,
    priority,
    formatScore,
    formatEffective,
    effectiveA
  };
})();
if (typeof module !== 'undefined') module.exports = Calibration;
