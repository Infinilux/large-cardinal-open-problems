'use strict';
// Archive topics come from TopicBranchManifest. A contribution's primary field
// is separate, as are the difficulty annotations and both kinds of score.
const Explore = (() => {
  const ruler = typeof module !== 'undefined' ? require('./calibration.js') : Calibration;
  const subjects = [
    [
      'set-theory',
      '集合论',
      'Set theory',
      '集合论、选择公理、强迫与基数不变量',
      'Set theory, choice, forcing and cardinal invariants'
    ],
    [
      'logic-model-theory',
      '逻辑与模型论',
      'Logic & models',
      '数理逻辑、模型论与可计算结构',
      'Logic, model theory and computable structures'
    ],
    [
      'inner-models',
      '内模型与大基数',
      'Inner models',
      '内模型、大基数与集合论地质学',
      'Inner models, large cardinals and set-theoretic geology'
    ],
    [
      'infinite-combinatorics',
      '描述集论与无穷组合',
      'Infinite combinatorics',
      '描述集合论、Borel 与无穷组合',
      'Descriptive set theory, Borel sets and infinite combinatorics'
    ],
    [
      'graph-combinatorics',
      '图论与有限组合',
      'Graphs & combinatorics',
      '图论、有限组合与极值问题',
      'Graphs, finite combinatorics and extremal problems'
    ],
    [
      'algebra-number-theory',
      '代数与数论',
      'Algebra & numbers',
      '代数、群论、交换代数与数论',
      'Algebra, groups, commutative algebra and number theory'
    ],
    [
      'geometry-topology',
      '几何与拓扑',
      'Geometry & topology',
      '几何、拓扑与分形',
      'Geometry, topology and fractals'
    ],
    [
      'analysis-probability',
      '分析与概率',
      'Analysis & probability',
      '分析、概率、动力系统与优化',
      'Analysis, probability, dynamics and optimization'
    ],
    [
      'algorithms-complexity',
      '算法与复杂性',
      'Algorithms',
      '算法、计算复杂性与自动机',
      'Algorithms, complexity and automata'
    ],
    ['additional', '其他专题', 'Other topics', '未列入专题目录的记录', 'Records outside the topic manifest']
  ].map(([id, zh, en, fullZh, fullEn]) => ({ id, zh, en, fullZh, fullEn }));
  const known = new Set(subjects.map(s => s.id));
  const group = r => (known.has(r.subject) ? r.subject : 'additional');
  function field(r) {
    // Two English variants of the same Chinese field used to split one option.
    return (r.field_zh === '计算机理论' ? '理论计算机科学' : r.field_zh) || r.field_en || '';
  }
  const levels = [
    [
      '基础',
      'Basic',
      '用基本定义、直接计算或短反例即可复现。',
      'Definitions, a direct calculation or a short counterexample suffice.'
    ],
    [
      '常规',
      'Standard',
      '需要一门课程中的标准定理或多步初等推理。',
      'Uses a standard course theorem or several elementary steps.'
    ],
    [
      '进阶',
      'Advanced',
      '需要专业背景，或需组合多个引理完成构造。',
      'Requires specialist background or a construction combining several lemmas.'
    ],
    [
      '高阶',
      'Expert',
      '需要熟悉研究文献中的专门工具及其使用条件。',
      'Uses specialized research tools with nontrivial hypotheses.'
    ],
    [
      '专深',
      'Specialist',
      '需同时掌握多项高阶技术，并追踪它们在不同结构间的相互作用。',
      'Combines advanced techniques and tracks how they interact across structures.'
    ]
  ].map(([zh, en, detailZh, detailEn], i) => ({ id: String(i + 1), zh, en, detailZh, detailEn }));
  const cuts = [0, 2.5, 3, 3.5, 4];
  const series = cuts.map((x, i) => {
    const label = ['< 2.5', '2.5–3', '3–3.5', '3.5–4', '≥ 4'][i];
    const span = i === 4 ? '4 ≤ S ≤ 5' : x + ' ≤ S < ' + cuts[i + 1];
    return { id: String(x), zh: label, en: label, detailZh: span, detailEn: span };
  });
  function bucket(r, mode) {
    if (mode === 'difficulty')
      return Number.isInteger(r.difficulty) && r.difficulty >= 1 && r.difficulty <= 5
        ? String(r.difficulty)
        : 'unknown';
    const selection = mode === 'selection';
    const value = selection ? r._sel : r._total;
    if (!Number.isFinite(value) || value < 0 || value > 5) {
      const range = selection ? r._selRange?.bounds : r._rankable && r._range?.bounds;
      return range ? 'range' : 'unknown';
    }
    for (let i = cuts.length - 1; i >= 0; i--) if (value >= cuts[i]) return String(cuts[i]);
  }
  function priorityOf(row, mode) {
    if (mode === 'selection') return ruler.priority(row._sel, row._selRange?.bounds);
    if (mode === 'actual' && row._rankable) return ruler.priority(row._total, row._range?.bounds);
    return null;
  }
  function facet(records, { subject, mode, band }) {
    const rows = [],
      bySubject = new Map([['', 0]]),
      byBand = new Map([['', 0]]),
      byPriority = new Map([['', 0]]);
    function count(map, key) {
      map.set(key, (map.get(key) || 0) + 1);
      map.set('', map.get('') + 1);
    }
    for (const row of records) {
      const topic = group(row),
        bin = bucket(row, mode),
        priority = priorityOf(row, mode);
      const inSubject = !subject || topic === subject,
        inBand = !band || bin === band || priority === band;
      // Each facet counts all alternatives under the other filters.
      if (inSubject) {
        count(byBand, bin);
        if (priority) count(byPriority, priority);
      }
      if (inBand) count(bySubject, topic);
      if (inSubject && inBand) rows.push(row);
    }
    return { rows, bySubject, byBand, byPriority };
  }
  function sortByDifficulty(rows, order) {
    const sign = order === 'asc' ? 1 : -1;
    return rows.slice().sort((a, b) => {
      const x = bucket(a, 'difficulty'),
        y = bucket(b, 'difficulty');
      if (x === 'unknown' || y === 'unknown') return Number(x === 'unknown') - Number(y === 'unknown');
      return sign * (Number(x) - Number(y));
    });
  }
  return { subjects, levels, series, group, field, bucket, priorityOf, facet, sortByDifficulty };
})();
if (typeof module !== 'undefined') module.exports = Explore;
