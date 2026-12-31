'use strict';
// Static archive: all external record strings and manuscript text are rendered
// through textContent. No renderer or script is fetched from the network.
const translations = {
  skip: ['跳到研究索引', 'Skip to research index'],
  navRanking: ['成果排行', 'Ranking'],
  navMethod: ['评分规则', 'Method'],
  heroTitle: ['数学开问题与证明', 'Open problems & proofs'],
  heroSubtitle: [
    '从文献原题出发，查阅候选证明、反例与形式化核验。',
    'Explore questions from the literature, candidate proofs, counterexamples and formal verification.'
  ],
  statTotal: ['索引条目', 'Entries'],
  statReviewed: ['已核对条目', 'Entries reviewed'],
  statScored: ['已评成果', 'Scored'],
  statSnapshot: ['数据快照', 'Snapshot'],
  loading: ['正在载入索引。', 'Loading the index.'],
  rankingTitle: ['成果排行', 'Contribution rankings'],
  searchLabel: ['搜索', 'Search'],
  searchPlaceholder: ['题号、作者、定理、关键词…', 'Question, author, theorem…'],
  fieldLabel: ['主领域', 'Primary field'],
  allFields: ['全部领域', 'All fields'],
  statusLabel: ['成果状态', 'Result status'],
  allStatuses: ['全部成果状态', 'All results'],
  scoreStatusLabel: ['评分状态', 'Score status'],
  allScoreStatuses: ['全部评分状态', 'All score statuses'],
  sortLabel: ['排序', 'Sort'],
  clearFilters: ['重置筛选', 'Reset filters'],
  prevPage: ['上一页', 'Previous'],
  nextPage: ['下一页', 'Next'],
  methodTitle: ['重要性评分规则', 'Importance rubric'],
  methodVersion: ['v1.3 完整规则 ↗', 'v1.3 Full rules (中文) ↗'],
  methodIntro: [
    '选题分衡量完整回答原题的重要性，成果分只评价实际证明的结论，假定它在所列条件下成立。按结论选定主领域，细分方向和证明工具单列。难度、耗时、篇幅、问题年龄和形式化工作量均不单独加分。',
    'A topic score assumes a full answer. A contribution score assesses only the actual theorem under its stated assumptions, assuming its proof holds. The conclusion determines the field. Difficulty, time, length, age and formalization effort carry no separate credit.'
  ],
  formulaCaption: ['实际成果分', 'Actual contribution score'],
  formulaNote: [
    '五项各 0–5 分，步长 0.1。中途不舍入，排名取未舍入点值。',
    'Each axis runs from 0 to 5 in 0.1 steps. Ranking uses unrounded totals.'
  ],
  priorityTitle: ['4.20 优先线', '4.20 priority line'],
  priorityText: [
    '历史选题分和实际成果分各自判线。未舍入值达到 4.20 即过线，区间跨线时标为待定。4.10–4.30 显示两位小数。低于优先线的成果仍可收录。差距小于 0.10 或区间相交时，排序不代表实质强弱。',
    'Judge topic and contribution scores separately against 4.20 before rounding. A straddling range is undecided. From 4.10 to 4.30 we show two decimals. Lower results may still be included. Gaps below 0.10 and overlapping intervals do not establish superiority.'
  ],
  reviewTitle: ['独立评分与不确定性', 'Independent scoring and uncertainty'],
  reviewText: [
    '证明者以外的评阅人给正式分。没有独立评分时标暂评，拟达 4.50 须两人独立评定。单项差至少 0.5 或对范围有分歧，先核对证据，再分别求总分并取平均。仍有实质分歧就保留区间。',
    'Formal ratings require a reviewer independent of the proof. Otherwise use a provisional score. Proposals at or above 4.50 require two independent ratings. Check scope disagreements or axis gaps of at least 0.5 before averaging totals. Keep a range if substantive differences persist.'
  ],
  verificationTitle: ['核验与先案', 'Verification and prior work'],
  verificationText: [
    '按独立贡献计数。完整原题、独立分问、部分进展、先案和条件结果分开登记。纸稿、Lean 关键推理与 Lean 主定理分列核验范围。发现缺口先挂起旧分，按仍成立的结论重评，保留变更记录。',
    'Count each contribution once. Distinguish full answers, subquestions, partial progress, prior work and conditional results. Record the scope of paper and Lean checks. If a gap appears, suspend the old score, reassess the surviving result and preserve the history.'
  ],
  footerDescription: [
    '数学开问题、候选证明与核验档案',
    'Mathematical open problems, candidate proofs and verification'
  ],
  repository: ['源仓库', 'Source repository'],
  corrections: ['勘误与讨论', 'Corrections and discussion'],
  top: ['回到顶部', 'Back to top'],
  calibrationTitle: ['如何取分', 'How to rate'],
  anchorIntro: [
    '0 表示没有贡献，1 表示贡献很小但可指出。各档内 .1–.3 略超下档，.4–.6 居中，.7–.9 接近上档。证据不足给区间，不补零。复证已知定理可有 A = 5、I = 0。D 须有另一项推论，T 须有可指出的迁移。',
    'Zero means no contribution and 1 a small identifiable one. Within a band, .1–.3 is just above the lower level, .4–.6 near the middle, .7–.9 near the upper one. Use ranges when evidence is incomplete. A reproof can have A = 5 and I = 0. D needs another consequence and T a concrete transfer.'
  ],
  scoreBands: ['总分尺度', 'Overall scale'],
  rank: ['排名', 'Rank'],
  questionColumn: ['题目与领域', 'Question & field'],
  dimensionsColumn: ['五维评分', 'Five axes'],
  actualColumn: ['成果分', 'Score'],
  originalQuestion: ['原始问题', 'Original question'],
  assumptions: ['假设与范围', 'Assumptions and scope'],
  result: ['实际结论', 'Actual result'],
  proofSummary: ['证明摘要', 'Proof summary'],
  prior: ['先案与新颖性', 'Prior work and novelty'],
  verification: ['核验记录', 'Verification'],
  reasons: ['原始分项依据', 'Dimension rationale'],
  proofText: ['完整原稿', 'Full manuscript'],
  loadProof: ['读取完整原稿', 'Read full manuscript'],
  hideProof: ['收起完整原稿', 'Hide full manuscript'],
  loadingProof: ['正在读取原稿…', 'Loading manuscript…'],
  proofError: [
    '无法载入站内原稿。可打开 GitHub 原文件。',
    'The manuscript is unavailable on the site. Open the GitHub source instead.'
  ],
  viewSource: ['阅读原论文', 'Read original paper'],
  viewProof: ['在 GitHub 阅读证明', 'Read proof on GitHub'],
  permalink: ['本条链接', 'Permalink'],
  selection: ['历史选题分', 'Historical topic score'],
  actual: ['实际成果分', 'Contribution score'],
  rawA: ['原始 A', 'Raw A'],
  effectiveA: ['计入 Aeff', 'Effective Aeff'],
  range: ['区间', 'Range'],
  status: ['状态', 'Status'],
  scoreStatus: ['评分状态', 'Score status'],
  unknown: ['未提供', 'Not supplied'],
  missing: ['本快照尚未提供这部分资料。', 'This part is not available in the current snapshot.'],
  unscored: ['未评分', 'Unscored'],
  priority: ['达到优先线', 'Priority line met'],
  belowPriority: ['低于优先线', 'Below priority line'],
  pendingPriority: ['跨线待定', 'Range crosses line'],
  selectionUnknown: ['未记录历史选题分', 'No historical topic score'],
  related: ['相关条目', 'Related records'],
  emptyTitle: ['没有符合条件的条目', 'No matching records'],
  emptyText: ['试试更短的关键词，或清除筛选条件。', 'Try a shorter term or reset the filters.'],
  loadError: ['数据尚未载入', 'Data not loaded'],
  loadErrorText: [
    '当前无法读取 score-data.json。请重试，或到源仓库查看原始材料。',
    'The index could not read score-data.json. Retry or consult the original repository.'
  ],
  retry: ['重新载入', 'Retry'],
  errorData: ['索引格式无效。', 'The index data is invalid.'],
  emptyData: ['当前快照还没有可展示的记录。', 'There are no records in this snapshot yet.'],
  partialCoverage: [
    '审核进行中：统计覆盖尚未完整，未评分不代表 0 分。',
    'Review in progress. Coverage is incomplete; unscored does not mean zero.'
  ],
  completeCoverage: [
    '当前快照审核覆盖已达总条目数。',
    'Review coverage reaches the total indexed entries in this snapshot.'
  ],
  unspecifiedCoverage: [
    '当前快照未提供全部审核统计，勿将空白理解为 0。',
    'This snapshot does not include complete coverage statistics. Missing values are not zero.'
  ],
  sortActual: ['成果分从高到低', 'Top scores'],
  sortSelection: ['历史选题分 ↓', 'Topic score ↓'],
  sortK: ['K 核心 ↓', 'K · centrality ↓'],
  sortA: ['原始 A ↓', 'Raw A ↓'],
  sortEff: ['计入 Aeff ↓', 'Effective Aeff ↓'],
  sortI: ['I 增量 ↓', 'I · increment ↓'],
  sortD: ['D 下游 ↓', 'D · downstream ↓'],
  sortT: ['T 迁移 ↓', 'T · transfer ↓'],
  sortTitle: ['题目 A–Z', 'Title A–Z'],
  sortEntry: ['索引顺序', 'Index order'],
  incompleteScore: ['分项缺失，不计算总分。', 'Missing dimensions; no total calculated.'],
  scoreConflict: [
    '原档总分与分项复算不一致。此处显示 v1.3 公式的计算结果。',
    'The stored total differs from the raw dimensions. The v1.3 calculation is displayed.'
  ],
  alsoOriginal: ['仅有英语文本', 'English text only'],
  onlyChinese: ['仅有中文文本', 'Chinese text only'],
  openPdf: ['打开原稿 PDF', 'Open manuscript PDF'],
  historyShort: ['选题', 'Topic'],
  manuscriptRegion: ['完整证明原稿', 'Full proof manuscript'],
  navName: ['页面导航', 'Page navigation'],
  localeName: ['语言选择', 'Language selection'],
  statsName: ['档案收录统计', 'Archive coverage'],
  paginationName: ['分页', 'Pagination'],
  intervalExplanation: [
    '仅显示区间，不取中点排位。区间重叠不能据此宣称更强。',
    'No midpoint ranking. Overlapping ranges cannot establish superiority.'
  ],
  trial: ['试评', 'Trial'],
  compare: ['已发表定理对照', 'Published comparisons'],
  auditLink: ['查看已发表定理与复核规则', 'Benchmarks and review rules'],
  navExplore: ['分类总览', 'Explore'],
  navScale: ['定理锚点', 'Benchmarks'],
  statRecords: ['研究记录', 'Records'],
  coverageOpen: ['查看统计口径与数据快照', 'View coverage and snapshot'],
  close: ['关闭', 'Close'],
  coverageIntro: [
    '同一条目下可以有多个分问、条件结果或先案。专题、图表和列表统计记录数，成果统计按贡献计，重复入口不重复计入。条目审核只表示已检查收录情况。',
    'An entry may contain several subquestions, conditional results or prior results. The chart and list count records. Scores count contributions once. Coverage review only checks inclusion.'
  ],
  topicsTitle: ['专题分类', 'Topics'],
  chartSwitch: ['选择图表指标', 'Choose a distribution'],
  chartGuide: ['分档说明', 'How to read the chart'],
  difficulty: ['难度', 'Difficulty'],
  actualShort: ['成果分', 'Score'],
  selectionShort: ['选题分', 'Topic score'],
  difficultyTitle: ['难度分布', 'Difficulty'],
  actualTitle: ['成果分布', 'Scores'],
  selectionTitle: ['选题分布', 'Topic scores'],
  allTopics: ['全部专题', 'All topics'],
  unknownLevel: ['未估', 'Not estimated'],
  unknownScore: ['无分值', 'No score'],
  gateYes: ['达线', 'Meets'],
  gateNo: ['未达', 'Below'],
  gatePending: ['待定', 'Pending'],
  axisConflict: [
    '原档同时登记了超出分项区间的点值。两者均保留，等待核对。',
    'The original point value is outside its recorded axis range. Both are retained for review.'
  ],
  onlyRange: ['仅区间', 'Range only'],
  scaleTitle: ['重要性标尺', 'Importance benchmarks'],
  scaleAll: ['全部定理与对照统计', 'All results & counts'],
  scaleLink: ['对照已发表定理', 'Compare with published results'],
  scaleIntro: [
    '按分值从低到高排列，点击查看定理和暂评理由。论文是定理的出处，分数为本站示例，未经独立双评。跨领域分差不代表逻辑强弱。',
    'Select a benchmark, ordered by score, to read its theorem and rationale. Scores are illustrative estimates without dual review. Cross-field differences do not measure logical strength.'
  ],
  sortEasy: ['难度从低到高', 'Easiest first'],
  sortHard: ['难度从高到低', 'Hardest first'],
  actualYes: ['达到 4.20', 'Meets 4.20'],
  actualNo: ['未达 4.20', 'Below 4.20'],
  actualPending: ['跨 4.20 待定', 'Spans 4.20'],
  intervalOnly: ['仅区间', 'Range only'],
  repeat: [
    'D 的评分理由复述成果摘要，需定位独立下游结论。',
    'D repeats the result summary. Identify an independent consequence.'
  ],
  preset: [
    '评分引用了预设锚分，需要重新独立判断。',
    'The rationale cites a preset score. Reassess independently.'
  ],
  second: [
    '拟达 4.50，尚缺双人独立评分。',
    'A proposed score of at least 4.50 requires two independent reviewers.'
  ],
  reportTitle: ['三行摘要', 'Three-line summary'],
  copy: ['复制摘要', 'Copy summary'],
  copied: ['已复制', 'Copied'],
  copyManual: ['已选中摘要，请手动复制', 'Summary selected. Copy it manually.'],
  proofLevel: ['证明难度估计', 'Estimated proof difficulty'],
  levelNote: [
    '这是 AI 对阅读难度的暂估，不参与重要性评分。',
    'This AI reading estimate does not affect importance.'
  ],
  unknownProof: ['未对这条记录估计难度。', 'No difficulty estimate for this record.'],
  removeFilter: ['移除筛选', 'Remove filter'],
  workedTitle: ['四个计算示例', 'Four worked examples'],
  scalePaper: ['论文原文', 'Published paper'],
  scaleNotes: ['分项依据', 'Axis evidence'],
  scoreHint: ['原始点值', 'Original estimate'],
  noQuery: [
    q => (q ? '没有与“' + q + '”匹配的记录。' : '没有符合筛选条件的记录。'),
    q => (q ? 'No matches for “' + q + '”.' : 'No records match.')
  ],
  coverageBreakdown: [
    (n, m, k) => '点值 ' + countFmt(n) + ' · 区间 ' + countFmt(m) + ' · 原独评记录 ' + countFmt(k),
    (n, m, k) =>
      countFmt(n) + ' point estimates · ' + countFmt(m) + ' ranges · ' + countFmt(k) + ' originally independent'
  ],
  showing: [
    (a, b, n) => '显示 ' + a + '–' + b + '，共 ' + countFmt(n) + ' 条记录',
    (a, b, n) => 'Showing ' + a + '–' + b + ' of ' + countFmt(n) + ' records'
  ],
  showingZero: [() => '没有匹配记录', () => 'No matches'],
  page: [(a, b) => '第 ' + a + ' / ' + b + ' 页', (a, b) => 'Page ' + a + ' of ' + b]
};
const rubric = [
  {
    key: 'K',
    zh: '原题核心',
    en: 'Core centrality',
    descZh: '原题在整个主要研究领域中的位置，不等于在一个狭小子方向的地位。',
    descEn: 'Position of the original question in the broader research field, not merely a narrow subtopic.',
    az: ['局部构造中的问题', '成熟方向的实质问题', '主要研究路线关键问题', '关乎领域基础框架或长期核心纲领'],
    ae: [
      'Local construction issue',
      'Substantial question in an established area',
      'Key question in a major research programme',
      'Foundational framework or long-standing central programme'
    ]
  },
  {
    key: 'A',
    zh: '原始幅度',
    en: 'Original scope',
    descZh: '实际回答保留了原题多少范围、量词、方向和前提。计入值为 Aeff。',
    descEn:
      'How much of the original scope, quantifiers, direction and hypotheses the actual result retains. The formula uses Aeff.',
    az: ['受限特例', '一个实质分支或关键归约', '原设定主体或主要范围精确界', '完整回答，保留量词、方向、假设'],
    ae: [
      'Restricted special case',
      'Substantial branch or key reduction',
      'Main scope or sharp bound in the original setup',
      'Complete answer preserving quantifiers, direction and assumptions'
    ]
  },
  {
    key: 'I',
    zh: '先案增量',
    en: 'Increment over prior work',
    descZh: '实际成果相对最近、最相关先案的新增内容。',
    descEn: 'What the result adds beyond the closest relevant prior work.',
    az: [
      '小幅放宽或补边界',
      '去实质假设或新非平凡反例',
      '跨已知方法主要限制或长期最优界',
      '推翻长期预期或打开整类结果'
    ],
    ae: [
      'Small relaxation or boundary case',
      'Removes substantive hypothesis or gives nontrivial new counterexample',
      'Overcomes a major limitation or settles a long-standing optimal bound',
      'Overturns a long-standing expectation or opens an entire class of results'
    ]
  },
  {
    key: 'D',
    zh: '下游作用',
    en: 'Downstream impact',
    descZh: '具体具名问题或已知事实的非平凡推论，不重复计算原题、K 或 I。',
    descEn:
      'Concrete nontrivial consequences for named problems or established results; do not count the original question, K or I again.',
    az: ['简化已知论证', '一项具体非平凡应用', '推进多个具名问题或移除另一主线障碍', '多个方向改变路线'],
    ae: [
      'Simplifies a known argument',
      'One concrete nontrivial application',
      'Advances several named problems or removes another main-line obstacle',
      'Changes the routes of multiple research directions'
    ]
  },
  {
    key: 'T',
    zh: '可迁移性',
    en: 'Transferability',
    descZh: '说明证明技术实际迁移到哪些对象，仅有潜在用途不能获得高分。',
    descEn: 'Where the argument actually transfers. Potential future applicability alone is insufficient.',
    az: ['同构造微调', '明确邻近问题', '统一引理或覆盖多类对象', '通用框架'],
    ae: [
      'Minor adaptation of the same construction',
      'Explicit neighbouring problem',
      'Unifying lemma or covers several types of objects',
      'Broadly applicable framework'
    ]
  }
];
const bands = [
  ['5.0', '历史性突破', 'Historic breakthrough'],
  ['4.5–4.9', '改变领域基本认识 / 长期核心猜想', 'Changes basic understanding / long-standing core conjecture'],
  [
    '4.0–4.4',
    '主要方向重大突破，有明确后续',
    'Major advance in a principal research direction, with clear follow-up'
  ],
  ['3.5–3.9', '重要开放问题，明显理论价值', 'Important open question with substantial theoretical value'],
  ['3.0–3.4', '有分量的独立成果', 'Substantial independent contribution'],
  ['2.5–2.9', '有价值专业问题', 'Valuable specialist problem'],
  ['2.0–2.4', '局部实质改进', 'Substantive local improvement'],
  ['1.0–1.9', '较小补充', 'Minor addition'],
  ['< 1.0', '有限', 'Limited']
];
const scoreStatuses = {
  audit: ['待复核', 'Review needed'],
  independent: ['独立评分', 'Independent'],
  dual_review: ['双人独评', 'Dual review'],
  provisional: ['暂评', 'Provisional'],
  pending: ['待评分', 'Pending'],
  disputed: ['有分歧', 'Disputed'],
  suspended: ['挂起', 'Suspended']
};
const resultStatuses = {
  unsolved: ['未解', 'Unsolved'],
  uncertain: ['待确认', 'Uncertain'],
  complete: ['完整候选', 'Complete candidate'],
  completed: ['完整候选', 'Complete candidate'],
  full: ['完整候选', 'Complete candidate'],
  candidate: ['候选成果', 'Candidate result'],
  scoped: ['限定范围', 'Scoped'],
  partial: ['部分结果', 'Partial'],
  conditional: ['条件结果', 'Conditional'],
  open: ['未解', 'Open'],
  unresolved: ['未解', 'Unresolved'],
  prior: ['已有先案', 'Prior result'],
  known: ['已知结果', 'Known result'],
  duplicate: ['同一贡献（重复入口）', 'Same contribution (duplicate entry)'],
  related: ['同一贡献（补充入口）', 'Same contribution (related entry)'],
  unreviewed: ['未完成评级', 'Not yet rated'],
  subquestion: ['独立分问', 'Independent subquestion'],
  excluded: ['排除', 'Excluded'],
  unverified: ['待核验', 'Unverified'],
  counterexample: ['反例', 'Counterexample'],
  correction: ['勘误', 'Correction'],
  supplement: ['补充结果', 'Supplement'],
  reproof: ['复证', 'Re-proof']
};
const $ = id => document.getElementById(id);
function el(tag, cls, content) {
  const n = document.createElement(tag);
  if (cls) n.className = cls;
  if (content !== undefined && content !== null) n.textContent = String(content);
  return n;
}
let language = 'zh';
try {
  if (localStorage.getItem('xiaoti-language') === 'en') language = 'en';
} catch (e) {}
const isZh = () => language === 'zh';
const t = key => translations[key]?.[isZh() ? 0 : 1] ?? key;
const pick = (zh, en) => (isZh() ? zh : en);
const browse = { subject: '', mode: 'difficulty', band: '' };
let anchorId = 'huang',
  comparison = null;
let data = null,
  records = [],
  page = 1;
const perPage = 24,
  expanded = new Set(),
  proofOpen = new Set(),
  proofCache = new Map();
const priority = 4.2;
const reducedMotion = matchMedia('(prefers-reduced-motion: reduce)');
const motion = { enter: 210, open: 310, close: 220, ease: 'cubic-bezier(.22,.72,.25,1)' };
const revealAnimations = new WeakMap();
const reportOpen = new Set();

// 仅在切换结果时入场，连续输入搜索词时保持列表稳定。
function reveal(node) {
  if (reducedMotion.matches || !node.animate) return;
  // A second input should replace, not stack, an in-progress transition.
  const old = revealAnimations.get(node);
  const current = old?.playState === 'running' ? getComputedStyle(node) : null;
  const from = current ? { opacity: current.opacity, transform: current.transform } :
    { opacity: 0.8, transform: 'translateY(4px)' };
  old?.cancel();
  const animation = node.animate([from, { opacity: 1, transform: 'none' }],
    { duration: motion.enter, easing: motion.ease });
  revealAnimations.set(node, animation);
}
function changeLanguage(lang) {
  // 直接更新文字，避免浏览器的整页转场在语言切换时拦住后续点击。
  const top = document.querySelector('.masthead').getBoundingClientRect().bottom;
  const anchor = [...document.querySelectorAll('.record')].find(node => {
    const box = node.getBoundingClientRect();
    return box.bottom > top && box.top <= top;
  });
  const previousTop = anchor?.getBoundingClientRect().top;
  language = lang;
  applyLanguage();
  const next = anchor && $(anchor.id);
  if (next) window.scrollBy({ top: next.getBoundingClientRect().top - previousTop, behavior: 'instant' });
  updateNav();
  if (reducedMotion.matches) return;
  for (const node of document.querySelectorAll('main > section, .site-footer')) {
    const box = node.getBoundingClientRect();
    if (box.bottom > top && box.top < window.innerHeight) reveal(node);
  }
}
function changeView(update) {
  if (reducedMotion.matches) return update();
  // 翻页跨越整页长列表，用视口快照过渡，避免快速滚过几十条记录。
  if (document.startViewTransition) {
    document.startViewTransition(update);
  } else {
    update();
    reveal($('ranking-list'));
    reveal(document.querySelector('.intro'));
  }
}

// 取动画中这一帧的实际高度，支持连续反向点击及加载中途变为正文。
const panelAnimations = new WeakMap();
function resizePanel(panel, show, update, finish) {
  const previous = panelAnimations.get(panel);
  const animate = panel.isConnected && !reducedMotion.matches && panel.animate;
  const closed = panel.parentElement?.matches('details:not([open])');
  const from = animate && !closed ? panel.getBoundingClientRect().height : 0;
  const opacity = animate && from ? getComputedStyle(panel).opacity : 0;
  if (previous) {
    previous.onfinish = null;
    previous.cancel();
    panelAnimations.delete(panel);
  }
  panel.inert = !show;
  update?.();
  const to = animate && show ? panel.getBoundingClientRect().height : 0;
  if (from === to) {
    finish?.();
    return;
  }
  const animation = panel.animate(
    [
      { height: from + 'px', opacity, overflow: 'hidden' },
      { height: to + 'px', opacity: show ? 1 : 0, overflow: 'hidden' }
    ],
    { duration: show ? motion.open : motion.close, easing: motion.ease, fill: 'both' }
  );
  panelAnimations.set(panel, animation);
  animation.onfinish = () => {
    panelAnimations.delete(panel);
    animation.cancel();
    finish?.();
  };
}
// Use the same reversible height transition for smaller native disclosures.
function animateDisclosure(details, summary, panel, onChange) {
  summary.addEventListener('click', event => {
    if (event.defaultPrevented || !panel.animate) return;
    if (reducedMotion.matches && !details.classList.contains('closing')) return;
    event.preventDefault();
    const show = !details.open || details.classList.contains('closing');
    details.classList.toggle('closing', !show);
    onChange?.(show);
    resizePanel(panel, show, () => { details.open = true; }, () => {
      if (!show) {
        details.open = false;
        details.classList.remove('closing');
        panel.inert = false;
      }
    });
  });
  details.addEventListener('toggle', () => {
    if (details.isConnected && !details.classList.contains('closing')) onChange?.(details.open);
  });
}
function exists(v) {
  return v !== null && v !== undefined && v !== '';
}
function num(v) {
  if (!exists(v) || typeof v === 'boolean' || typeof v === 'object') return null;
  const n = Number(v);
  return Number.isFinite(n) && n >= 0 && n <= 5 ? n : null;
}
function scoreFmt(x, d = 1) {
  return x === null || x === undefined ? '—' : Number(x).toFixed(d);
}
function countFmt(v) {
  if (!exists(v)) return '—';
  const n = Number(v);
  return Number.isFinite(n) ? n.toLocaleString(language === 'zh' ? 'zh-CN' : 'en-US') : '—';
}
function getField(r, field) {
  let v = r[field + '_' + language];
  if (exists(v)) return String(v);
  v = r[field + '_' + (language === 'zh' ? 'en' : 'zh')];
  return exists(v) ? String(v) : '';
}
function fieldName(r, field) {
  return getField(r, field) || t('unknown');
}
function enumLabel(v, map) {
  if (!exists(v)) return t('unknown');
  const entry = map[String(v).toLowerCase()];
  return entry ? entry[language === 'zh' ? 0 : 1] : String(v);
}
function rangeInfo(v) {
  if (!exists(v)) return { text: '', bounds: null };
  let a, b;
  if (Array.isArray(v) && v.length >= 2) {
    [a, b] = v;
  } else if (typeof v === 'object') {
    a = v.min ?? v.low ?? v.lower ?? v.from;
    b = v.max ?? v.high ?? v.upper ?? v.to;
  } else if (typeof v === 'string') {
    const m = v.match(/(\d(?:\.\d+)?)\s*[-–—〜~至,，]\s*(\d(?:\.\d+)?)/);
    if (m) {
      a = m[1];
      b = m[2];
    }
  }
  const x = num(a),
    y = num(b);
  if (x !== null && y !== null && x <= y) return { text: `${x.toFixed(2)}–${y.toFixed(2)}`, bounds: [x, y] };
  return { text: typeof v === 'object' ? '' : String(v), bounds: null };
}
function safeExternal(raw) {
  if (!exists(raw)) return null;
  try {
    const u = new URL(String(raw));
    return ['https:', 'http:'].includes(u.protocol) ? u.href : null;
  } catch (e) {
    return null;
  }
}
function githubProof(r) {
  if (!exists(r.proof_path)) return null;
  const direct = safeExternal(r.proof_path);
  if (direct) return direct;
  let path = String(r.proof_path).replace(/^\.\//, '');
  if (path.startsWith('/') || path.split('/').includes('..') || path.includes('\\')) return null;
  const snapshot = String(data?.snapshot_commit ?? 'main');
  const branch = /^[0-9a-f]{7,64}$/i.test(snapshot) ? snapshot : 'main';
  return (
    'https://github.com/Infinilux/xiaoti-kuangzuo/blob/' +
    branch +
    '/' +
    path.split('/').map(encodeURIComponent).join('/')
  );
}
function localProof(raw) {
  if (!exists(raw)) return null;
  try {
    const base = new URL('.', location.href),
      u = new URL(String(raw), base);
    if (
      u.origin !== base.origin ||
      !['https:', 'http:'].includes(u.protocol) ||
      !u.pathname.startsWith(base.pathname)
    )
      return null;
    return u.href;
  } catch (e) {
    return null;
  }
}
function link(label, url, cls = 'link-pill') {
  if (!url) return null;
  const a = el('a', cls, label);
  a.href = url;
  a.target = '_blank';
  a.rel = 'noopener noreferrer';
  return a;
}

function normalize(r, i) {
  const vals = Object.fromEntries(Calibration.axes.map(k => [k, num(r[k])]));
  const rankable =
    r.score_status !== 'suspended' &&
    ['complete', 'subquestion', 'scoped', 'conditional'].includes(String(r.status).toLowerCase());
  const audit = Calibration.review(r);
  const axisRanges = Object.fromEntries(Calibration.axes.map(k => [k, rangeInfo(r.component_ranges?.[k]).bounds]));
  const total = rankable ? Calibration.score(Calibration.axes.map(k => vals[k])) : null;
  const given = num(r.total),
    id = String(r.id ?? r.entry ?? i + 1);
  const topic = Explore.subjects.find(s => s.id === Explore.group(r));
  const search = Object.values(r).filter(v => ['string', 'number'].includes(typeof v) || Array.isArray(v));
  search.push(topic.fullZh, topic.fullEn);
  return {
    ...r,
    _audit: audit,
    _axisRanges: axisRanges,
    _state: audit.flags.length ? 'audit' : r.score_status,
    _i: i,
    _key: 'record-' + encodeURIComponent(id).replace(/~/g, '%7E').replace(/%/g, '~'),
    _id: id,
    _values: vals,
    _eff: Calibration.effectiveA(vals.K, vals.A),
    _total: total,
    _conflict: total !== null && given !== null && Math.abs(given - total) > 0.0051,
    _rankable: rankable,
    _sel: num(r.selection_score),
    _selRange: rangeInfo(r.selection_score),
    _range: rangeInfo(r.score_range),
    _field: Explore.field(r),
    _search: search.join(' ').normalize('NFKC').toLocaleLowerCase()
  };
}
function rankRecords() {
  const sorted = records.filter(r => r._total !== null).sort((a, b) => b._total - a._total || a._i - b._i);
  let previous = null,
    rank = 0;
  for (let i = 0; i < sorted.length; i++) {
    const r = sorted[i];
    if (previous === null || Math.abs(previous - r._total) > 1e-9) rank = i + 1;
    r._rank = rank;
    previous = r._total;
  }
}
const sortKeys = [
  ['actual', 'sortActual'],
  ['easy', 'sortEasy'],
  ['hard', 'sortHard'],
  ['selection', 'sortSelection'],
  ['K', 'sortK'],
  ['A', 'sortA'],
  ['eff', 'sortEff'],
  ['I', 'sortI'],
  ['D', 'sortD'],
  ['T', 'sortT'],
  ['title', 'sortTitle'],
  ['entry', 'sortEntry']
];
function setOptions(select, items, all, old) {
  select.replaceChildren();
  if (all !== null) {
    const opt = el('option', '', all);
    opt.value = '';
    select.append(opt);
  }
  for (const [val, label] of items) {
    const opt = el('option', '', label);
    opt.value = val;
    select.append(opt);
  }
  if ([...select.options].some(o => o.value === old)) select.value = old;
}
function filtersOptions() {
  const fields = new Map(),
    states = new Set(),
    qstates = new Set();
  const aliases = new Map([
    ['计算复杂性', 'Computational complexity'],
    ['数理逻辑', 'Mathematical logic']
  ]);
  for (const r of records) {
    if (r._field) fields.set(r._field, isZh() ? r._field : aliases.get(r._field) || fieldName(r, 'field'));
    if (exists(r.status)) states.add(String(r.status));
    if (exists(r._state)) qstates.add(String(r._state));
  }
  const list = (id, items, all) =>
    setOptions(
      $(id),
      items.sort((a, b) => a[1].localeCompare(b[1], language)),
      t(all),
      $(id).value
    );
  list('field', [...fields], 'allFields');
  list(
    'status',
    [...states].map(s => [s, enumLabel(s, resultStatuses)]),
    'allStatuses'
  );
  list(
    'scorestate',
    [...qstates].map(s => [s, enumLabel(s, scoreStatuses)]),
    'allScoreStatuses'
  );
  setOptions(
    $('sort'),
    sortKeys.map(([k, label]) => [k, t(label)]),
    null,
    $('sort').value || 'actual'
  );
}
function filtered() {
  const query = $('search').value.normalize('NFKC').toLocaleLowerCase().trim().split(/\s+/).filter(Boolean);
  const field = $('field').value,
    status = $('status').value,
    state = $('scorestate').value;
  const base = records.filter(
    r =>
      (!field || r._field === field) &&
      (!status || r.status === status) &&
      (!state || r._state === state) &&
      query.every(q => r._search.includes(q))
  );
  const view = Explore.facet(base, browse);
  const by = $('sort').value;
  if (by === 'easy' || by === 'hard')
    view.rows = Explore.sortByDifficulty(view.rows, by === 'easy' ? 'asc' : 'desc');
  else if (by === 'title')
    view.rows.sort((a, b) => fieldName(a, 'title').localeCompare(fieldName(b, 'title'), language) || a._i - b._i);
  else if (by !== 'entry') {
    const value = r =>
      by === 'actual'
        ? (r._total ?? (r._rankable && r._range.bounds ? -1 : null))
        : by === 'selection'
          ? r._sel
          : by === 'eff'
            ? r._eff
            : r._values[by];
    view.rows.sort((a, b) => (value(b) ?? -Infinity) - (value(a) ?? -Infinity) || a._i - b._i);
  }
  return view;
}

// Keep shareable filters in the query. Hashes still address a record or section.
const controlIds = ['search', 'field', 'status', 'scorestate', 'sort'];
function restoreFilters() {
  const params = new URL(location.href).searchParams;
  for (const id of controlIds) {
    const value = params.get(id);
    if (value && (id === 'search' || [...$(id).options].some(o => o.value === value))) $(id).value = value;
  }
  const subject = params.get('subject'),
    mode = params.get('mode'),
    band = params.get('band');
  if (Explore.subjects.some(s => s.id === subject)) browse.subject = subject;
  if (['difficulty', 'actual', 'selection'].includes(mode)) browse.mode = mode;
  if (
    series().some(s => s.id === band) ||
    band === 'unknown' ||
    (['range', 'yes', 'no', 'pending'].includes(band) && browse.mode !== 'difficulty')
  )
    browse.band = band;
  const n = Number(params.get('page'));
  if (Number.isSafeInteger(n) && n > 0) page = n;
  if (Calibration.anchors.some(a => a.id === params.get('anchor'))) anchorId = params.get('anchor');
  const compared = params.get('compare');
  comparison = records.find(r => r._id === compared && r._total !== null) ?? null;
}
function saveFilters() {
  const url = new URL(location.href);
  const store = (id, value) => (value ? url.searchParams.set(id, value) : url.searchParams.delete(id));
  for (const id of controlIds) {
    const value = $(id).value;
    store(id, id === 'sort' && value === 'actual' ? '' : value);
  }
  store('subject', browse.subject);
  store('mode', browse.mode === 'difficulty' ? '' : browse.mode);
  store('band', browse.band);
  store('page', page > 1 ? page : '');
  store('anchor', anchorId === 'huang' ? '' : anchorId);
  store('compare', comparison ? comparison._id : '');
  if (url.hash.startsWith('#record-') && !$(url.hash.slice(1))) url.hash = 'ranking';
  if (url.href !== location.href) history.replaceState(null, '', url);
}
function refresh(animate = true) {
  page = 1;
  renderList();
  if (animate) reveal($('ranking-list'));
}
function resetFilters(render = true) {
  for (const id of controlIds) $(id).value = id === 'sort' ? 'actual' : '';
  Object.assign(browse, { subject: '', mode: 'difficulty', band: '' });
  page = 1;
  if (render) renderList();
}
function choose(key, id) {
  browse[key] = browse[key] === id ? '' : id;
  refresh();
}
function button(cls, text) {
  const b = el('button', cls, text);
  b.type = 'button';
  return b;
}
function series() {
  return browse.mode === 'difficulty' ? Explore.levels : Explore.series;
}
function bandLabel(id) {
  if (id === 'unknown') return t(browse.mode === 'difficulty' ? 'unknownLevel' : 'unknownScore');
  if (id === 'range') return t('onlyRange');
  if (id === 'yes') return t('actualYes');
  if (id === 'no') return t('actualNo');
  if (id === 'pending') return t('actualPending');
  return series().find(b => b.id === id)?.[language] || '';
}
function renderActive() {
  const node = $('active-filters');
  node.replaceChildren();
  function chip(label, action) {
    const b = button('filter-chip', label);
    b.setAttribute('aria-label', t('removeFilter') + ' · ' + label);
    b.append(el('span', '', '×'));
    b.addEventListener('click', () => {
      action();
      (node.querySelector('button') || $('reset')).focus({ preventScroll: true });
    });
    node.append(b);
  }
  if (browse.subject)
    chip(Explore.subjects.find(s => s.id === browse.subject)[language], () => choose('subject', ''));
  if (browse.band) {
    const label = t(browse.mode === 'difficulty' ? 'difficulty' : browse.mode + 'Short');
    chip(label + ' · ' + bandLabel(browse.band), () => choose('band', ''));
  }
  node.hidden = !node.childElementCount;
}

// A topic icon is the same in both languages. Only locally defined paths are drawn.
const topicIcons = {
  '': 'M3 3h7v7H3zM14 3h7v7h-7zM3 14h7v7H3zM14 14h7v7h-7z',
  'set-theory':
    'M14.5 12a6.2 6.2 0 1 0-12.4 0 6.2 6.2 0 1 0 12.4 0M21.9 12a6.2 6.2 0 1 0-12.4 0 6.2 6.2 0 1 0 12.4 0',
  'logic-model-theory': 'M4 4v16M4 12h7M12 5l4 14 4-14M13.4 10h5.2',
  'inner-models': 'M12 3 2.5 8 12 13l9.5-5zM2.5 12 12 17l9.5-5M2.5 16l9.5 5 9.5-5',
  'infinite-combinatorics': 'M12 12C8 5 2 6 2 12s6 7 10 0 10-6 10 0-6 7-10 0Z',
  'graph-combinatorics':
    'M6 15 10.5 7m3 0 5 8M8 17h8M14 5a2 2 0 1 0-4 0 2 2 0 1 0 4 0M8 17a2.5 2.5 0 1 0-5 0 2.5 2.5 0 1 0 5 0m13 0a2.5 2.5 0 1 0-5 0 2.5 2.5 0 1 0 5 0',
  'algebra-number-theory': 'M19 7V4H5l8 8-8 8h14v-3',
  'geometry-topology': 'M3 18 11 3l10 15zM11 3l2 11 8 4M13 14 3 18',
  'analysis-probability': 'M2 12h20M3 16c5-28 12 20 18-8',
  'algorithms-complexity': 'm7 7-5 5 5 5m10-10 5 5-5 5m-3-14-4 18',
  additional: 'M4 12h2m5 0h2m5 0h2'
};
function icon(d) {
  const svg = document.createElementNS('http://www.w3.org/2000/svg', 'svg');
  svg.setAttribute('viewBox', '0 0 24 24');
  svg.setAttribute('aria-hidden', 'true');
  svg.classList.add('icon');
  const path = document.createElementNS(svg.namespaceURI, 'path');
  path.setAttribute('d', d);
  svg.append(path);
  return svg;
}
function renderSubjects(counts) {
  const box = $('subjects');
  if (!box.childElementCount) {
    const topics = Explore.subjects.filter(
      s => s.id !== 'additional' || records.some(r => Explore.group(r) === s.id)
    );
    for (const topic of [{ id: '' }, ...topics]) {
      const b = button('topic');
      b.dataset.subject = topic.id;
      b.append(icon(topicIcons[topic.id]), el('span', 'topic-name'), el('span', 'topic-n'));
      b.addEventListener('click', () => choose('subject', topic.id));
      box.append(b);
    }
  }
  const n = box.childElementCount - 1;
  $('topics-caption').textContent = pick(n + ' 个专题', n + ' topics');
  for (const b of box.children) {
    const id = b.dataset.subject,
      topic = Explore.subjects.find(s => s.id === id);
    const value = counts.get(id) || 0;
    const label = topic ? topic[language] : t('allTopics');
    b.querySelector('.topic-name').textContent = label;
    b.querySelector('.topic-n').textContent = countFmt(value);
    b.title = topic ? pick(topic.fullZh, topic.fullEn) : label;
    b.setAttribute('aria-pressed', String(browse.subject === id));
    b.disabled = !!id && !value && browse.subject !== id;
  }
}

function renderGuide() {
  const guide = $('guide-text');
  guide.replaceChildren(
    el(
      'p',
      '',
      pick(
        '难度是 AI 根据假设和证明摘要，对读懂所列论证所需背景与技术的估计。它不参与重要性评分，也不评判证明是否成立。先案、重复入口和证据不足的记录保留未估。',
        'Difficulty estimates the background and techniques needed to follow an argument. These AI estimates use its assumptions and proof summary. They have no effect on importance and imply no correctness verdict. Prior results, duplicate entries and insufficient evidence stay ungraded.'
      )
    )
  );
  for (const level of Explore.levels) {
    const row = el('div', 'guide-row');
    row.append(levelTag(+level.id), el('span', '', pick(level.detailZh, level.detailEn)));
    guide.append(row);
  }
  guide.append(
    el(
      'p',
      '',
      pick(
        '专题沿用目录分组，主领域按结论归属筛选。各记录只计一次。图中保留当前专题的全部档位，选中柱子可筛选列表，再点一次取消。',
        'Topics follow the directory index. The primary field refers to the conclusion. Each record counts once. All bars remain visible for comparison. Select a bar to filter and select it again to clear.'
      )
    ),
    el(
      'p',
      '',
      pick(
        '成果分使用未舍入的五项总分，选题分沿用历史记录。各档含下界、不含上界，最后一档含 5。仅有区间的成果不取中点，无分值不算 0 分。',
        'Contribution bins use the unrounded five-axis total. Topic scores are historical. Bins include the lower endpoint only, with 5 included at the top. Ranges have no midpoint score. Missing scores are separate.'
      )
    )
  );
}

function renderChart(counts, total, priorities) {
  const mode = browse.mode,
    bins = series(),
    box = $('chart');
  const n = counts.get(''),
    missing = counts.get('unknown') || 0,
    ranges = counts.get('range') || 0;
  const points = n - missing - ranges;
  $('chart-title').textContent = t(mode + 'Title');
  for (const b of document.querySelectorAll('.switch [data-mode]')) {
    b.setAttribute('aria-pressed', String(b.dataset.mode === mode));
  }
  const values = bins.map(b => counts.get(b.id) || 0);
  const max = Math.max(1, ...values);
  const step =
    [1, 2, 3, 4, 5, 10, 15, 20, 25, 40, 50, 75, 100, 150, 200, 250, 500, 750, 1000].find(s => 4 * s >= max) ||
    Math.ceil(max / 4);
  const rule = $('gridlines');
  if (rule.dataset.step !== String(step)) {
    rule.dataset.step = step;
    rule.replaceChildren(...[4, 3, 2, 1, 0].map(k => el('span', '', countFmt(k * step))));
  }
  const context = $('chart-context');
  const hint = pick('点击柱形筛选', 'Select a bar to filter');
  const base =
    mode === 'difficulty'
      ? pick(points + ' 条阅读难度暂估', points + ' AI estimates')
      : mode === 'actual'
        ? pick(points + ' 条成果点值', points + ' point estimates')
        : pick(points + ' 条历史选题分', points + ' historical scores');
  const description = base + ' · ' + hint;
  context.textContent = description;
  context.dataset.caption = description;
  if (!box.childElementCount) {
    for (let i = 0; i < 5; i++) {
      const b = button('bar');
      const tower = el('span', 'tower');
      tower.append(el('strong', 'bar-value'), el('span', 'bar-ink'));
      b.append(tower, el('span', 'bar-label'));
      b.addEventListener('click', () => choose('band', b.dataset.band));
      const show = () => (context.textContent = b.dataset.hint);
      const hide = () => (context.textContent = context.dataset.caption);
      b.addEventListener('pointerenter', show);
      b.addEventListener('pointerleave', hide);
      b.addEventListener('focus', show);
      b.addEventListener('blur', hide);
      box.append(b);
    }
  }
  box.dataset.mode = mode;
  box.classList.toggle(
    'has-choice',
    bins.some(bin => bin.id === browse.band)
  );
  bins.forEach((bin, i) => {
    const b = box.children[i],
      value = values[i];
    b.dataset.band = bin.id;
    b.dataset.level = i + 1;
    b.setAttribute('aria-pressed', String(bin.id === browse.band));
    b.disabled = !value && bin.id !== browse.band;
    b.style.setProperty('--height', (value / (4 * step)) * 100 + '%');
    b.querySelector('.bar-value').textContent = countFmt(value);
    const label = b.querySelector('.bar-label');
    label.replaceChildren(el('span', 'full', bin[language]));
    if (mode === 'difficulty' && !isZh()) {
      label.classList.add('compact');
      label.append(el('span', 'short', 'L' + bin.id));
    } else label.classList.remove('compact');
    const share = n ? ((100 * value) / n).toFixed(1) + '%' : '0%';
    const caption = mode === 'difficulty' ? bin[language] : bin.detailEn;
    b.dataset.hint =
      caption + ' · ' + pick(value + ' / ' + n + ' 条', value + ' / ' + n + ' records') + ' · ' + share;
    b.title = b.dataset.hint;
    b.setAttribute('aria-description', share + ' · ' + pick(bin.detailZh, bin.detailEn));
    if (b === document.activeElement || b.matches(':hover')) context.textContent = b.dataset.hint;
  });
  $('priorities').hidden = mode === 'difficulty';
  for (const b of $('priorities').querySelectorAll('button')) {
    const id = b.dataset.band,
      val = priorities.get(id) || 0;
    b.textContent = t({ yes: 'gateYes', no: 'gateNo', pending: 'gatePending' }[id]) + ' ' + countFmt(val);
    b.title = bandLabel(id);
    b.setAttribute('aria-pressed', String(browse.band === id));
    b.disabled = !val && browse.band !== id;
  }
  for (const b of document.querySelectorAll('.chart-foot .extras button')) {
    const id = b.dataset.band,
      val = counts.get(id) || 0;
    b.hidden = !val && browse.band !== id;
    b.setAttribute('aria-pressed', String(browse.band === id));
    b.textContent = bandLabel(id) + ' ' + countFmt(val);
  }
  $('results-link').textContent = pick('查看 ' + countFmt(total) + ' 条结果', countFmt(total) + ' results');
}
function renderExplorer(view) {
  renderSubjects(view.bySubject);
  renderChart(view.byBand, view.rows.length, view.byPriority);
  renderActive();
}

function renderRubric() {
  const container = $('rubric');
  container.replaceChildren();
  for (const r of rubric) {
    const row = el('div', 'rubric-row');
    row.setAttribute('role', 'listitem');
    row.append(el('span', 'rubric-letter', r.key), el('span', 'rubric-name', language === 'zh' ? r.zh : r.en));
    const e = el('div', 'rubric-explanation');
    e.append(el('p', '', language === 'zh' ? r.descZh : r.descEn));
    const list = language === 'zh' ? r.az : r.ae;
    for (let i = 0; i < list.length; i++) e.append(el('p', 'rubric-anchor', `${i + 2} · ${list[i]}`));
    row.append(e);
    container.append(row);
  }
  const cal = $('anchors');
  cal.replaceChildren();
  cal.append(el('h3', '', t('calibrationTitle')), el('p', '', t('anchorIntro')), el('h3', '', t('scoreBands')));
  for (const [span, zh, en] of bands) cal.append(el('p', '', `${span} — ${language === 'zh' ? zh : en}`));
  renderExamples();
  renderScale();
  renderBenchmarks();
}
function trialLabel(trial) {
  const [lo, hi] = trial.range;
  return lo === hi ? scoreFmt(lo, 2) : scoreFmt(lo, 2) + '–' + scoreFmt(hi, 2);
}
function reviewNote(r) {
  const box = el('section', 'review-note');
  const { flags, trial } = r._audit;
  const zh = language === 'zh';
  box.append(el('h3', '', zh ? '评分复核' : 'Rating review'));
  box.append(el('p', '', (zh ? '原始状态 · ' : 'Original status · ') + enumLabel(r.score_status, scoreStatuses)));
  for (const flag of flags) {
    if (flag === 'inconsistent') {
      for (const key of r._audit.discrepancies)
        box.append(
          el(
            'p',
            '',
            key + ' ' + scoreFmt(r._values[key]) + ' · ' + r._axisRanges[key].join('–') + ' · ' + t('axisConflict')
          )
        );
    } else box.append(el('p', '', t(flag)));
  }
  if (trial) {
    const anchor = Calibration.anchors.find(a => a.id === trial.anchor);
    box.append(
      el(
        'strong',
        '',
        scoreFmt(r._total, 2) + ' → ' + trialLabel(trial) + (zh ? '（单人试评）' : ' (single-reader trial)')
      )
    );
    box.append(
      el(
        'p',
        'axis-values',
        Calibration.axes
          .map((k, j) => k + ' ' + (Array.isArray(trial.v[j]) ? trial.v[j].join('–') : scoreFmt(trial.v[j])))
          .join(' · ')
      )
    );
    box.append(el('p', '', trial[language]));
    box.append(el('p', '', (zh ? '参照 · ' : 'Benchmark · ') + anchor.author + ' ' + scoreFmt(anchor.total, 2)));
  }
  const jump = el('a', 'text-link', t('auditLink'));
  jump.href = '#benchmarks';
  box.append(jump);
  return box;
}
function renderBenchmarks() {
  const box = $('benchmarks'),
    zh = language === 'zh';
  box.replaceChildren(el('h3', '', t('compare')));
  if (!data) return;
  const base = Calibration.compare(records, 4);
  const checks = records.filter(r => r._audit.flags.length).length;
  box.append(
    el(
      'p',
      'bench-intro',
      zh
        ? `全库 ${base.n} 条点估分，另有 ${base.intervals} 条仅有区间。下表按贡献计数，不随筛选变化。锚分是同一量表下的单人判断，不代表学界定分。`
        : `All ${base.n} point estimates and ${base.intervals} range-only records, counted by contribution regardless of filters. Benchmark scores are one reader’s judgements, not consensus ratings.`
    )
  );
  const table = el('table', 'benchmark-table'),
    thead = el('thead'),
    tr = el('tr'),
    body = el('tbody');
  for (const label of zh
    ? ['已发表结果与五维分', '锚分', '高于', '同分', '区间达线¹']
    : ['Published result and axes', 'Score', 'Above', 'Tied', 'Ranges¹']) {
    const th = el('th', '', label);
    th.scope = 'col';
    tr.append(th);
  }
  thead.append(tr);
  table.append(thead, body);
  for (const a of Calibration.anchors) {
    const stats = Calibration.compare(records, a.total);
    const row = el('tr'),
      name = el('th');
    name.scope = 'row';
    name.append(link(a.author + ' · ' + a[language], 'https://doi.org/' + a.doi, 'text-link'));
    name.append(el('span', 'axis-values', Calibration.axes.map((k, i) => k + ' ' + scoreFmt(a.v[i])).join(' · ')));
    name.append(el('span', 'bench-reason', zh ? a.whyZh : a.whyEn));
    row.append(name);
    for (const value of [scoreFmt(a.total, 2), stats.above, stats.tied, stats.lower + '–' + stats.upper])
      row.append(el('td', '', value));
    body.append(row);
  }
  box.append(
    table,
    el(
      'p',
      '',
      zh
        ? '¹ 区间列给出下界已达标数至上界可达标数。点估分用未舍入值比较，微小差异不表示学术优劣。'
        : '¹ Lower endpoint meets the score to upper endpoint could meet it. Point comparisons precede rounding. Small gaps do not establish superiority.'
    )
  );
  const focus = Calibration.anchors.find(a => a.id === 'ghk');
  const group = records.filter(r => r.field_zh === '集合论');
  const counts = Calibration.compare(group, focus.total);
  if (counts.n)
    box.append(
      el(
        'p',
        'example',
        zh
          ? `同领域对照 · 集合论 ${counts.n} 条点估分中，${counts.above + counts.tied} 条达到类 Fodor 参照分 ${scoreFmt(focus.total, 2)}。请结合原题范围和下游证据判断。`
          : `Within set theory, ${counts.above + counts.tied} of ${counts.n} point estimates reach the class Fodor benchmark of ${scoreFmt(focus.total, 2)}. Check scope and downstream evidence before comparing.`
      )
    );
  const controls = el('div', 'detail-top');
  const button = el('button', 'solid-button', zh ? `查看 ${checks} 条待复核记录` : `Review queue (${checks})`);
  button.type = 'button';
  button.disabled = !checks;
  button.addEventListener('click', () => {
    resetFilters(false);
    $('scorestate').value = 'audit';
    renderList();
    focusPage();
  });
  controls.append(
    button,
    link(
      zh ? '评分依据与逐项复评' : 'Scoring and assessment notes',
      'https://github.com/Infinilux/xiaoti-kuangzuo/blob/main/score-site/CALIBRATION.md',
      'text-link'
    )
  );
  box.append(controls);
}

const scoringDocs = 'https://github.com/Infinilux/xiaoti-kuangzuo/blob/main/score-site/';
function evidenceUrl(a) {
  return scoringDocs + a.notes + '#' + a.id;
}
function renderExamples() {
  const worked = $('worked');
  worked.replaceChildren(
    el('h3', '', t('workedTitle')),
    el(
      'p',
      '',
      pick(
        '按核心、计入幅度、增量、下游、迁移的顺序列出。粗估和仓库候选稿只用于演示计算，未经外审。',
        'Values are centrality, effective scope, increment, downstream impact and transferability. Rough estimates and archive candidates are worked examples without external review.'
      )
    )
  );
  for (const ex of Calibration.examples) {
    const [k, a, i, d, x] = ex.v;
    const row = el('div', 'worked-row');
    const values = [k, Calibration.effectiveA(k, a), i, d, x].map(v => scoreFmt(v)).join(' / ');
    row.append(
      el('span', '', ex[language]),
      el('code', '', values + '  (A ' + scoreFmt(a) + ')'),
      el('strong', '', scoreFmt(ex.total, 2))
    );
    worked.append(row);
  }
}
function compareBand(a, r) {
  const band = el('div', 'compare-band');
  const row = el('div', 'compare-top');
  const name = button('compare-back', fieldName(r, 'title') + ' ↑');
  name.addEventListener('click', () => navigateTo(r));
  const close = button('compare-close', pick('结束对比', 'End comparison') + ' ×');
  close.addEventListener('click', () => {
    comparison = null;
    selectAnchor(a);
    saveFilters();
    $('anchor-rail').querySelector('[aria-pressed=true]').focus({ preventScroll: true });
  });
  const distinct = r._range.bounds && r._range.bounds.some(v => v !== r._total);
  const exact = String(r._total),
    span = distinct ? ' · ' + r._range.text : '';
  const legend = el('div', 'compare-key');
  legend.append(
    el('span', 'anchor-swatch', pick('参照', 'Benchmark') + ' ' + scoreFmt(a.total, 2)),
    el('span', 'record-swatch', pick('成果', 'Record') + ' ' + exact + span)
  );
  legend.append(el('span', 'comparison-status', enumLabel(r._state, scoreStatuses) + ' · ' + thresholdLabel(r)));
  row.append(name, close);
  band.append(row, legend);
  const near = Calibration.isClose(r._total, a.total, r._range.bounds);
  band.append(
    el(
      'p',
      'compare-note',
      near
        ? pick(
            '分差小于 0.10 或参照分落在成果区间内，不能据此判断实质强弱。',
            'The gap is under 0.10 or the benchmark falls inside the recorded range. This cannot establish superiority.'
          )
        : pick(
            '对比按计入幅度计算，分差不代表定理间的逻辑强弱。',
            'Both profiles use effective scope. A score gap does not measure logical strength.'
          )
    )
  );
  return band;
}
function selectAnchor(a) {
  anchorId = a.id;
  for (const b of $('anchor-rail').children) b.setAttribute('aria-pressed', String(b.dataset.anchor === anchorId));
  const box = $('anchor-detail'),
    content = el('div', 'anchor-info');
  const links = el('div', 'detail-top');
  const evidence = Evidence[a.id],
    [field, ...reasons] = evidence[language];
  links.append(
    link(pick('定理原文', 'Theorem text') + ' ↗', evidence.paper, 'text-link'),
    link(
      a.id === 'cohen' ? pick('历史论文 ↗', 'Original paper ↗') : t('scalePaper') + ' ↗',
      'https://doi.org/' + a.doi,
      'text-link'
    ),
    link(t('scaleNotes') + ' ↗', evidenceUrl(a), 'text-link')
  );
  const level = bands.find(([range]) => a.total + 1e-9 >= parseFloat(range)) ?? bands.at(-1);
  content.append(
    el('p', 'anchor-by', a.author + ' · ' + field),
    el('h3', '', a[language]),
    el('p', 'anchor-summary', pick(a.whyZh, a.whyEn)),
    links
  );
  const axes = el('div', 'anchor-axes');
  const header = el('div', 'anchor-head');
  header.append(el('strong', '', scoreFmt(a.total, 2)), el('span', '', level[isZh() ? 1 : 2]));
  if (a.total >= 4.1 - 1e-9 && a.total <= 4.3 + 1e-9) {
    const passed = Calibration.priority(a.total) === 'yes';
    header.append(el('span', passed ? 'gate pass' : 'gate', t(passed ? 'actualYes' : 'actualNo')));
  }
  axes.append(header);
  const values = a.v.slice();
  values[1] = Calibration.effectiveA(a.v[0], a.v[1]);
  for (const [i, value] of values.entries()) {
    const row = el('div', 'anchor-axis');
    const name = i === 1 ? pick('计入幅度', 'Effective A') : rubric[i][language];
    row.append(el('span', '', name));
    function series(value, cls, source) {
      const track = el('div', 'axis-track ' + cls);
      const ink = el('span');
      ink.style.width = (value / 5) * 100 + '%';
      track.append(ink);
      const label =
        i === 1 && !Number.isInteger(value * 10) ? Calibration.formatEffective(value) : scoreFmt(value);
      const number = el('strong', cls + '-value', label);
      number.setAttribute('aria-label', source + ' · ' + name + ' ' + label);
      row.append(track, number);
    }
    series(value, 'benchmark-axis', a.author);
    if (comparison) {
      const v = i === 1 ? comparison._eff : comparison._values[Calibration.axes[i]];
      series(v, 'record-axis', t('actual'));
    }
    axes.append(row);
  }
  axes.append(
    el(
      'p',
      'micro',
      pick('原始幅度 A = ', 'Raw scope A = ') + scoreFmt(a.v[1]) + ' · ' + pick('示例估分', 'Illustrative rating')
    )
  );
  const notes = el('details', 'axis-notes');
  notes.open = !!box.querySelector('.axis-notes[open]:not(.closing)');
  const list = el('ol');
  for (const [i, reason] of reasons.entries()) {
    const key = rubric[i];
    const label = key[language] + '  ' + scoreFmt(a.v[i]);
    const line = el('li');
    line.append(el('strong', '', label), el('span', '', reason));
    list.append(line);
  }
  const summary = el('summary', '', pick('查看五项暂评理由', 'Why these five ratings?'));
  const panel = el('div', 'disclosure-panel');
  panel.append(list);
  notes.append(summary, panel);
  animateDisclosure(notes, summary, panel);
  box.classList.toggle('comparing', !!comparison);
  if (comparison) box.replaceChildren(compareBand(a, comparison), content, axes, notes);
  else box.replaceChildren(content, axes, notes);
}
function renderScale() {
  const rail = $('anchor-rail');
  rail.replaceChildren();
  for (const a of Calibration.anchors.slice().reverse()) {
    const b = button('anchor-tick');
    b.dataset.anchor = a.id;
    const value = scoreFmt(a.total, 2);
    const name = a.id === 'gkms' ? 'GKMS' : a.author.split('–')[0];
    b.append(el('strong', '', value), el('span', '', name));
    b.title = a.author + ' · ' + a[language];
    b.setAttribute('aria-description', b.title);
    b.addEventListener('click', () => {
      if (anchorId === a.id) return;
      selectAnchor(a);
      reveal($('anchor-detail'));
      saveFilters();
    });
    rail.append(b);
  }
  selectAnchor(Calibration.anchors.find(a => a.id === anchorId));
}

function applyLanguage() {
  document.documentElement.lang = language === 'zh' ? 'zh-Hans' : 'en';
  document.title = language === 'zh' ? '小题狂做 · 研究索引' : 'Xiaoti Kuangzuo · Research Index';
  for (const node of document.querySelectorAll('[data-i18n]')) {
    const k = node.dataset.i18n;
    if (typeof t(k) === 'string') node.textContent = t(k);
  }
  for (const node of document.querySelectorAll('[data-placeholder]'))
    node.placeholder = t(node.dataset.placeholder);
  for (const node of document.querySelectorAll('[data-i18n-aria]'))
    node.setAttribute('aria-label', t(node.dataset.i18nAria));
  $('lang-zh').setAttribute('aria-pressed', String(language === 'zh'));
  $('lang-en').setAttribute('aria-pressed', String(language === 'en'));
  try {
    localStorage.setItem('xiaoti-language', language);
  } catch (e) {}
  renderGuide();
  renderRubric();
  filtersOptions();
  if (data) {
    renderOverview();
    renderList();
  } else if (loadFailed) {
    renderError(loadFailed);
  }
}
function renderOverview() {
  let c = data.coverage ?? {};
  $('stat-records').textContent = countFmt(records.length);
  $('stat-total').textContent = countFmt(c.entries_total);
  $('stat-reviewed').textContent = countFmt(c.entries_reviewed);
  $('stat-scored').textContent = countFmt(c.contributions_scored);
  $('stat-commit').replaceChildren();
  const commit = String(data.snapshot_commit ?? '');
  if (/^[0-9a-f]{7,64}$/i.test(commit)) {
    $('stat-commit').append(
      link(commit.slice(0, 10), 'https://github.com/Infinilux/xiaoti-kuangzuo/commit/' + commit, '')
    );
  } else $('stat-commit').textContent = commit || '—';
  const date = data.generated_at ? new Date(data.generated_at) : null;
  $('stat-date').textContent =
    date && Number.isFinite(date.getTime())
      ? date.toLocaleString(language === 'zh' ? 'zh-CN' : 'en-US', {
          dateStyle: 'medium',
          timeStyle: 'short',
          timeZone: 'Asia/Shanghai'
        }) + ' CST'
      : String(data.generated_at ?? '');
  const note = $('coverage-note');
  note.replaceChildren();
  let key = 'unspecifiedCoverage';
  if (exists(c.entries_total) && exists(c.entries_reviewed))
    key = Number(c.entries_reviewed) < Number(c.entries_total) ? 'partialCoverage' : 'completeCoverage';
  note.append(el('span', '', t(key)));
  if (exists(c.exact_score_count) && exists(c.interval_only_count))
    note.append(
      el(
        'span',
        'score-coverage',
        t('coverageBreakdown')(c.exact_score_count, c.interval_only_count, c.independent_scores)
      )
    );
}

function levelTag(value) {
  const level = Explore.levels.find(x => x.id === String(value));
  const tag = el('span', 'level-tag');
  const glyph = el('span', 'level-glyph');
  glyph.setAttribute('aria-hidden', 'true');
  tag.dataset.level = level?.id || '0';
  for (let k = 1; k <= 5; k++) glyph.append(el('i', level && k <= value ? 'filled' : ''));
  tag.append(glyph, el('span', '', level ? level[language] : t('unknownLevel')));
  tag.title = level
    ? t('proofLevel') + ' ' + value + '/5 · ' + pick(level.detailZh, level.detailEn)
    : t('unknownProof');
  return tag;
}
function axisText(r, key) {
  const value = r._values[key],
    range = r._axisRanges[key];
  return value === null && range ? range.join('–') : scoreFmt(value);
}
function miniMetrics(r) {
  const strip = el('div', 'metric-strip');
  for (const k of rubric) {
    const val = r._values[k.key];
    const range = val === null && r._axisRanges[k.key];
    const label = axisText(r, k.key);
    const box = el('div', 'mini-metric' + (range ? ' range' : ''));
    box.title = k[language] + ' · ' + label;
    box.append(el('span', '', k.key), el('strong', '', label));
    const track = el('div', 'mini-track'),
      fill = el('span');
    if (val !== null) fill.style.width = (val / 5) * 100 + '%';
    if (range) {
      fill.style.marginInlineStart = (range[0] / 5) * 100 + '%';
      fill.style.width = ((range[1] - range[0]) / 5) * 100 + '%';
    }
    track.append(fill);
    box.append(track);
    strip.append(box);
  }
  return strip;
}
function thresholdLabel(r, selection = false) {
  const state = Explore.priorityOf(r, selection ? 'selection' : 'actual');
  return state ? t({ yes: 'actualYes', no: 'actualNo', pending: 'actualPending' }[state]) : '';
}
function scoreText(r) {
  if (r._total !== null) return Calibration.formatScore(r._total);
  return r._rankable && r._range.bounds ? r._range.text : '—';
}
function scoreRow(r) {
  const grid = el('div', 'detail-score-row');
  const topic = r._sel === null ? r._selRange.text || '—' : Calibration.formatScore(r._sel);
  const exact = r._total === null ? scoreText(r) : String(+r._total.toFixed(5));
  for (const [key, v, note] of [
    ['selection', topic, thresholdLabel(r, true) || t('selectionUnknown')],
    ['rawA', scoreFmt(r._values.A), ''],
    ['effectiveA', Calibration.formatEffective(r._eff), ''],
    [
      r._total === null ? (r._rankable && r._range.bounds ? 'range' : 'actual') : 'scoreHint',
      exact,
      [r._total !== null && r._rankable ? r._range.text : '', thresholdLabel(r)].filter(Boolean).join(' · ')
    ]
  ]) {
    const node = el('div');
    node.append(el('span', '', t(key)), el('strong', '', v));
    if (note) node.append(el('small', 'range-text', note));
    grid.append(node);
  }
  return grid;
}
function reportLines(r) {
  const lang = isZh() ? 'zh' : 'en';
  const gist = r['reasons_' + lang]?.[2] || getField(r, 'prior');
  const text = x =>
    String(x || '—')
      .replace(/\s+/g, ' ')
      .trim();
  const question = text(getField(r, 'question')),
    result = text(getField(r, 'result'));
  const status = enumLabel(r.status, resultStatuses),
    stamp = text(getField(r, 'verification'));
  const scope = text(getField(r, 'assumptions'));
  const field = text(getField(r, 'field')),
    direction = text(getField(r, 'direction'));
  const grade = scoreText(r);
  const value = grade === '—' ? t('unscored') : grade + '/5';
  const state =
    r._audit.flags.length && r.score_status === 'provisional'
      ? enumLabel('provisional', scoreStatuses) + ' · ' + enumLabel(r._state, scoreStatuses)
      : enumLabel(r._state, scoreStatuses);
  const labels = [value, state, thresholdLabel(r)].filter(Boolean).join(' · ');
  return [
    pick('问题内容　', 'Problem  ') +
      question +
      ' → ' +
      scope +
      ' · ' +
      result +
      ' (' +
      status +
      ') ｜ ' +
      pick('核验　', 'Verification  ') +
      stamp,
    pick('所属领域　', 'Field  ') + field + ' · ' + direction,
    pick('重要性　', 'Importance  ') + labels + ' ｜ ' + text(gist)
  ].join('\n');
}
function renderReport(r) {
  const report = el('details', 'report'),
    head = el('summary', '', t('reportTitle'));
  const lines = el('div', 'report-copy', reportLines(r));
  const copy = button('link-pill', t('copy'));
  copy.addEventListener('click', async () => {
    try {
      await navigator.clipboard.writeText(lines.textContent);
      copy.textContent = t('copied');
    } catch {
      const range = document.createRange();
      range.selectNodeContents(lines);
      const selection = window.getSelection();
      selection.removeAllRanges();
      selection.addRange(range);
      copy.textContent = t('copyManual');
    }
  });
  const panel = el('div', 'disclosure-panel');
  panel.append(lines, copy);
  report.open = reportOpen.has(r._key);
  report.append(head, panel);
  animateDisclosure(report, head, panel, show => {
    if (show) reportOpen.add(r._key);
    else reportOpen.delete(r._key);
  });
  return report;
}
function readingNote(r) {
  const box = el('div', 'reading-note');
  const level = Explore.levels.find(x => x.id === String(r.difficulty));
  box.append(
    levelTag(r.difficulty),
    el('span', '', level ? pick(level.detailZh, level.detailEn) + ' ' + t('levelNote') : t('unknownProof'))
  );
  return box;
}
function compareLink(r) {
  const ref = Calibration.nearest(r._total);
  if (!ref) return null;
  const a = el(
    'a',
    'text-link compare-link',
    pick('邻近参照', 'Nearby benchmark') + ' · ' + ref.author + ' ' + scoreFmt(ref.total, 2) + ' ↓'
  );
  const target = new URL(location.href);
  target.searchParams.set('anchor', ref.id);
  target.searchParams.set('compare', r._id);
  target.hash = 'scale';
  a.href = target.href;
  a.addEventListener('click', event => {
    if (event.ctrlKey || event.metaKey || event.shiftKey || event.altKey) return;
    event.preventDefault();
    comparison = r;
    selectAnchor(ref);
    saveFilters();
    if (location.hash !== '#scale') location.hash = 'scale';
    else $('scale').scrollIntoView({ block: 'start' });
    $('anchor-rail').querySelector('[aria-pressed=true]').focus({ preventScroll: true });
  });
  return a;
}
function addBlock(container, r, key, wide = false) {
  const div = el('section', 'detail-block' + (wide ? ' wide' : ''));
  div.append(el('h3', '', t(key)));
  const keyData = { originalQuestion: 'question', proofSummary: 'proof_summary' }[key] ?? key;
  const val = getField(r, keyData);
  if (val) {
    div.append(el('p', '', val));
    const alt = language === 'zh' ? 'zh' : 'en';
    if (!exists(r[keyData + '_' + alt]))
      div.append(el('small', 'missing', language === 'zh' ? t('alsoOriginal') : t('onlyChinese')));
  } else div.append(el('p', 'missing', t('missing')));
  container.append(div);
}
function proofTextNode(url, body) {
  const pre = el('pre', new URL(url).pathname.toLowerCase().endsWith('.lean') ? '' : 'proof-document', body);
  pre.tabIndex = 0;
  pre.setAttribute('role', 'region');
  pre.setAttribute('aria-label', t('manuscriptRegion'));
  return pre;
}
function renderProof(r, target) {
  const url = localProof(r.proof_local);
  if (!url) return;
  const cached = proofCache.get(url);
  const display = (...nodes) => resizePanel(target, true, () => target.replaceChildren(...nodes));
  if (typeof cached === 'string') {
    display(proofTextNode(url, cached));
    return;
  }
  const loading = el('p', '', t('loadingProof'));
  loading.setAttribute('role', 'status');
  display(loading);
  const promise =
    cached ||
    fetch(url, { credentials: 'same-origin' }).then(res => {
      if (!res.ok) throw new Error(res.status);
      return res.text();
    });
  proofCache.set(url, promise);
  // 快速收起、重开或切换语言后，旧请求不能覆盖新面板。
  const current = () => loading.isConnected && proofOpen.has(r._key);
  promise
    .then(body => {
      proofCache.set(url, body);
      if (current()) display(proofTextNode(url, body));
    })
    .catch(() => {
      proofCache.delete(url);
      if (!current()) return;
      const error = el('p', '', t('proofError'));
      error.setAttribute('role', 'alert');
      display(...[error, link(t('viewProof'), githubProof(r))].filter(Boolean));
    });
}

function renderDetails(r) {
  const details = el('div', 'record-details');
  const top = el('div', 'detail-top');
  for (const item of [link(t('viewSource'), safeExternal(r.source_url)), link(t('viewProof'), githubProof(r))])
    if (item) top.append(item);
  const permalink = el('a', 'text-link', t('permalink') + ' #');
  permalink.href = '#' + r._key;
  top.append(permalink);
  if (exists(r.id)) top.append(el('span', 'mono small', String(r.id)));
  const nearby = compareLink(r);
  if (nearby) top.append(nearby);
  details.append(top, renderReport(r));
  if (r._audit.flags.length || r._audit.trial) details.append(reviewNote(r));
  details.append(scoreRow(r), readingNote(r));
  const grid = el('div', 'detail-grid');
  for (const [key, wide] of [
    ['originalQuestion', true],
    ['assumptions', false],
    ['result', false],
    ['proofSummary', true],
    ['prior', false],
    ['verification', false]
  ])
    addBlock(grid, r, key, wide);
  details.append(grid);
  const url = localProof(r.proof_local),
    github = githubProof(r);
  if (url || github) {
    const sec = el('section', 'proof-section'),
      head = el('div', 'proof-head');
    head.append(el('h3', '', t('proofText')));
    const target = el('div', 'proof-display');
    if (url && new URL(url).pathname.toLowerCase().endsWith('.pdf')) {
      head.append(link(t('openPdf'), url, 'link-pill'));
    } else if (url) {
      const button = el('button', 'solid-button', proofOpen.has(r._key) ? t('hideProof') : t('loadProof'));
      button.type = 'button';
      button.setAttribute('aria-expanded', String(proofOpen.has(r._key)));
      button.addEventListener('click', () => {
        if (proofOpen.has(r._key)) {
          proofOpen.delete(r._key);
          resizePanel(target, false, null, () => target.replaceChildren());
          button.textContent = t('loadProof');
          button.setAttribute('aria-expanded', 'false');
        } else {
          proofOpen.add(r._key);
          button.textContent = t('hideProof');
          button.setAttribute('aria-expanded', 'true');
          renderProof(r, target);
        }
      });
      head.append(button);
      if (proofOpen.has(r._key)) renderProof(r, target);
    } else {
      head.append(link(t('viewProof'), github));
      target.append(el('p', 'missing', t('missing')));
    }
    sec.append(head, target);
    details.append(sec);
  }
  const reasons = el('section', 'reasons');
  reasons.append(el('h3', '', t('reasons')));
  const reasonArr = Array.isArray(r['reasons_' + language])
    ? r['reasons_' + language]
    : Array.isArray(r['reasons_' + (language === 'zh' ? 'en' : 'zh')])
      ? r['reasons_' + (language === 'zh' ? 'en' : 'zh')]
      : [];
  rubric.forEach((k, i) => {
    const rr = el('div', 'reason-row');
    rr.append(
      el('strong', 'reason-key', k.key),
      el('span', 'reason-label', language === 'zh' ? k.zh : k.en),
      el('span', 'reason-num', axisText(r, k.key)),
      el('p', exists(reasonArr[i]) ? '' : 'missing', exists(reasonArr[i]) ? String(reasonArr[i]) : t('missing'))
    );
    reasons.append(rr);
  });
  if (r._range.text)
    reasons.append(
      el(
        'p',
        'small',
        `${t('range')}: ${r._range.text}${r._range.bounds && r._range.bounds[0] < priority && r._range.bounds[1] >= priority ? ' · ' + t('pendingPriority') : ''}`
      )
    );
  if (r._total === null)
    reasons.append(
      el('p', 'missing', r._rankable && r._range.bounds ? t('intervalExplanation') : t('incompleteScore'))
    );
  if (r._conflict) reasons.append(el('p', 'missing', t('scoreConflict')));
  details.append(reasons);
  if (Array.isArray(r.related_ids) && r.related_ids.length) {
    const top = el('div', 'related');
    top.append(el('span', 'small', t('related') + ':'));
    for (const id of r.related_ids) {
      const other = records.find(x => x._id === String(id));
      if (other) {
        const b = el('button', '', String(id));
        b.type = 'button';
        b.addEventListener('click', () => navigateTo(other));
        top.append(b);
      } else top.append(el('span', 'mono small', String(id)));
    }
    details.append(top);
  }
  return details;
}
function renderRecord(r) {
  const item = el('details', 'record');
  item.id = r._key;
  item.open = expanded.has(r._key);
  const summary = el('summary');
  const rank = el('span', 'rank-num', r._rank ? String(r._rank).padStart(2, '0') : '—');
  const main = el('div', 'record-main'),
    copy = el('div', 'record-copy');
  const title = el('h3', 'record-title', fieldName(r, 'title'));
  title.lang = exists(r['title_' + language]) ? pick('zh-Hans', 'en') : pick('en', 'zh-Hans');
  const meta = el('div', 'record-meta');
  if (!exists(r['title_' + language])) meta.append(el('span', '', pick(t('alsoOriginal'), t('onlyChinese'))));
  meta.append(el('span', 'field-name', fieldName(r, 'field')));
  if (getField(r, 'direction')) meta.append(el('span', 'direction', getField(r, 'direction')));
  if (exists(r.status)) {
    const state = el('span', 'status-pill', enumLabel(r.status, resultStatuses));
    state.dataset.status = r.status;
    meta.append(state);
  }
  if (r._sel !== null || r._selRange.text) {
    const value = r._sel !== null ? Calibration.formatScore(r._sel) : r._selRange.text;
    const near = (r._sel >= 4.1 && r._sel <= 4.3) || r._selRange.bounds;
    const verdict = near ? thresholdLabel(r, true) : '';
    const label = el('span', 'history', t('historyShort') + ' ' + value + (verdict ? ' · ' + verdict : ''));
    label.title = t('selection') + ' · ' + thresholdLabel(r, true);
    meta.append(label);
  }
  copy.append(title, meta);
  main.append(copy, levelTag(r.difficulty), miniMetrics(r));
  const score = el('div', 'record-score');
  const interval = r._total === null && r._rankable && !!r._range.bounds;
  const total = el('div', 'total-number' + (interval ? ' range-number' : ''), scoreText(r));
  if (r._total !== null) {
    total.append(el('span', 'denom', ' / 5'));
    total.title =
      t('scoreHint') +
      ' ' +
      String(+r._total.toFixed(5)) +
      (r._range.text ? ' · ' + t('range') + ' ' + r._range.text : '');
  }
  score.append(total);
  const badge = el('span', 'score-state', interval ? t('intervalOnly') : enumLabel(r._state, scoreStatuses));
  badge.dataset.state = r._state;
  score.append(badge);
  if (r._range.bounds?.[1] >= priority || r._total >= 4.1 - 1e-9) {
    score.append(el('span', 'range-text', thresholdLabel(r)));
  }
  if (r._audit.trial) score.append(el('span', 'trial-score', t('trial') + ' ' + trialLabel(r._audit.trial)));
  const arrow = icon('m6 9 6 6 6-6');
  arrow.classList.add('arrow');
  summary.append(rank, main, score, arrow);
  item.append(summary);
  let panel;
  function fill() {
    if (panel) return;
    panel = el('div', 'record-panel');
    panel.append(renderDetails(r));
    item.append(panel);
  }
  if (item.open) fill();
  summary.addEventListener('click', event => {
    if (event.defaultPrevented || !item.animate) return;
    if (reducedMotion.matches && !item.classList.contains('closing')) return;
    event.preventDefault();
    const show = !item.open || item.classList.contains('closing');
    item.classList.toggle('closing', !show);
    if (show) expanded.add(r._key);
    else expanded.delete(r._key);
    fill();
    // 关闭时保留原生 open 到最后一帧，防止浏览器提前隐藏正文。
    resizePanel(
      panel,
      show,
      () => {
        item.open = true;
      },
      () => {
        if (!show) {
          item.open = false;
          item.classList.remove('closing');
          panel.inert = false;
        }
      }
    );
  });
  item.addEventListener('toggle', () => {
    if (!item.isConnected || item.classList.contains('closing')) return;
    if (item.open) {
      expanded.add(r._key);
      fill();
    } else expanded.delete(r._key);
  });
  return item;
}

function renderList(sync = true) {
  if (!data) return;
  const view = filtered(),
    arr = view.rows,
    total = arr.length,
    pages = Math.max(1, Math.ceil(total / perPage));
  page = Math.min(page, pages);
  const start = (page - 1) * perPage,
    end = Math.min(start + perPage, total),
    target = $('ranking-list');
  renderExplorer(view);
  $('ranking-count').textContent = countFmt(total);
  $('count-label').textContent = total ? t('showing')(start + 1, end, total) : t('showingZero')();
  target.setAttribute('aria-busy', 'false');
  const fragment = document.createDocumentFragment();
  if (!total) {
    const message = el('div', 'state-message');
    message.append(
      el('strong', '', records.length ? t('noQuery')($('search').value.trim()) : t('emptyData')),
      el('p', '', records.length ? t('emptyText') : t('loadErrorText'))
    );
    if (records.length) {
      const clear = button('solid-button', t('clearFilters'));
      clear.addEventListener('click', () => {
        resetFilters();
        $('search').focus();
      });
      message.append(clear);
    } else message.append(link(t('repository'), 'https://github.com/Infinilux/xiaoti-kuangzuo'));
    fragment.append(message);
  } else {
    const head = el('div', 'column-header'),
      mid = el('div', 'column-header-main');
    mid.append(
      el('span', '', t('questionColumn')),
      el('span', 'col-level', t('difficulty')),
      el('span', 'col-metrics', t('dimensionsColumn'))
    );
    head.append(el('span', '', t('rank')), mid, el('span', 'col-score', t('actualColumn')), el('span'));
    fragment.append(head);
    for (const row of arr.slice(start, end)) fragment.append(renderRecord(row));
  }
  target.replaceChildren(fragment);
  $('pagination').hidden = pages <= 1;
  $('prev').disabled = page === 1;
  $('next').disabled = page === pages;
  $('page-label').textContent = t('page')(page, pages);
  if (sync) saveFilters();
}
function navigateTo(r, initial = false) {
  let index = filtered().rows.findIndex(x => x._key === r._key);
  if (index < 0) {
    resetFilters(false);
    index = filtered().rows.findIndex(x => x._key === r._key);
  }
  if (index < 0) return;
  page = Math.floor(index / perPage) + 1;
  expanded.add(r._key);
  renderList();
  const node = $(r._key);
  if (node) {
    node.querySelector('summary')?.focus({ preventScroll: true });
    node.scrollIntoView({ behavior: initial || reducedMotion.matches ? 'instant' : 'smooth', block: 'start' });
    history.replaceState(null, '', '#' + r._key);
  }
}
let loadFailed = null;
function renderError(error) {
  $('explore').setAttribute('aria-busy', 'false');
  $('chart-context').textContent = t('loadError');
  $('results-link').textContent = t('retry');
  const target = $('ranking-list');
  target.setAttribute('aria-busy', 'false');
  target.replaceChildren();
  const div = el('div', 'state-message');
  div.append(el('strong', '', t('loadError')), el('p', '', t('loadErrorText')));
  const retry = el('button', 'solid-button', t('retry'));
  retry.type = 'button';
  retry.addEventListener('click', loadData);
  div.append(retry);
  target.append(div);
  $('count-label').textContent = t('loadError');
  const note = $('coverage-note');
  note.replaceChildren(el('span', '', t('loadErrorText')));
}
async function loadData() {
  loadFailed = null;
  $('explore').setAttribute('aria-busy', 'true');
  $('chart-context').textContent = t('loading');
  $('results-link').textContent = t('loading');
  $('ranking-list').setAttribute('aria-busy', 'true');
  $('ranking-list').replaceChildren(el('div', 'state-message', t('loading')));
  try {
    const source = $('archive-data')?.href || 'score-data.json';
    const response = await fetch(source, { credentials: 'same-origin' });
    if (!response.ok) throw new Error('HTTP ' + response.status);
    const parsed = await response.json();
    if (!parsed || !Array.isArray(parsed.records)) throw new Error(t('errorData'));
    data = parsed;
    records = parsed.records.filter(r => r && typeof r === 'object').map(normalize);
    rankRecords();
    filtersOptions();
    restoreFilters();
    renderOverview();
    $('explore').setAttribute('aria-busy', 'false');
    renderScale();
    renderBenchmarks();
    const key = location.hash.slice(1),
      match = records.find(r => r._key === key);
    if (match) navigateTo(match, true);
    else {
      renderList();
      if (['explore', 'ranking', 'scale', 'method', 'benchmarks', 'anchors', 'rubric', 'worked'].includes(key)) {
        requestAnimationFrame(() => {
          if (location.hash === '#' + key) $(key).scrollIntoView({ behavior: 'instant', block: 'start' });
          updateNav();
        });
      }
    }
  } catch (error) {
    loadFailed = error;
    renderError(error);
    console.error('Unable to render the research index', error);
  }
}
document.querySelector('.results-link').addEventListener('click', event => {
  if (!loadFailed) return;
  event.preventDefault();
  loadData();
});
$('filters').addEventListener('submit', e => e.preventDefault());
function focusPage() {
  document.querySelector('.record > summary')?.focus({ preventScroll: true });
  $('ranking').scrollIntoView({ behavior: 'instant', block: 'start' });
}
for (const lang of ['zh', 'en']) {
  $('lang-' + lang).addEventListener('click', () => {
    if (language !== lang) changeLanguage(lang);
  });
}
$('search').addEventListener('input', () => refresh(false));
for (const id of ['field', 'status', 'scorestate', 'sort']) $(id).addEventListener('change', () => refresh());
$('reset').addEventListener('click', () => {
  resetFilters();
  reveal($('ranking-list'));
});
for (const b of document.querySelectorAll('.switch [data-mode]')) {
  b.addEventListener('click', () => {
    if (b.dataset.mode === browse.mode) return;
    browse.mode = b.dataset.mode;
    browse.band = '';
    refresh();
  });
}
for (const b of document.querySelectorAll('.extras button')) {
  b.addEventListener('click', () => choose('band', b.dataset.band));
}
for (const b of document.querySelectorAll('[data-dialog]')) {
  const dialog = $(b.dataset.dialog);
  b.addEventListener('click', () => dialog.showModal());
  dialog.addEventListener('click', e => {
    const r = dialog.getBoundingClientRect();
    if (
      e.target === dialog &&
      (e.clientX < r.left || e.clientX > r.right || e.clientY < r.top || e.clientY > r.bottom)
    )
      dialog.close();
  });
}
for (const [id, delta] of [
  ['prev', -1],
  ['next', 1]
]) {
  $(id).addEventListener('click', () => {
    if ($(id).disabled) return;
    changeView(() => {
      page = Math.max(1, page + delta);
      renderList();
      focusPage();
      updateNav();
    });
  });
}
const sectionLinks = [...document.querySelectorAll('.main-nav a[href^="#"]')];
function updateNav() {
  const top = document.querySelector('.masthead').getBoundingClientRect().bottom + 55;
  let current = sectionLinks[0];
  for (const a of sectionLinks) if ($(a.hash.slice(1)).getBoundingClientRect().top <= top) current = a;
  for (const a of sectionLinks) {
    if (a === current) a.setAttribute('aria-current', 'location');
    else a.removeAttribute('aria-current');
  }
}
let navPending = false;
window.addEventListener(
  'scroll',
  () => {
    if (!navPending) {
      navPending = true;
      requestAnimationFrame(() => {
        navPending = false;
        updateNav();
      });
    }
  },
  { passive: true }
);
window.addEventListener('resize', updateNav);
window.addEventListener('hashchange', () => {
  const match = records.find(x => x._key === location.hash.slice(1));
  if (match) navigateTo(match);
});
applyLanguage();
updateNav();
loadData();
