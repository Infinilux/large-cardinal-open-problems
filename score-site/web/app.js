'use strict';
// Static archive: all external record strings and manuscript text are rendered
// through textContent. No renderer or script is fetched from the network.
const translations={
 zh:{skip:'跳到研究索引',navRanking:'研究排行',navMethod:'评分说明',archiveLabel:'数学研究档案',heroTitle:'小题狂做',heroSubtitle:'开问题与证明 · 数学研究索引',heroDescription:'从文献中的具体问题出发，记录原题、候选证明、反例与形式化核验。评分衡量研究贡献，不是证明正确性或首创性的保证。',statTotal:'索引条目',statReviewed:'已审核条目',statScored:'独立贡献评分',statSnapshot:'数据快照',loading:'正在载入索引。',rankingTitle:'成果排行',methodLink:'了解评分方法 ↓',rankingNote:'按实际成果分排序。选题分与实际成果分分开显示；4.20 是选题优先线，不是入库门槛。评分缺失或证据不足时单独标注。',searchLabel:'搜索',searchPlaceholder:'题号、作者、定理、关键词…',fieldLabel:'领域',allFields:'全部领域',statusLabel:'成果状态',allStatuses:'全部状态',scoreStatusLabel:'评分状态',allScoreStatuses:'全部评分状态',sortLabel:'排序',clearFilters:'重置筛选',prevPage:'上一页',nextPage:'下一页',methodTitle:'评分方法 v1.4',methodVersion:'版本 1.3',methodIntro:'选题分用于计划研究顺序，成果分体现实际完成的数学增量。五个分量均为 0–5 分，以 0.1 为基本刻度；只在显示最终结果时舍入。K 只评价原题在领域的位置，其余分量评价实际成果。',formulaCaption:'实际成果分',formulaNote:'核心程度较低时，实际计入的原题幅度相应降低。',priorityTitle:'优先线与入库',priorityText:'选题分 ≥ 4.20 优先研究，低于 4.20 并不意味着不得收录。区间跨线时保持待定；4.10–4.30 附近显示两位小数并标出是否过线。一个完整的小结论也可能值得保留，但不能因此抬高分数。',reviewTitle:'独立评分与不确定性',reviewText:'正式分由非证明者独立给出；拟 ≥ 4.00 的成果需要两名独立评分者。分项差 ≥ 0.5 时先核对证据，再分别计算总分并取平均，仍有分歧则保留区间。旧分标暂评；缺口挂起。分差 < 0.10 或区间重叠时，不声称哪项成果更强。',verificationTitle:'核验与先案',verificationText:'引用原题与明确的先案，区分完整原题、独立分问、局部结论、条件结论与未解。独立贡献数不等于题目数。纸面证明、Lean 关键推理与 Lean 主定理应分别标明；均不等于同行评审。',footerDescription:'数学开问题、候选证明与核验档案',repository:'源仓库 ↗',corrections:'勘误 / 讨论 ↗',top:'回到顶部 ↑',calibrationTitle:'尺度与校准',anchorIntro:'0：无贡献；1：很小但可以指出。每一档内 .1–.3 表示刚超过下档，.4–.6 表示中间，.7–.9 表示接近上档。证据不足时给区间，不填 0，也不只平均已有分项。已知复证可以 A=5、I=0。D 不重复 K、I 或原题；T 不能只写潜在可迁移性。',scoreBands:'总分档位（不是证明正确性等级）',calibrationExamples:'校准示例（K / Aeff / I / D / T / 总分）',rank:'序',questionColumn:'题目 / 成果',dimensionsColumn:'五维评分',actualColumn:'实际成果分',originalQuestion:'原始问题',assumptions:'假设与范围',result:'实际结论',proofSummary:'证明摘要',prior:'先案与新颖性',verification:'核验记录',reasons:'分项依据',proofText:'完整原稿',loadProof:'读取完整原稿',hideProof:'收起完整原稿',loadingProof:'正在读取原稿…',proofError:'无法载入站内原稿。可打开 GitHub 原文件。',viewSource:'文献原题 ↗',viewProof:'GitHub 证明 ↗',permalink:'本条链接',selection:'选题分',actual:'实际成果分',rawA:'原始 A',effectiveA:'计入 Aeff',range:'区间',status:'状态',scoreStatus:'评分状态',unknown:'未提供',missing:'本快照尚未提供这部分资料。',unscored:'未评分',priority:'达到优先线',belowPriority:'低于优先线',pendingPriority:'跨线待定',selectionUnknown:'选题未评分',related:'相关条目',emptyTitle:'没有符合条件的条目',emptyText:'试试更短的关键词，或清除筛选条件。',loadError:'数据尚未载入',loadErrorText:'当前无法读取 score-data.json。请重试，或到源仓库查看原始材料。',retry:'重新载入',errorData:'索引格式无效。',emptyData:'当前快照还没有可展示的记录。',partialCoverage:'审核进行中：统计覆盖尚未完整，未评分不代表 0 分。',completeCoverage:'当前快照审核覆盖已达总条目数。',unspecifiedCoverage:'当前快照未提供全部审核统计，勿将空白理解为 0。',showing:(a,b,n,total)=>`显示 ${a}–${b} / ${n} 条筛选结果（共 ${total} 条记录）`,showingZero:(n)=>`没有匹配条目（共 ${n} 条记录）`,page:(a,b)=>`第 ${a} / ${b} 页`,sortActual:'成果总分 ↓',sortSelection:'选题分 ↓',sortK:'K 核心 ↓',sortA:'原始 A ↓',sortEff:'计入 Aeff ↓',sortI:'I 增量 ↓',sortD:'D 下游 ↓',sortT:'T 迁移 ↓',sortTitle:'题目 A–Z',sortEntry:'索引顺序',scoreOrderNote:'当前排序包括暂评记录；正式与暂评状态分别标明。',incompleteScore:'分项缺失，不计算总分。',scoreConflict:'提供的总分与原始分项计算不一致；显示按 v1.3 公式计算的值。',alsoOriginal:'仅有英语文本',onlyChinese:'仅有中文文本'},
 en:{skip:'Skip to research index',navRanking:'Ranking',navMethod:'Method',archiveLabel:'Research archive',heroTitle:'Open Problems',heroSubtitle:'Mathematical proofs · Research index',heroDescription:'Starting from questions in the literature, this archive records candidate arguments, counterexamples and formal verification. Scores describe research contributions, not guarantees of correctness or priority.',statTotal:'Indexed entries',statReviewed:'Entries reviewed',statScored:'Contributions scored',statSnapshot:'Snapshot',loading:'Loading the index.',rankingTitle:'Contribution rankings',methodLink:'Scoring method ↓',rankingNote:'Sorted by actual contribution score. Topic selection and contribution scores are separate. A selection score of 4.20 is a research-priority line, not an inclusion threshold. Missing or uncertain assessments are marked.',searchLabel:'Search',searchPlaceholder:'Question, author, theorem, keyword…',fieldLabel:'Field',allFields:'All fields',statusLabel:'Result status',allStatuses:'All statuses',scoreStatusLabel:'Score status',allScoreStatuses:'All score statuses',sortLabel:'Sort',clearFilters:'Reset filters',prevPage:'Previous',nextPage:'Next',methodTitle:'Assessment method v1.4',methodVersion:'Version 1.3',methodIntro:'Topic selection scores guide research priorities; actual scores measure what was accomplished. All five dimensions run from 0 to 5 in steps of 0.1. Round only the displayed final result. K assesses the original question’s place in its field; the others evaluate the actual contribution.',formulaCaption:'Actual contribution score',formulaNote:'A less central question receives a proportionally smaller effective scope contribution.',priorityTitle:'Priority and inclusion',priorityText:'A selection score ≥ 4.20 is a research priority, not an inclusion rule. A range crossing the line remains undecided. Show two decimal places near 4.10–4.30 and state which side of the line a score falls on. Completed small results may still be useful and included.',reviewTitle:'Independent scoring and uncertainty',reviewText:'Formal scores come from someone other than the prover. Proposed totals ≥ 4.00 require two independent reviewers. Resolve dimension gaps ≥ 0.5 against evidence before separately computing and averaging the totals; retain a range if disagreement remains. Earlier scores are provisional; gaps are suspended. Do not claim a stronger result for differences < 0.10 or overlapping ranges.',verificationTitle:'Verification and prior work',verificationText:'Cite the original question and prior work. Distinguish full questions, independent subquestions, partial and conditional results, and unresolved issues. Count independent contributions, not question labels. Paper proofs, Lean key arguments and Lean formal main theorems are distinct; none replaces peer review.',footerDescription:'Mathematical open problems, candidate proofs and verification',repository:'Repository ↗',corrections:'Corrections / discussion ↗',top:'Back to top ↑',calibrationTitle:'Scale and calibration',anchorIntro:'0 = no contribution; 1 = small but identifiable. Within an anchor band, .1–.3 is just above the lower level, .4–.6 is intermediate, and .7–.9 approaches the upper level. Use ranges when evidence is lacking: never fill gaps with zero or average only populated dimensions. A known re-proof may have A=5 and I=0. D must not repeat K, I or the original problem; T needs evidence beyond potential reuse.',scoreBands:'Overall score bands (not proof-correctness grades)',calibrationExamples:'Calibration examples (K / Aeff / I / D / T / total)',rank:'#',questionColumn:'Question / contribution',dimensionsColumn:'Five dimensions',actualColumn:'Contribution',originalQuestion:'Original question',assumptions:'Assumptions and scope',result:'Actual result',proofSummary:'Proof summary',prior:'Prior work and novelty',verification:'Verification',reasons:'Dimension rationale',proofText:'Full manuscript',loadProof:'Read full manuscript',hideProof:'Hide full manuscript',loadingProof:'Loading manuscript…',proofError:'The manuscript is unavailable on the site. Open the GitHub source instead.',viewSource:'Original paper ↗',viewProof:'Proof on GitHub ↗',permalink:'Permalink',selection:'Selection score',actual:'Contribution score',rawA:'Raw A',effectiveA:'Effective Aeff',range:'Range',status:'Status',scoreStatus:'Score status',unknown:'Not supplied',missing:'This part is not available in the current snapshot.',unscored:'Unscored',priority:'Priority line met',belowPriority:'Below priority line',pendingPriority:'Range crosses line',selectionUnknown:'Selection unscored',related:'Related records',emptyTitle:'No matching records',emptyText:'Try a shorter term or reset the filters.',loadError:'Data not loaded',loadErrorText:'The index could not read score-data.json. Retry or consult the original repository.',retry:'Retry',errorData:'The index data is invalid.',emptyData:'There are no records in this snapshot yet.',partialCoverage:'Review in progress. Coverage is incomplete; unscored does not mean zero.',completeCoverage:'Review coverage reaches the total indexed entries in this snapshot.',unspecifiedCoverage:'This snapshot does not include complete coverage statistics. Missing values are not zero.',showing:(a,b,n,total)=>`Showing ${a}–${b} of ${n} matches (${total} records)`,showingZero:(n)=>`No matching entries (${n} records)`,page:(a,b)=>`Page ${a} of ${b}`,sortActual:'Contribution score ↓',sortSelection:'Selection score ↓',sortK:'K · centrality ↓',sortA:'Raw A ↓',sortEff:'Effective Aeff ↓',sortI:'I · increment ↓',sortD:'D · downstream ↓',sortT:'T · transfer ↓',sortTitle:'Title A–Z',sortEntry:'Index order',scoreOrderNote:'This numeric order includes provisional assessments; score status is shown separately.',incompleteScore:'Missing dimensions; no total calculated.',scoreConflict:'The stored total differs from the raw dimensions; the v1.3 calculation is displayed.',alsoOriginal:'English text only',onlyChinese:'Chinese text only'}
};
const rubric=[
 {key:'K',zh:'原题核心',en:'Core centrality',descZh:'原题在整个主要研究领域中的位置，不等于在一个狭小子方向的地位。',descEn:'Position of the original question in the broader research field, not merely a narrow subtopic.',az:['局部构造中的问题','成熟方向的实质问题','主要研究路线关键问题','关乎领域基础框架或长期核心纲领'],ae:['Local construction issue','Substantial question in an established area','Key question in a major research programme','Foundational framework or long-standing central programme']},
 {key:'A',zh:'原始幅度',en:'Original scope',descZh:'实际回答保留了原题多少范围、量词、方向和前提。计入值为 Aeff。',descEn:'How much of the original scope, quantifiers, direction and hypotheses the actual result retains. The formula uses Aeff.',az:['受限特例','一个实质分支或关键归约','原设定主体或主要范围精确界','完整回答，保留量词、方向、假设'],ae:['Restricted special case','Substantial branch or key reduction','Main scope or sharp bound in the original setup','Complete answer preserving quantifiers, direction and assumptions']},
 {key:'I',zh:'先案增量',en:'Increment over prior work',descZh:'实际成果相对最近、最相关先案的新增内容。',descEn:'What the result adds beyond the closest relevant prior work.',az:['小幅放宽或补边界','去实质假设或新非平凡反例','跨已知方法主要限制或长期最优界','推翻长期预期或打开整类结果'],ae:['Small relaxation or boundary case','Removes substantive hypothesis or gives nontrivial new counterexample','Overcomes a major limitation or settles a long-standing optimal bound','Overturns a long-standing expectation or opens an entire class of results']},
 {key:'D',zh:'下游作用',en:'Downstream impact',descZh:'具体具名问题或已知事实的非平凡推论，不重复计算原题、K 或 I。',descEn:'Concrete nontrivial consequences for named problems or established results; do not count the original question, K or I again.',az:['简化已知论证','一项具体非平凡应用','推进多个具名问题或移除另一主线障碍','多个方向改变路线'],ae:['Simplifies a known argument','One concrete nontrivial application','Advances several named problems or removes another main-line obstacle','Changes the routes of multiple research directions']},
 {key:'T',zh:'可迁移性',en:'Transferability',descZh:'证明技术实际迁移到了什么对象；不能仅是未来潜力。',descEn:'Where the argument actually transfers; potential future applicability alone is insufficient.',az:['同构造微调','明确邻近问题','统一引理或覆盖多类对象','通用框架'],ae:['Minor adaptation of the same construction','Explicit neighbouring problem','Unifying lemma or covers several types of objects','Broadly applicable framework']}
];
const bands=[['5.0','历史性结果','Historic breakthrough'],['4.5–4.9','改变领域基本认识 / 长期核心猜想','Changes basic understanding / long-standing core conjecture'],['4.0–4.4','主要方向重大突破，有明确后续','Major advance in a principal research direction, with clear follow-up'],['3.5–3.9','重要开放问题，明显理论价值','Important open question with substantial theoretical value'],['3.0–3.4','有分量的独立成果','Substantial independent contribution'],['2.5–2.9','有价值专业问题','Valuable specialist problem'],['2.0–2.4','局部实质改进','Substantive local improvement'],['1.0–1.9','较小补充','Minor addition'],['< 1.0','有限','Limited']];
const scoreStatuses={audit:['待复核','Review needed'],independent:['独立评分','Independent'],dual_review:['双人独评','Dual review'],provisional:['暂评','Provisional'],pending:['待评分','Pending'],disputed:['有分歧','Disputed'],suspended:['挂起','Suspended']};
const resultStatuses={complete:['完整候选','Complete candidate'],completed:['完整候选','Complete candidate'],full:['完整候选','Complete candidate'],candidate:['候选成果','Candidate result'],scoped:['限定范围','Scoped'],partial:['部分结果','Partial'],conditional:['条件结果','Conditional'],open:['未解','Open'],unresolved:['未解','Unresolved'],prior:['已有先案','Prior result'],known:['已知结果','Known result'],duplicate:['同一贡献（重复入口）','Same contribution (duplicate entry)'],related:['同一贡献（补充入口）','Same contribution (related entry)'],unreviewed:['未完成评级','Not yet rated'],subquestion:['独立分问','Independent subquestion'],excluded:['排除','Excluded'],unverified:['待核验','Unverified'],counterexample:['反例','Counterexample'],correction:['勘误','Correction'],supplement:['补充结果','Supplement'],reproof:['复证','Re-proof']};
const $=id=>document.getElementById(id);
function el(tag,cls,content){const n=document.createElement(tag);if(cls)n.className=cls;if(content!==undefined&&content!==null)n.textContent=String(content);return n;}
let language='zh';try{if(localStorage.getItem('xiaoti-language')==='en')language='en';}catch(e){}
translations.zh.star='点个 Star';translations.en.star='Give a star';
Object.assign(translations.zh,{methodLink:'了解评分方法',repository:'源仓库',corrections:'勘误与讨论',top:'回到顶部',viewSource:'阅读原论文',viewProof:'在 GitHub 阅读证明',openPdf:'打开原稿 PDF',historyShort:'历史选题分',manuscriptRegion:'完整证明原稿',navName:'页面导航',localeName:'语言选择',statsName:'档案收录统计',paginationName:'分页',noQuery:q=>q?`没有与“${q}”匹配的条目。`:'没有符合筛选条件的条目。'});
Object.assign(translations.en,{navRanking:'Ranking',navMethod:'Method',methodLink:'Read the scoring method',repository:'Source repository',corrections:'Corrections and discussion',top:'Back to top',viewSource:'Read original paper',viewProof:'Read proof on GitHub',openPdf:'Open manuscript PDF',historyShort:'Historical topic score',manuscriptRegion:'Full proof manuscript',navName:'Page navigation',localeName:'Language selection',statsName:'Archive coverage',paginationName:'Pagination',noQuery:q=>q?`No records match “${q}”.`:'No records match the filters.'});
translations.zh.selection='历史选题分（非 v1.3 实际成果分）';translations.en.selection='Historical topic score (not actual v1.3)';
translations.zh.sortSelection='历史选题分 ↓';translations.en.sortSelection='Historical topic score ↓';
translations.zh.selectionUnknown='未记录历史选题分';translations.en.selectionUnknown='No historical topic score';
translations.zh.actualYes='成果数值 ≥ 4.20';translations.en.actualYes='Actual score ≥ 4.20';
translations.zh.actualNo='成果数值 < 4.20';translations.en.actualNo='Actual score < 4.20';
translations.zh.actualPending='成果区间跨 4.20 · 待定';translations.en.actualPending='Actual range crosses 4.20 · undecided';
Object.assign(translations.zh,{
  methodTitle:'评分方法 v1.4',methodVersion:'锚点校准',rank:'序',actualColumn:'原始分',sortActual:'原始成果分 ↓',
  rankingNote:'按原始分排序。锚点试评单列。原分 ≥ 4.00 未经双评、下游依据重复或引用预设分，均须复核。仅有区间的记录不排名，列在点估分后。',
  intervalExplanation:'仅显示区间，不取中点排位。区间重叠不能据此宣称更强。',
  reviewText:'正式分由未参与证明的人评定。原分达到 4.00 须双评。分项相差至少 0.5 时先核对证据。下游作用须有独立结论，技术迁移须有另一用途。预设分不能当证据。',
  reasons:'原始分项依据',trial:'试评',check:'待复核',compare:'已发表定理对照',auditLink:'查看已发表定理与复核规则',
  repeat:'D 的评分理由复述成果摘要，需定位独立下游结论。',preset:'评分引用了预设锚分，需要重新独立判断。',second:'原分达到 4.00，尚缺双人独立评分。'
});
Object.assign(translations.en,{
  methodTitle:'Scoring method v1.4',methodVersion:'Calibration',rank:'#',actualColumn:'Original score',sortActual:'Original score ↓',
  rankingNote:'Sorted by original score. Single-reader trials are separate. Scores ≥ 4.00 without dual review, repeated downstream claims or preset ratings require review. Range-only records follow point estimates without a rank.',
  intervalExplanation:'No midpoint ranking. Overlapping ranges cannot establish superiority.',
  reviewText:'Reviewers must be independent of the proof. Scores of 4.00 or more require two reviewers. Resolve axis gaps of at least 0.5 against evidence. D needs a separate consequence, T a demonstrated transfer. Preset scores are not evidence.',
  reasons:'Original rationale',trial:'Trial',check:'Review needed',compare:'Published benchmarks',auditLink:'Published results and review rules',
  repeat:'D repeats the result summary. Identify a separate consequence.',preset:'The rationale cites a preset score. Reassess independently.',second:'Original score ≥ 4.00 without two independent ratings.'
});
translations.zh.pendingPriority='跨线待定';translations.en.pendingPriority='Spans priority line; undecided';
translations.zh.intervalOnly='区间评分 · 点值未定';translations.en.intervalOnly='Range score · point undetermined';
translations.zh.openPdf='打开原稿 PDF';translations.en.openPdf='Open manuscript PDF';
translations.zh.coverageBreakdown=(n,m,k)=>`点值 ${countFmt(n)} · 区间 ${countFmt(m)} · 原独评记录 ${countFmt(k)}`;translations.en.coverageBreakdown=(n,m,k)=>`Point scores ${countFmt(n)} · ranges ${countFmt(m)} · originally independent ${countFmt(k)}`;
const t=k=>translations[language][k]??k;
let data=null, records=[],page=1;const perPage=24,expanded=new Set(),proofOpen=new Set(),proofCache=new Map();
const priority=4.2;
const reducedMotion=matchMedia('(prefers-reduced-motion: reduce)');
const motion={enter:210,open:310,close:220,ease:'cubic-bezier(.22,.72,.25,1)'};

// 仅在切换结果时入场，连续输入搜索词时保持列表稳定。
function reveal(node){
  if(reducedMotion.matches||!node.animate)return;
  node.animate([{opacity:.45,transform:'translateY(7px)'},{opacity:1,transform:'none'}],
    {duration:motion.enter,easing:motion.ease});
}
function changeLanguage(lang){
  // 直接更新文字，避免浏览器的整页转场在语言切换时拦住后续点击。
  const top=document.querySelector('.masthead').getBoundingClientRect().bottom;
  const anchor=[...document.querySelectorAll('.record')].find(node=>{
    const box=node.getBoundingClientRect();
    return box.bottom>top&&box.top<=top;
  });
  const previousTop=anchor?.getBoundingClientRect().top;
  language=lang;
  applyLanguage();
  const next=anchor&&$(anchor.id);
  if(next)window.scrollBy({top:next.getBoundingClientRect().top-previousTop,behavior:'instant'});
  updateNav();
  if(reducedMotion.matches)return;
  for(const node of document.querySelectorAll('main > section, .site-footer')){
    const box=node.getBoundingClientRect();
    if(box.bottom>top&&box.top<window.innerHeight)reveal(node);
  }
}
function changeView(update){
  if(reducedMotion.matches)return update();
  // 翻页跨越整页长列表，用视口快照过渡，避免快速滚过几十条记录。
  if(document.startViewTransition){
    document.startViewTransition(update);
  }else{
    update();
    reveal($('ranking-list'));
    reveal(document.querySelector('.intro'));
  }
}

// 取动画中这一帧的实际高度，支持连续反向点击及加载中途变为正文。
const panelAnimations=new WeakMap();
function resizePanel(panel,show,update,finish){
  const previous=panelAnimations.get(panel);
  const animate=panel.isConnected&&!reducedMotion.matches&&panel.animate;
  const closed=panel.parentElement?.matches('details:not([open])');
  const from=animate&&!closed?panel.getBoundingClientRect().height:0;
  const opacity=animate&&from?getComputedStyle(panel).opacity:0;
  if(previous){
    previous.onfinish=null;
    previous.cancel();
    panelAnimations.delete(panel);
  }
  panel.inert=!show;
  update?.();
  const to=animate&&show?panel.getBoundingClientRect().height:0;
  if(from===to){finish?.();return;}
  const animation=panel.animate([
    {height:from+'px',opacity,overflow:'hidden'},
    {height:to+'px',opacity:show?1:0,overflow:'hidden'}
  ],{duration:show?motion.open:motion.close,easing:motion.ease,fill:'both'});
  panelAnimations.set(panel,animation);
  animation.onfinish=()=>{
    panelAnimations.delete(panel);
    animation.cancel();
    finish?.();
  };
}
function exists(v){return v!==null&&v!==undefined&&v!=='';}
function num(v){if(!exists(v)||typeof v==='boolean'||typeof v==='object')return null;const n=Number(v);return Number.isFinite(n)&&n>=0&&n<=5?n:null;}
function scoreFmt(x,d=1){return x===null||x===undefined?'—':Number(x).toFixed(d)}
function countFmt(v){if(!exists(v))return '—';const n=Number(v);return Number.isFinite(n)?n.toLocaleString(language==='zh'?'zh-CN':'en-US'):'—';}
function getField(r,field){let v=r[field+'_'+language];if(exists(v))return String(v);v=r[field+'_'+(language==='zh'?'en':'zh')];return exists(v)?String(v):'';}
function fieldPair(r,field){return [r[field+'_zh']??'',r[field+'_en']??''].join('\u001f');}
function fieldName(r,field){return getField(r,field)||t('unknown')}
function enumLabel(v,map){if(!exists(v))return t('unknown');const entry=map[String(v).toLowerCase()];return entry?entry[language==='zh'?0:1]:String(v)}
function rangeInfo(v){if(!exists(v))return {text:'',bounds:null};let a,b;if(Array.isArray(v)&&v.length>=2){[a,b]=v;}else if(typeof v==='object'){a=v.min??v.low??v.lower??v.from;b=v.max??v.high??v.upper??v.to;}else if(typeof v==='string'){const m=v.match(/(\d(?:\.\d+)?)\s*[-–—〜~至,，]\s*(\d(?:\.\d+)?)/);if(m){a=m[1];b=m[2]}}const x=num(a),y=num(b);if(x!==null&&y!==null&&x<=y)return {text:`${x.toFixed(2)}–${y.toFixed(2)}`,bounds:[x,y]};return {text:typeof v==='object'?'':String(v),bounds:null};}
function safeExternal(raw){if(!exists(raw))return null;try{const u=new URL(String(raw));return ['https:','http:'].includes(u.protocol)?u.href:null}catch(e){return null}}
function githubProof(r){if(!exists(r.proof_path))return null;const direct=safeExternal(r.proof_path);if(direct)return direct;let path=String(r.proof_path).replace(/^\.\//,'');if(path.startsWith('/')||path.split('/').includes('..')||path.includes('\\'))return null;const snapshot=String(data?.snapshot_commit??'main');const branch=/^[0-9a-f]{7,64}$/i.test(snapshot)?snapshot:'main';return 'https://github.com/Infinilux/xiaoti-kuangzuo/blob/'+branch+'/'+path.split('/').map(encodeURIComponent).join('/');}
function localProof(raw){if(!exists(raw))return null;try{const base=new URL('.',location.href),u=new URL(String(raw),base);if(u.origin!==base.origin||!['https:','http:'].includes(u.protocol)||!u.pathname.startsWith(base.pathname))return null;return u.href}catch(e){return null}}
function link(label,url,cls='link-pill'){if(!url)return null;const a=el('a',cls,label);a.href=url;a.target='_blank';a.rel='noopener noreferrer';return a}
function normalize(r,i){const vals={};for(const k of ['K','A','I','D','T'])vals[k]=num(r[k]);const rankable=['complete','subquestion','scoped','conditional'].includes(String(r.status).toLowerCase());const audit=Calibration.review(r);let total=null,eff=null,conflict=false;if(rankable&&Object.values(vals).every(x=>x!==null)){eff=vals.A*Math.min(5,vals.K+1)/5;total=Calibration.score(Calibration.axes.map(k=>vals[k]));const given=num(r.total);if(given!==null&&Math.abs(given-total)>.0051)conflict=true;}const id=String(r.id??r.entry??i+1);return {...r,_audit:audit,_state:audit.flags.length?'audit':r.score_status,_i:i,_key:'record-'+encodeURIComponent(id).replace(/~/g,'%7E').replace(/%/g,'~'),_id:id,_values:vals,_eff:eff,_total:total,_conflict:conflict,_rankable:rankable,_sel:num(r.selection_score),_selRange:rangeInfo(r.selection_score),_range:rangeInfo(r.score_range),_field:fieldPair(r,'field'),_search:Object.entries(r).filter(([k,v])=>typeof v==='string'||typeof v==='number'||Array.isArray(v)).map(([k,v])=>String(v)).join(' ').normalize('NFKC').toLocaleLowerCase()};}
function rankRecords(){const sorted=records.filter(r=>r._total!==null).sort((a,b)=>b._total-a._total||a._i-b._i);let previous=null,rank=0;for(let i=0;i<sorted.length;i++){const r=sorted[i];if(previous===null||Math.abs(previous-r._total)>1e-9)rank=i+1;r._rank=rank;previous=r._total;}}
const sortKeys=[['actual','sortActual'],['selection','sortSelection'],['K','sortK'],['A','sortA'],['eff','sortEff'],['I','sortI'],['D','sortD'],['T','sortT'],['title','sortTitle'],['entry','sortEntry']];
function setOptions(select,items,all,old){select.replaceChildren();if(all!==null){const opt=el('option','',all);opt.value='';select.append(opt)}for(const [val,label] of items){const opt=el('option','',label);opt.value=val;select.append(opt)}if([...select.options].some(o=>o.value===old))select.value=old;}
function filtersOptions(){const fs=$('field'),ss=$('status'),qs=$('scorestate'),sort=$('sort');const fields=new Map();const states=new Set(),qstates=new Set();for(const r of records){if(r._field.replace('\u001f',''))fields.set(r._field,fieldName(r,'field'));if(exists(r.status))states.add(String(r.status));if(exists(r._state))qstates.add(String(r._state));}setOptions(fs,[...fields].sort((a,b)=>a[1].localeCompare(b[1],language)),t('allFields'),fs.value);setOptions(ss,[...states].map(s=>[s,enumLabel(s,resultStatuses)]).sort((a,b)=>a[1].localeCompare(b[1],language)),t('allStatuses'),ss.value);setOptions(qs,[...qstates].map(s=>[s,enumLabel(s,scoreStatuses)]).sort((a,b)=>a[1].localeCompare(b[1],language)),t('allScoreStatuses'),qs.value);const old=sort.value||'actual';setOptions(sort,sortKeys.map(([key,label])=>[key,t(label)]),null,old);}
function renderRubric(){const container=$('rubric');container.replaceChildren();for(const r of rubric){const row=el('div','rubric-row');row.setAttribute('role','listitem');row.append(el('span','rubric-letter',r.key),el('span','rubric-name',language==='zh'?r.zh:r.en));const e=el('div','rubric-explanation');e.append(el('p','',language==='zh'?r.descZh:r.descEn));const list=language==='zh'?r.az:r.ae;for(let i=0;i<list.length;i++)e.append(el('p','rubric-anchor',`${i+2} · ${list[i]}`));row.append(e);container.append(row)}const cal=$('anchors');cal.replaceChildren();cal.append(el('h3','',t('calibrationTitle')),el('p','',t('anchorIntro')),el('h3','',t('scoreBands')));for(const [span,zh,en] of bands)cal.append(el('p','',`${span} — ${language==='zh'?zh:en}`));renderBenchmarks();}
function trialLabel(trial){
  const [lo,hi]=trial.range;
  return lo===hi?scoreFmt(lo,2):scoreFmt(lo,2)+'–'+scoreFmt(hi,2);
}
function reviewNote(r){
  const box=el('section','review-note');
  const {flags,trial}=r._audit;
  const zh=language==='zh';
  box.append(el('h3','',zh?'锚点复核':'Benchmark review'));
  box.append(el('p','',(zh?'原始状态 · ':'Original status · ')+enumLabel(r.score_status,scoreStatuses)));
  for(const flag of flags)box.append(el('p','',t(flag)));
  if(trial){
    const anchor=Calibration.anchors.find(a=>a.id===trial.anchor);
    box.append(el('strong','',scoreFmt(r._total,2)+' → '+trialLabel(trial)+(zh?'（单人试评）':' (single-reader trial)')));
    box.append(el('p','axis-values',Calibration.axes.map((k,j)=>k+' '+(Array.isArray(trial.v[j])?trial.v[j].join('–'):scoreFmt(trial.v[j]))).join(' · ')));
    box.append(el('p','',trial[language]));
    box.append(el('p','',(zh?'参照 · ':'Benchmark · ')+anchor.author+' '+scoreFmt(anchor.total,2)));
  }
  const jump=el('a','text-link',t('auditLink'));jump.href='#benchmarks';box.append(jump);
  return box;
}
function renderBenchmarks(){
  const box=$('benchmarks'),zh=language==='zh';
  box.replaceChildren(el('h3','',t('compare')));
  if(!data)return;
  const base=Calibration.compare(records,4);
  const checks=records.filter(r=>r._audit.flags.length).length;
  box.append(el('p','bench-intro',zh?
    `全库 ${base.n} 条点估分，另有 ${base.intervals} 条仅有区间。下表按贡献计数，不随筛选变化。锚分是同一量表下的单人判断，不代表学界定分。`:
    `All ${base.n} point estimates and ${base.intervals} range-only records, counted by contribution regardless of filters. Benchmark scores are one reader’s judgements, not consensus ratings.`));
  const table=el('table','benchmark-table'),thead=el('thead'),tr=el('tr'),body=el('tbody');
  for(const label of zh?['已发表结果与五维分','锚分','高于','同分','区间达线¹']:['Published result and axes','Score','Above','Tied','Ranges¹']){
    const th=el('th','',label);th.scope='col';tr.append(th);
  }
  thead.append(tr);table.append(thead,body);
  for(const a of Calibration.anchors){
    const stats=Calibration.compare(records,a.total);
    const row=el('tr'),name=el('th');name.scope='row';
    name.append(link(a.author+' · '+a[language],'https://doi.org/'+a.doi,'text-link'));
    name.append(el('span','axis-values',Calibration.axes.map((k,i)=>k+' '+scoreFmt(a.v[i])).join(' · ')));
    name.append(el('span','bench-reason',zh?a.whyZh:a.whyEn));
    row.append(name);
    for(const value of [scoreFmt(a.total,2),stats.above,stats.tied,stats.lower+'–'+stats.upper])row.append(el('td','',value));
    body.append(row);
  }
  box.append(table,el('p','',zh?
    '¹ 区间列给出下界已达标数至上界可达标数。点估分用未舍入值比较，微小差异不表示学术优劣。':
    '¹ Lower endpoint meets the score to upper endpoint could meet it. Point comparisons precede rounding. Small gaps do not establish superiority.'));
  const focus=Calibration.anchors.find(a=>a.id==='ghk');
  const group=records.filter(r=>r.field_zh==='集合论');
  const counts=Calibration.compare(group,focus.total);
  if(counts.n)box.append(el('p','example',zh?
    `同领域对照 · 集合论 ${counts.n} 条点估分中，${counts.above+counts.tied} 条达到类 Fodor 参照分 ${scoreFmt(focus.total,2)}。请结合原题范围和下游证据判断。`:
    `Within set theory, ${counts.above+counts.tied} of ${counts.n} point estimates reach the class Fodor benchmark of ${scoreFmt(focus.total,2)}. Check scope and downstream evidence before comparing.`));
  const controls=el('div','detail-top');
  const button=el('button','solid-button',zh?`查看 ${checks} 条待复核记录`:`Review queue (${checks})`);
  button.type='button';button.disabled=!checks;
  button.addEventListener('click',()=>{
    resetFilters();$('scorestate').value='audit';renderList();focusPage();
  });
  controls.append(button,link(zh?'统一提示词与逐项复评':'Prompt and assessment notes','https://github.com/Infinilux/xiaoti-kuangzuo/blob/main/score-site/CALIBRATION.md','text-link'));
  box.append(controls);
}
function applyLanguage(){document.documentElement.lang=language==='zh'?'zh-Hans':'en';document.title=language==='zh'?'小题狂做 · 研究索引':'Xiaoti Kuangzuo · Research Index';for(const node of document.querySelectorAll('[data-i18n]')){const k=node.dataset.i18n;if(typeof translations[language][k]==='string')node.textContent=t(k)}for(const node of document.querySelectorAll('[data-placeholder]'))node.placeholder=t(node.dataset.placeholder);for(const node of document.querySelectorAll('[data-i18n-aria]'))node.setAttribute('aria-label',t(node.dataset.i18nAria));$('lang-zh').setAttribute('aria-pressed',String(language==='zh'));$('lang-en').setAttribute('aria-pressed',String(language==='en'));try{localStorage.setItem('xiaoti-language',language)}catch(e){}renderRubric();filtersOptions();if(data){renderOverview();renderList();}else if(loadFailed){renderError(loadFailed);}}
function renderOverview(){let c=data.coverage??{};$('stat-total').textContent=countFmt(c.entries_total);$('stat-reviewed').textContent=countFmt(c.entries_reviewed);$('stat-scored').textContent=countFmt(c.contributions_scored);$('stat-commit').replaceChildren();const commit=String(data.snapshot_commit??'');if(/^[0-9a-f]{7,64}$/i.test(commit)){$('stat-commit').append(link(commit.slice(0,10),'https://github.com/Infinilux/xiaoti-kuangzuo/commit/'+commit,''));}else $('stat-commit').textContent=commit||'—';const date=data.generated_at?new Date(data.generated_at):null;$('stat-date').textContent=date&&Number.isFinite(date.getTime())?date.toLocaleString(language==='zh'?'zh-CN':'en-US',{dateStyle:'medium',timeStyle:'short',timeZone:'Asia/Shanghai'})+' CST':String(data.generated_at??'');const note=$('coverage-note');note.replaceChildren();let key='unspecifiedCoverage';if(exists(c.entries_total)&&exists(c.entries_reviewed))key=Number(c.entries_reviewed)<Number(c.entries_total)?'partialCoverage':'completeCoverage';note.append(el('span','',t(key)));if(exists(c.exact_score_count)&&exists(c.interval_only_count))note.append(el('span','score-coverage',t('coverageBreakdown')(c.exact_score_count,c.interval_only_count,c.independent_scores)));}
function filtered(){const query=$('search').value.normalize('NFKC').toLocaleLowerCase().trim().split(/\s+/).filter(Boolean);let arr=records.filter(r=>(!$('field').value||r._field===$('field').value)&&(!$('status').value||String(r.status)===$('status').value)&&(!$('scorestate').value||String(r._state)===$('scorestate').value)&&query.every(q=>r._search.includes(q)));const by=$('sort').value||'actual';if(by==='entry')return arr.sort((a,b)=>a._i-b._i);if(by==='title')return arr.sort((a,b)=>fieldName(a,'title').localeCompare(fieldName(b,'title'),language)||a._i-b._i);const mid=range=>range.bounds?(range.bounds[0]+range.bounds[1])/2:null;const value=r=>by==='actual'?(r._total??(r._rankable&&r._range.bounds?-1:null)):by==='selection'?(r._sel??mid(r._selRange)):by==='eff'?r._eff:r._values[by];return arr.sort((a,b)=>(value(b)??-Infinity)-(value(a)??-Infinity)||a._i-b._i)}
function miniMetrics(r){const strip=el('div','metric-strip');for(const k of ['K','A','I','D','T']){const val=r._values[k];const box=el('div','mini-metric');box.append(el('span','',k),el('strong','',scoreFmt(val)));const track=el('div','mini-track'),fill=el('span');if(val!==null)fill.style.width=(val/5*100)+'%';track.append(fill);box.append(track);strip.append(box)}return strip;}
function addBlock(container,r,key,wide=false){const div=el('section','detail-block'+(wide?' wide':''));div.append(el('h3','',t(key)));const keyData=({originalQuestion:'question',proofSummary:'proof_summary'})[key]??key;const val=getField(r,keyData);if(val){div.append(el('p','',val));const alt=language==='zh'?'zh':'en';if(!exists(r[keyData+'_'+alt]))div.append(el('small','missing',language==='zh'?t('alsoOriginal'):t('onlyChinese')))}else div.append(el('p','missing',t('missing')));container.append(div)}
function priorityState(r){if(r._sel!==null)return r._sel>=priority?t('priority'):t('belowPriority');if(r._selRange.bounds){const [l,h]=r._selRange.bounds;return l>=priority?t('priority'):h<priority?t('belowPriority'):t('pendingPriority')}return '';}
function thresholdLabel(r){if(!r._rankable)return '';let outcome=r.over_threshold;if(!['yes','no','pending'].includes(outcome)){if(r._range.bounds){const [lo,hi]=r._range.bounds;outcome=lo>=priority?'yes':hi<priority?'no':'pending'}else if(r._total!==null)outcome=r._total>=priority?'yes':'no';}return outcome==='yes'?t('actualYes'):outcome==='no'?t('actualNo'):outcome==='pending'?t('actualPending'):'';}
function scoreRow(r){const grid=el('div','detail-score-row');for(const [key,v] of [['selection',r._sel],['rawA',r._values.A],['effectiveA',r._eff]]){const node=el('div');node.append(el('span','',t(key)),el('strong','',key==='selection'&&v===null&&r._selRange.text?r._selRange.text:scoreFmt(v,2)));if(key==='selection')node.append(el('small','range-text',r._sel===null&&!r._selRange.text?t('selectionUnknown'):''));grid.append(node)}return grid;}
function proofTextNode(url,body){const pre=el('pre',new URL(url).pathname.toLowerCase().endsWith('.lean')?'':'proof-document',body);pre.tabIndex=0;pre.setAttribute('role','region');pre.setAttribute('aria-label',t('manuscriptRegion'));return pre;}
function renderProof(r,target){
  const url=localProof(r.proof_local);
  if(!url)return;
  const cached=proofCache.get(url);
  const display=(...nodes)=>resizePanel(target,true,()=>target.replaceChildren(...nodes));
  if(typeof cached==='string'){display(proofTextNode(url,cached));return;}
  const loading=el('p','',t('loadingProof'));
  loading.setAttribute('role','status');
  display(loading);
  const promise=cached||fetch(url,{credentials:'same-origin'}).then(res=>{
    if(!res.ok)throw new Error(res.status);
    return res.text();
  });
  proofCache.set(url,promise);
  // 快速收起、重开或切换语言后，旧请求不能覆盖新面板。
  const current=()=>loading.isConnected&&proofOpen.has(r._key);
  promise.then(body=>{
    proofCache.set(url,body);
    if(current())display(proofTextNode(url,body));
  }).catch(()=>{
    proofCache.delete(url);
    if(!current())return;
    const error=el('p','',t('proofError'));
    error.setAttribute('role','alert');
    display(...[error,link(t('viewProof'),githubProof(r))].filter(Boolean));
  });
}
function renderDetails(r){const details=el('div','record-details');const top=el('div','detail-top');for(const item of [link(t('viewSource'),safeExternal(r.source_url)),link(t('viewProof'),githubProof(r))])if(item)top.append(item);const permalink=el('a','text-link',t('permalink')+' #');permalink.href='#'+r._key;top.append(permalink);if(exists(r.id))top.append(el('span','mono small',String(r.id)));details.append(top);if(r._audit.flags.length||r._audit.trial)details.append(reviewNote(r));details.append(scoreRow(r));const grid=el('div','detail-grid');for(const [key,wide] of [['originalQuestion',true],['assumptions',false],['result',false],['proofSummary',true],['prior',false],['verification',false]])addBlock(grid,r,key,wide);details.append(grid);const url=localProof(r.proof_local),github=githubProof(r);if(url||github){const sec=el('section','proof-section'),head=el('div','proof-head');head.append(el('h3','',t('proofText')));const target=el('div','proof-display');if(url&&new URL(url).pathname.toLowerCase().endsWith('.pdf')){head.append(link(t('openPdf'),url,'link-pill'));}else if(url){const button=el('button','solid-button',proofOpen.has(r._key)?t('hideProof'):t('loadProof'));button.type='button';button.setAttribute('aria-expanded',String(proofOpen.has(r._key)));button.addEventListener('click',()=>{if(proofOpen.has(r._key)){proofOpen.delete(r._key);resizePanel(target,false,null,()=>target.replaceChildren());button.textContent=t('loadProof');button.setAttribute('aria-expanded','false')}else{proofOpen.add(r._key);button.textContent=t('hideProof');button.setAttribute('aria-expanded','true');renderProof(r,target)}});head.append(button);if(proofOpen.has(r._key))renderProof(r,target);}else{head.append(link(t('viewProof'),github));target.append(el('p','missing',t('missing')))}sec.append(head,target);details.append(sec);}const reasons=el('section','reasons');reasons.append(el('h3','',t('reasons')));const reasonArr=Array.isArray(r['reasons_'+language])?r['reasons_'+language]:Array.isArray(r['reasons_'+(language==='zh'?'en':'zh')])?r['reasons_'+(language==='zh'?'en':'zh')]:[];rubric.forEach((k,i)=>{const rr=el('div','reason-row');rr.append(el('strong','reason-key',k.key),el('span','reason-label',language==='zh'?k.zh:k.en),el('span','reason-num',scoreFmt(r._values[k.key])),el('p',exists(reasonArr[i])?'':'missing',exists(reasonArr[i])?String(reasonArr[i]):t('missing')));reasons.append(rr)});if(r._range.text)reasons.append(el('p','small',`${t('range')}: ${r._range.text}${r._range.bounds&&r._range.bounds[0]<priority&&r._range.bounds[1]>=priority?' · '+t('pendingPriority'):''}`));if(r._total===null)reasons.append(el('p','missing',r._rankable&&r._range.bounds?t('intervalExplanation'):t('incompleteScore')));if(r._conflict)reasons.append(el('p','missing',t('scoreConflict')));details.append(reasons);if(Array.isArray(r.related_ids)&&r.related_ids.length){const top=el('div','related');top.append(el('span','small',t('related')+':'));for(const id of r.related_ids){const other=records.find(x=>x._id===String(id));if(other){const b=el('button','',String(id));b.type='button';b.addEventListener('click',()=>navigateTo(other));top.append(b);}else top.append(el('span','mono small',String(id)))}details.append(top)}return details;}
function arrow(){const svg=document.createElementNS('http://www.w3.org/2000/svg','svg');svg.setAttribute('viewBox','0 0 20 20');svg.setAttribute('aria-hidden','true');svg.classList.add('arrow');const path=document.createElementNS(svg.namespaceURI,'path');path.setAttribute('d','M10 3v14M3 10h14');path.setAttribute('fill','none');path.setAttribute('stroke','currentColor');path.setAttribute('stroke-width','1.2');svg.append(path);return svg;}
function renderRecord(r){const item=el('details','record');item.id=r._key;item.open=expanded.has(r._key);const summary=el('summary');const rank=el('span','rank-num',r._rank?String(r._rank).padStart(2,'0'):'—');const main=el('div','record-main');const copy=el('div','record-copy');const title=el('h3','record-title',fieldName(r,'title'));title.lang=exists(r['title_'+language])?(language==='zh'?'zh-Hans':'en'):(language==='zh'?'en':'zh-Hans');copy.append(title);const meta=el('div','record-meta');const titleFallback=!exists(r['title_'+language]);if(titleFallback)meta.append(el('span','',language==='zh'?t('alsoOriginal'):t('onlyChinese')));meta.append(el('span','',fieldName(r,'field')));if(getField(r,'direction'))meta.append(el('span','',getField(r,'direction')));if(exists(r.status))meta.append(el('span','status-pill',enumLabel(r.status,resultStatuses)));if(r._sel!==null||r._selRange.text){meta.append(el('span','status-pill'+(r._sel>=priority||(r._selRange.bounds&&r._selRange.bounds[0]>=priority)?' priority-pill':''),`${t('historyShort')}: ${r._sel!==null?scoreFmt(r._sel,2):r._selRange.text}`));}copy.append(meta);main.append(copy,miniMetrics(r));const score=el('div','record-score');const intervalOnly=r._total===null&&r._rankable&&!!r._range.bounds;const total=el('div','total-number'+(intervalOnly?' range-number':''),intervalOnly?r._range.text:scoreFmt(r._total,2));if(r._total!==null)total.append(el('span','denom',' /5'));score.append(total);if(intervalOnly)score.append(el('span','range-text',t('intervalOnly')));else if(r._range.text)score.append(el('span','range-text',(t('range')+' '+r._range.text)));if(thresholdLabel(r))score.append(el('span','range-text',thresholdLabel(r)));score.append(el('span','score-state',enumLabel(r._state,scoreStatuses)));
  if(r._audit.trial)score.append(el('strong','trial-score',t('trial')+' '+trialLabel(r._audit.trial)));
  ;summary.append(rank,main,score,arrow());item.append(summary);
  let panel;
  function fill(){
    if(panel)return;
    panel=el('div','record-panel');
    panel.append(renderDetails(r));
    item.append(panel);
  }
  if(item.open)fill();
  summary.addEventListener('click',event=>{
    if(event.defaultPrevented||!item.animate)return;
    if(reducedMotion.matches&&!item.classList.contains('closing'))return;
    event.preventDefault();
    const show=!item.open||item.classList.contains('closing');
    item.classList.toggle('closing',!show);
    if(show)expanded.add(r._key);else expanded.delete(r._key);
    fill();
    // 关闭时保留原生 open 到最后一帧，防止浏览器提前隐藏正文。
    resizePanel(panel,show,()=>{item.open=true},()=>{
      if(!show){
        item.open=false;
        item.classList.remove('closing');
        panel.inert=false;
      }
    });
  });
  item.addEventListener('toggle',()=>{
    if(!item.isConnected||item.classList.contains('closing'))return;
    if(item.open){expanded.add(r._key);fill()}else expanded.delete(r._key);
  });
  return item;
}
function renderList(){if(!data)return;const arr=filtered(),total=arr.length,pages=Math.max(1,Math.ceil(total/perPage));page=Math.min(page,pages);const start=(page-1)*perPage,end=Math.min(start+perPage,total);const target=$('ranking-list');target.setAttribute('aria-busy','false');target.replaceChildren();$('count-label').textContent=total?t('showing')(start+1,end,total,records.length):t('showingZero')(records.length);if(!total){const msg=el('div','state-message');msg.append(el('strong','',records.length?t('noQuery')($('search').value.trim()):t('emptyData')),el('p','',records.length?t('emptyText'):t('loadErrorText')));const clear=el('button','solid-button',t('clearFilters'));clear.type='button';clear.addEventListener('click',()=>{resetFilters();$('search').focus()});if(records.length)msg.append(clear);else {const source=link(t('repository'),'https://github.com/Infinilux/xiaoti-kuangzuo');msg.append(source)}target.append(msg)}else{const head=el('div','column-header');const mid=el('div','column-header-main');mid.append(el('span','',t('questionColumn')),el('span','col-metrics',t('dimensionsColumn')));head.append(el('span','',t('rank')),mid,el('span','col-score',t('actualColumn')),el('span'));target.append(head);const frag=document.createDocumentFragment();for(const r of arr.slice(start,end))frag.append(renderRecord(r));target.append(frag)}$('pagination').hidden=pages<=1;$('prev').disabled=page===1;$('next').disabled=page===pages;$('page-label').textContent=t('page')(page,pages);}
function resetFilters(){for(const id of ['search','field','status','scorestate'])$(id).value='';$('sort').value='actual';page=1;renderList()}
function navigateTo(r){resetFilters();const arr=filtered(),index=arr.findIndex(x=>x._key===r._key);if(index<0)return;page=Math.floor(index/perPage)+1;expanded.add(r._key);renderList();const node=$(r._key);if(node){node.querySelector('summary')?.focus({preventScroll:true});node.scrollIntoView({behavior:matchMedia('(prefers-reduced-motion: reduce)').matches?'auto':'smooth',block:'start'});history.replaceState(null,'','#'+r._key)}}
let loadFailed=null;
function renderError(error){const target=$('ranking-list');target.setAttribute('aria-busy','false');target.replaceChildren();const div=el('div','state-message');div.append(el('strong','',t('loadError')),el('p','',t('loadErrorText')));const retry=el('button','solid-button',t('retry'));retry.type='button';retry.addEventListener('click',loadData);div.append(retry);target.append(div);$('count-label').textContent=t('loadError');const note=$('coverage-note');note.replaceChildren(el('span','',t('loadErrorText')));}
async function loadData(){loadFailed=null;$('ranking-list').setAttribute('aria-busy','true');$('ranking-list').replaceChildren(el('div','state-message',t('loading')));try{const response=await fetch('score-data.json',{credentials:'same-origin',cache:'no-cache'});if(!response.ok)throw new Error('HTTP '+response.status);const parsed=await response.json();if(!parsed||!Array.isArray(parsed.records))throw new Error(t('errorData'));data=parsed;records=parsed.records.filter(r=>r&&typeof r==='object').map(normalize);rankRecords();filtersOptions();renderOverview();renderBenchmarks();renderList();const key=location.hash.slice(1);const match=records.find(r=>r._key===key);if(match)navigateTo(match);
  // The asynchronously loaded list moves the method section after initial fragment navigation.
  else if(key==='method'||key==='benchmarks'){
    requestAnimationFrame(()=>{
      if(location.hash==='#'+key)$(key).scrollIntoView({behavior:'instant',block:'start'});
      updateNav();
    });
  }
}catch(error){loadFailed=error;renderError(error);}}
$('filters').addEventListener('submit',e=>e.preventDefault());
function focusPage(){const first=document.querySelector('.record > summary');if(first)first.focus({preventScroll:true});$('ranking').scrollIntoView({behavior:'instant',block:'start'});}
for(const lang of ['zh','en']){
  $('lang-'+lang).addEventListener('click',()=>{
    if(language!==lang)changeLanguage(lang);
  });
}
$('search').addEventListener('input',()=>{page=1;renderList()});
for(const id of ['field','status','scorestate','sort']){
  $(id).addEventListener('change',()=>{page=1;renderList();reveal($('ranking-list'))});
}
$('reset').addEventListener('click',()=>{resetFilters();reveal($('ranking-list'))});
for(const [id,delta] of [['prev',-1],['next',1]]){
  $(id).addEventListener('click',()=>{
    if($(id).disabled)return;
    changeView(()=>{page=Math.max(1,page+delta);renderList();focusPage();updateNav()});
  });
}
window.addEventListener('hashchange',()=>{const m=records.find(x=>x._key===location.hash.slice(1));if(m)navigateTo(m)});applyLanguage();loadData();
const sectionLinks=[...document.querySelectorAll('.main-nav a[href^="#"]')];function updateNav(){const method=$('method'),ranking=$('ranking');const offset=parseFloat(getComputedStyle(document.documentElement).getPropertyValue('--header-offset'))||112;const active=method.getBoundingClientRect().top<=offset+24?'#method':ranking.getBoundingClientRect().top<=offset+24?'#ranking':null;for(const a of sectionLinks){if(a.getAttribute('href')===active)a.setAttribute('aria-current','location');else a.removeAttribute('aria-current');}}let navPending=false;window.addEventListener('scroll',()=>{if(!navPending){navPending=true;requestAnimationFrame(()=>{navPending=false;updateNav()})}},{passive:true});window.addEventListener('resize',updateNav);updateNav();
