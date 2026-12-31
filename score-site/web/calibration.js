'use strict';
// Published results and the archive sample use the same axis order and formula.
// Single-reader estimates only. Never write them back into the source ratings.
const Calibration=(()=>{
  const axes=['K','A','I','D','T'];
  const eligible=new Set(['complete','subquestion','scoped','conditional']);
  const valid=x=>Number.isFinite(x)&&x>=0&&x<=5;
  const bounds=x=>Array.isArray(x)&&x.length===2&&x.every(valid)&&x[0]<=x[1];
  function score(v){
    if(v.length!==5||!v.every(valid))return null;
    const [k,a,i,d,t]=v;
    return (k+a*Math.min(5,k+1)/5+i+d+t)/5;
  }
  function estimate(v){
    if(v.length!==5||!v.every(x=>valid(x)||bounds(x)))throw Error('Invalid assessment');
    return [0,1].map(side=>score(v.map(x=>bounds(x)?x[side]:x)));
  }
  const anchors=[
    ['ms','Malliaris–Shelah','余终谱主定理','Cofinality spectrum theorem','10.1090/jams830',[4.7,5,4.8,4.4,4.6],
     '§9 的统一定理同时导出 𝔭 = 𝔱 和 SOP₂ 极大性。保留旧示例分，非盲评。','The §9 theorem yields both 𝔭 = 𝔱 and SOP₂ maximality. Prior example retained, not blind.'],
    ['moore','Moore','ZFC 中的 L 空间','An L space in ZFC','10.1090/S0894-0347-05-00517-5',[4.3,5,4.6,3.9,4.2],
     '定理 1.3 完整解决存在性。振荡方法还给出基数下界与负分划关系。','Thm 1.3 settles existence. Oscillations also yield a basis lower bound and a negative partition relation.'],
    ['viale','Viale','PFA 蕴含 SCH','PFA implies SCH','10.2178/jsl/1146620153',[4.3,5,4.3,3,3.4],
     '从 PFA⁺ 降至 PFA。定理 2 在额外保持条件下控制模型间的可数序列。','Weakens PFA⁺ to PFA. Thm 2 controls countable sequences between models under preservation hypotheses.'],
    ['bu','Boney–Unger','从驯顺性推出大基数','Large cardinals from tameness','10.1090/proc/13555',[4.1,4.2,4.2,3.3,4],
     '定理 4.9 与推论 4.10 的逆向刻画保留算术条件。推论 4.14 连接可达范畴。','Thm 4.9 and Cor. 4.10 retain arithmetic assumptions. Cor. 4.14 connects to accessible categories.'],
    ['ghk','Gitman–Hamkins–Karagila','KM 不证明类 Fodor 原理','KM does not prove class Fodor','10.4064/fm725-9-2020',[3.5,5,3.7,3,3.1],
     '定理 13 与推论 14 给出完整否定。另有类 club 滤子可数闭性失败。','Thm 13 and Cor. 14 settle nonprovability. The class club filter can also fail countable closure.'],
    ['molloy','Molloy','无三角形图的列表着色上界','List colouring triangle-free graphs','10.1016/j.jctb.2018.06.007',[4,4.1,3.9,2,3.5],
     '主项常数降至 1，未定最优常数。另给出禁团图已知界的新证明。','Leading constant reduced to 1 without settling optimality. Also reproves a known clique-free bound.']
  ].map(([id,author,zh,en,doi,v,whyZh,whyEn])=>({id,author,zh,en,doi,v,whyZh,whyEn,total:score(v)}));
  // The nine raw scores >= 4 on the 525a0b8 snapshot. Match original axes
  // before displaying a comparison, so a later re-rating is not silently replaced.
  const sample=new Map([
    ['boney-unger-arithmetic-tameness',[4.4,4.6,4.4,4.3,4.4],[3.9,4.4,3.9,3.4,4],'bu',
     '固定 LS 的算术限制有实质进展，弱紧致仍有基数限制。保留 AP 迁移与界的应用，不重计全局刻画。','Fixed-LS arithmetic improves, but weak compactness retains a size restriction. Credit AP and threshold transfers, excluding the prior global result.'],
    ['goldberg-rank-derived-ultrapower-range',[4.5,4.5,4.6,3.4,4.6],[3.6,4.2,3.9,3,3.3],'ghk',
     '一般逆命题有相对反例，传递集合和指定幂集仍未解。不同支撑下的迁移限于同类超积。','Relative counterexample to the general converse. Transitive sets and the specified power set remain open. Support changes stay within related ultrapowers.'],
    ['magidor-i0-nonlimit',[4.2,4.6,4.4,3.9,4],[3.5,5,3.6,[0,2.9],2.4],'viale',
     '保留完整相对一致性结论。旧评直接引用预设分。未定位独立下游应用，D 保留区间。','Full relative answer retained. The old rationale cites preset scores. No separate downstream application located, so D stays an interval.'],
    ['super-n-huge-global-gch-preservation',[4.7,4.6,4.2,3.2,4.1],[3.6,5,3.7,3,3.5],'viale',
     '两支按同一原问计。混合种子法有秩正确性推广，尚无跨方向框架的证据。','Both branches count once. Mixed seeds extend to rank correctness, without evidence of a cross-field framework.'],
    ['cn-global-superstrong-gch-preservation',[4.5,4.7,4.3,3.1,4.1],[3.5,5,3.6,3,3.4],'viale',
     '同一经典迭代的两支保持。下游计超巨大基数补充，迁移计两类提升中的秩引理。','Two preservation branches for one iteration. Count the ultrahuge supplement for D and the rank lemma across two lifts for T.'],
    ['dko-q55-quasi-strong-rank-berkeley',[4.7,4.6,4.3,3,3.9],[3.7,5,3.8,3,3.1],'ghk',
     '计精确等相容与第 4 节反射间隙，不计为证明 rank-Berkeley 自身相容。','Credit equiconsistency and §4 reflection gaps. This does not prove rank-Berkeley consistency.'],
    ['erdos598-subcompact-upper',[4.2,4,3.9,3.9,4.2],[4,3.4,3.8,3.1,3.5],'moore',
     '计相容强度上界与外部闭 Chang 应用。精确强度和另一基数情形仍未定。','Credit a consistency upper bound and a closed Chang application. Exact strength and another cardinal case remain open.'],
    ['reinhardt-arbitrarily-large-tree-prikry-lift',[4.7,4.4,3.8,3.5,3.8],[3.8,4.6,3.5,3.2,3.2],'ghk',
     '保留指定嵌入提升与 DKO 应用。已有预告限制新颖性判断，迁移限邻近保持问题。','Credit the prescribed lift and DKO use. Earlier announcements limit novelty credit. Transfers concern related preservation problems.'],
    ['set-002',[4,5,4.3,3,3.7],[3.7,5,3.8,3,3.4],'ghk',
     '原 D 理由复述结论。改据第 6 节纯核等价计 D，第 5 节固定环推广计 T。','The old D explanation repeats the conclusion. Use the pure-kernel equivalence (§6) for D and the fixed-ring extension (§5) for T.']
  ].map(([id,original,v,anchor,zh,en])=>[id,{original,v,anchor,zh,en,range:estimate(v)}]));
  function review(r){
    const raw=axes.map(k=>r[k]), total=eligible.has(r.status)?score(raw):null;
    const flags=[];
    if(total===null)return {total,flags};
    const languages=['zh','en'];
    const clean=x=>String(x??'').normalize('NFKC').replace(/\s+/g,' ').trim().toLowerCase();
    const repeated=languages.some(lang=>{
      const result=clean(r['result_'+lang]), d=clean(r['reasons_'+lang]?.[3]);
      return result && d.includes(result);
    });
    if(r.D>=3&&repeated)flags.push('repeat');
    if(languages.some(lang=>/用户校准锚点|preset score|user.calibrated anchor/i.test(String(r['reasons_'+lang]))))flags.push('preset');
    if(total>=4-1e-9&&r.score_status!=='dual_review')flags.push('second');
    const s=sample.get(r.id);
    const trial=s&&s.original.every((x,j)=>x===raw[j])?s:null;
    return {total,flags,trial};
  }
  function compare(rows,cut){
    const out={above:0,tied:0,n:0,intervals:0,lower:0,upper:0,entries:new Set()};
    for(const r of rows){
      if(!eligible.has(r.status))continue;
      const value=score(axes.map(k=>r[k]));
      if(value!==null){
        out.n++;
        if(value>cut+1e-9)out.above++;
        else if(Math.abs(value-cut)<=1e-9)out.tied++;
        if(value>=cut-1e-9)out.entries.add(r.entry);
      }else if(bounds(r.score_range)){
        out.intervals++;
        if(r.score_range[0]>=cut-1e-9)out.lower++;
        if(r.score_range[1]>=cut-1e-9)out.upper++;
      }
    }
    return out;
  }
  return {axes,anchors,sample,score,review,compare};
})();
if(typeof module!=='undefined')module.exports=Calibration;
