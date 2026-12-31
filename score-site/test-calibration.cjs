const assert=require('node:assert/strict');
const C=require('./web/calibration.js');
const base={entry:'x',status:'complete',K:4,A:4,I:4,D:4,T:4,score_status:'independent'};
assert.deepEqual(C.anchors.map(a=>+a.total.toFixed(4)),[4.7,4.4,4,3.96,3.56,3.5]);
assert.equal(C.score([2,5,2,2,2]),2.2);
for(const x of [null,undefined,'4',true,NaN,-1,5.1])assert.equal(C.score([4,x,4,4,4]),null);
assert.deepEqual(C.review(base).flags,['second']);
assert.deepEqual(C.review({...base,score_status:'dual_review'}).flags,[]);
assert(C.review({...base,reasons_zh:['用户校准锚点']}).flags.includes('preset'));
assert(C.review({...base,result_zh:'A',reasons_zh:[null,null,null,'可明确追踪的结论：A；未见稿件证明另一个具名主问题时不增加下游分。']}).flags.includes('repeat'));
const m=C.compare([base,{...base,A:4.1},{...base,A:3.99},{...base,status:'prior'},{...base,status:'duplicate'},
  ...[[4,4.2],[3,4],[4,3],[1,3],[-1,4],[3,6]].map(score_range=>({...base,A:null,score_range}))],4);
assert.deepEqual([m.n,m.above,m.tied,m.intervals,m.lower,m.upper,m.entries.size],[3,1,1,3,1,2,1]);
assert.deepEqual(C.sample.get('magidor-i0-nonlimit').range,[2.8,3.38]);
assert.equal(C.review({...base,id:'set-002'}).trial,null);
console.log('Calibration checks passed');
