#!/usr/bin/env node
// Run with Node 18+ from any directory. No dependencies.
const fs=require('node:fs'), path=require('node:path'), assert=require('node:assert/strict');
const C=require('./web/calibration.js');
const input=process.argv[2];
const dir=path.join(__dirname,'ratings');
const rows=input?JSON.parse(fs.readFileSync(input,'utf8')).records:
  fs.readdirSync(dir).filter(x=>x.endsWith('.jsonl')).sort().flatMap(f=>
    fs.readFileSync(path.join(dir,f),'utf8').split(/\r?\n/).filter(x=>x.trim()).map(x=>JSON.parse(x)));
assert.equal(new Set(rows.map(r=>r.id)).size,rows.length,'Duplicate record IDs');
const assessments=rows.map(r=>{
  const a=C.review(r);
  if(r.total!=null)assert.ok(a.total!==null&&Math.abs(a.total-r.total)<1e-9,r.id);
  return {id:r.id,entry:r.entry,field:r.field_zh,...a};
});
const reach=(rs,cut)=>{const x=C.compare(rs,cut);return x.above+x.tied};
const comparisons=C.anchors.map(a=>{
  assert.ok(a.total!==null&&a.doi);
  const {entries,...counts}=C.compare(rows,a.total);
  return {id:a.id,score:a.total,...counts,uniqueEntries:entries.size,
    sensitivity:[reach(rows,a.total+0.2),reach(rows,a.total-0.2)],
    byField:Object.fromEntries([...new Set(rows.map(r=>r.field_zh))].map(f=>{
      const group=rows.filter(r=>r.field_zh===f),c=C.compare(group,a.total);
      return [f,{atLeast:c.above+c.tied,n:c.n}];
    }))};
});
const queue=assessments.filter(a=>a.flags.length);
const trials=assessments.filter(a=>a.trial).sort((a,b)=>b.total-a.total);
for(const a of trials)assert(C.anchors.some(x=>x.id===a.trial.anchor));
const fields=C.axes.map((axis,i)=>{
  const diff=trials.filter(a=>typeof a.trial.v[i]==='number').map(a=>a.trial.original[i]-a.trial.v[i]);
  return {axis,n:diff.length,meanOriginalMinusTrial:diff.length?diff.reduce((x,y)=>x+y)/diff.length:null};
});
const counts=Object.fromEntries(['second','repeat','preset','inconsistent'].map(f=>[f,queue.filter(a=>a.flags.includes(f)).length]));
console.log(JSON.stringify({comparisons,counts,fields,trials,queue:queue.map(({id,flags})=>({id,flags}))},null,2));
