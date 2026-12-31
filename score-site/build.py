#!/usr/bin/env python3
"""Build the bilingual ranking site from reviewed JSON-lines records.

No inferred score is substituted for missing evidence; source manuscripts are
copied only from tracked archive paths. The manifest is the coverage baseline.
"""
from pathlib import Path
from decimal import Decimal
from datetime import datetime, timezone
import argparse, json, hashlib, shutil, subprocess, collections, re

p=argparse.ArgumentParser();p.add_argument('--repo',default='.',type=Path);p.add_argument('--ratings',type=Path);p.add_argument('--assets',type=Path);p.add_argument('--out',type=Path,required=True);p.add_argument('--snapshot',default='2497e14ad8bf844e79f3f71795d2e874d7bb291c');a=p.parse_args()
repo=a.repo.resolve();ratings=(a.ratings or repo/'score-site'/'ratings').resolve();assets=(a.assets or repo/'score-site'/'web').resolve();out=a.out.resolve();out.mkdir(parents=True,exist_ok=True)
for f in assets.iterdir():
 if f.is_file() and f.suffix in {'.html','.css','.js','.svg','.ico'}:shutil.copyfile(f,out/f.name)
manifest=json.loads((repo/'research-audits/TopicBranchManifest.json').read_text()); entries={e:b['branch'].split('/')[-1] for b in manifest['branches'] for e in b['entries']}
try: tracked=set(subprocess.check_output(['git','-C',str(repo),'ls-files','-z']).decode().split('\0'))
except Exception:tracked=set()
records=[]; ids={}; errors=[]; duplicate_ids=[]; summary_status=collections.Counter(); scored={'complete','subquestion','scoped','conditional'}
for f in sorted(ratings.glob('*.jsonl')):
 for ln,line in enumerate(f.read_text().splitlines(),1):
  if not line.strip():continue
  try:r=json.loads(line)
  except Exception as e:errors.append(f'{f.name}:{ln}: {e}');continue
  if not isinstance(r,dict) or not r.get('entry') or not r.get('id'):errors.append(f'{f.name}:{ln}: missing entry/id');continue
  if r['id'] in ids:
   duplicate_ids.append(r['id']);continue
  ids[r['id']]=f.name
  r['subject']=entries.get(r['entry'],'additional')
  if r.get('status') is None:r['status']='uncertain'
  summary_status[r['status']]+=1
  # Only compute from explicit numeric axes, never from legacy one-dimensional values.
  v=[r.get(k) for k in ['K','A','I','D','T']]; r['total']=None;r['effective_A']=None;r['over_threshold']=None
  if r['status'] in scored and all(type(x) in (int,float) and 0<=x<=5 for x in v):
   k,raw,i,d,t=map(lambda x:Decimal(str(x)),v)
   eff=raw*min(Decimal(5),k+1)/5; total=(k+eff+i+d+t)/5
   r['effective_A']=float(eff);r['total']=float(total);r['score_exact']=str(total)
   interval=r.get('score_range')
   if isinstance(interval,list) and len(interval)==2 and all(type(x) in (int,float) for x in interval) and 0<=interval[0]<=interval[1]<=5:
    lo,hi=interval;r['over_threshold']='pending' if lo<4.2<=hi else 'yes' if lo>=4.2 else 'no'
   else:r['over_threshold']='yes' if total>=Decimal('4.20') else 'no'
   if r.get('score_status') not in {'independent','provisional','dual_review','disputed','pending','suspended'}:r['score_status']='provisional'
   # Preserve historical ratings. The displayed review state is derived in calibration.js.
   if total>=Decimal('4.00') and r['score_status']!='dual_review':r['requires_second_review']=True
   if total>=Decimal('4.50') and r['score_status']!='dual_review':r['score_status']='provisional'
  else:
   r['score_status']=r.get('score_status') or 'pending'
   interval=r.get('score_range')
   if r['status'] in scored and isinstance(interval,list) and len(interval)==2 and all(type(x) in (int,float) for x in interval) and 0<=interval[0]<=interval[1]<=5:
    lo,hi=interval;r['over_threshold']='pending' if lo<4.2<=hi else 'yes' if lo>=4.2 else 'no'
    if r['score_status'] not in {'provisional','disputed','pending','suspended'}:r['score_status']='provisional'
  # Read only repository-tracked proof files. Directory links remain links.
  proof=r.get('proof_path');r['proof_local']=None
  if isinstance(proof,str) and proof:
   proof=proof.split('#')[0].lstrip('./'); src=(repo/proof)
   try:safe=src.resolve().is_relative_to(repo)
   except Exception:safe=False
   if safe and proof in tracked and src.is_file() and src.suffix.lower() in {'.md','.lean','.txt','.tex','.pdf'} and src.stat().st_size<20_000_000:
    base=hashlib.sha256(proof.encode()).hexdigest()[:14]+'-'+re.sub(r'[^A-Za-z0-9._-]','_',src.name)
    dpth=out/'proofs'/base;dpth.parent.mkdir(exist_ok=True);shutil.copyfile(src,dpth);r['proof_local']='proofs/'+base
  records.append(r)
reviewed={r['entry'] for r in records if r['entry'] in entries};complete=[r for r in records if r['status'] in {'complete','subquestion'}]; other=[r for r in records if r['status'] in {'scoped','conditional'}];ranked=[r for r in records if r['total'] is not None]; interval_only=[r for r in records if r['total'] is None and r.get('over_threshold') is not None]; evaluated=ranked+interval_only;
records.sort(key=lambda r:(r['total'] is None,-(r['total'] or 0),r['id']))
coverage={'entries_total':len(entries),'entries_reviewed':len(reviewed),'contributions_scored':len(evaluated),'exact_score_count':len(ranked),'interval_only_count':len(interval_only),'complete_candidates':len(complete),'scope_or_conditional':len(other),'above_priority':sum(r['over_threshold']=='yes' for r in evaluated),'independent_scores':sum(r['score_status'] in ('independent','dual_review') for r in ranked),'pending_review_entries':len(entries)-len(reviewed),'statuses':dict(summary_status),'is_complete':len(reviewed)==len(entries) and not errors and not duplicate_ids}
result={'generated_at':datetime.now(timezone.utc).isoformat(timespec='seconds'),'snapshot_commit':a.snapshot,'coverage':coverage,'records':records,'validation':{'invalid_records':errors,'duplicate_ids':duplicate_ids}}
(out/'score-data.json').write_text(json.dumps(result,ensure_ascii=False,separators=(',',':')),encoding='utf-8')
(out/'.nojekyll').touch(); print(json.dumps(coverage,ensure_ascii=False)); print('Errors:',errors[:10], 'Duplicate IDs:',duplicate_ids[:10])
if errors:raise SystemExit(1)
