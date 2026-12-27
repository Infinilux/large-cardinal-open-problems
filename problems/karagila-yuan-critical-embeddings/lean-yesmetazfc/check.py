"""Rebuild every KY module in an isolated output tree, then audit dependencies.
Run inside the package with 'lake env python check.py'. Uses only Python 3.9+.
"""
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor
from graphlib import TopologicalSorter

root = Path(__file__).resolve().parent
os.chdir(root)
files = sorted(Path('KY').rglob('*.lean')) + [Path('KY.lean'), Path('Audit.lean')]
modules = {'.'.join(p.with_suffix('').parts): p for p in files}
graph = TopologicalSorter()
for name, path in modules.items():
    src = path.read_text(encoding='utf-8-sig')
    if re.search(r'\b(?:sorry|admit|axiom|native_decide|unsafe)\b', src):
        sys.exit(f'Forbidden token in {path}')
    deps = re.findall(r'^import +(KY(?:\.\w+)*)\s*$', src, re.M)
    graph.add(name, *deps)
graph.prepare()

def build(name):
    src = modules[name]
    target = out / src.with_suffix('.olean')
    target.parent.mkdir(parents=True, exist_ok=True)
    result = subprocess.run(['lean', '--trust=0', '-DwarningAsError=true',
                             '-o', str(target), str(src)],
                            env=env, capture_output=True, encoding='utf-8')
    log = result.stdout + result.stderr
    if log:
        print(log, end='', flush=True)
    if result.returncode:
        sys.exit(f'Build failed at {src}')
    if name == 'Audit':
        allowed = {'propext', 'Classical.choice', 'Quot.sound'}
        audits = re.findall(r'depends on axioms:\s*\[([^\]]*)\]', log)
        if len(audits) + log.count('does not depend on any axioms') != src.read_text(encoding='utf-8-sig').count('#print axioms'):
            sys.exit('Check the audit output format')
        for row in audits:
            if not set(re.split(r',\s*', row.strip())) <= allowed:
                sys.exit('Unexpected axiom dependencies: ' + row)
    print('OK', name, flush=True)

with tempfile.TemporaryDirectory(prefix='ky-') as tmp:
    out = Path(tmp)
    env = dict(os.environ, LEAN_PATH=tmp + os.pathsep + os.environ.get('LEAN_PATH', ''),
               LEAN_NUM_THREADS='2')
    with ThreadPoolExecutor(max_workers=2) as pool:
        while graph.is_active():
            batch = graph.get_ready()
            list(pool.map(build, batch))
            graph.done(*batch)
print(f'Checked {len(files)} Lean files.')
