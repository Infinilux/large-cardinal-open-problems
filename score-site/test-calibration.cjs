const assert = require('node:assert/strict');
const C = require('./web/calibration.js');
const base = { entry: 'x', status: 'complete', K: 4, A: 4, I: 4, D: 4, T: 4, score_status: 'independent' };
const byId = id => C.anchors.find(a => a.id === id);
assert.deepEqual(
  ['ms', 'moore', 'viale', 'bu', 'ghk', 'molloy'].map(id => +byId(id).total.toFixed(4)),
  [4.7, 4.4, 4, 3.96, 3.56, 3.5]
);
assert.equal(C.score([2, 5, 2, 2, 2]), 2.2);
for (const x of [null, undefined, '4', true, NaN, -1, 5.1]) assert.equal(C.score([4, x, 4, 4, 4]), null);
const high = { ...base, K: 4.5, A: 5, I: 4.5, D: 4, T: 4.5 };
assert.deepEqual(C.review(base).flags, []);
assert.deepEqual(C.review({ ...high, T: 4.4 }).flags, []);
assert.deepEqual(C.review(high).flags, ['second']);
assert.deepEqual(C.review({ ...high, score_status: 'dual_review' }).flags, []);
assert.deepEqual(C.review({ ...base, component_ranges: { D: [0, 2] } }).flags, ['inconsistent']);
assert.deepEqual(C.review({ ...base, component_ranges: { D: [0, 4] } }).flags, []);
assert(C.review({ ...base, reasons_zh: ['用户校准锚点'] }).flags.includes('preset'));
assert(
  C.review({
    ...base,
    result_zh: 'A',
    reasons_zh: [null, null, null, '可明确追踪的结论：A；未见稿件证明另一个具名主问题时不增加下游分。']
  }).flags.includes('repeat')
);
const m = C.compare(
  [
    base,
    { ...base, A: 4.1 },
    { ...base, A: 3.99 },
    { ...base, status: 'prior' },
    { ...base, status: 'duplicate' },
    ...[
      [4, 4.2],
      [3, 4],
      [4, 3],
      [1, 3],
      [-1, 4],
      [3, 6]
    ].map(score_range => ({ ...base, A: null, score_range }))
  ],
  4
);
assert.deepEqual([m.n, m.above, m.tied, m.intervals, m.lower, m.upper, m.entries.size], [3, 1, 1, 3, 1, 2, 1]);
assert.deepEqual(C.sample.get('magidor-i0-nonlimit').range, [2.8, 3.38]);
assert.equal(C.review({ ...base, id: 'set-002' }).trial, null);
assert.equal(C.effectiveA(2.5, 3.5), 2.45);
assert.equal(C.effectiveA(2.5, 5), 3.5);
assert.equal(C.formatEffective(C.effectiveA(3.6, 4.6)), '4.232');
assert.equal(C.formatEffective(C.effectiveA(2.5, 3.5)), '2.45');
assert.equal(C.formatEffective(null), '—');
assert.equal(C.effectiveA(4.7, null), null);
assert.equal(C.score([2.2, 5, 2.3, 1.5, 1.2]).toFixed(2), '2.08');
assert.equal(C.score([3, 4.5, 2.5, 2.7, 2.8]).toFixed(2), '2.92');
assert.equal(C.score([4.2, 4.6, 4.4, 3.9, 4]).toFixed(2), '4.22');
assert.equal(C.score([4, 4.1, 4.4, 4, 4.5]), 4.2);
assert.equal(C.score([4.2, 4.6, 4.4, 3.9, 4]), 4.22);
assert.equal(C.score([2.3, 5, 0, 3, 1.5]), 2.02);
assert.equal(C.priority(4.2 - 1e-10), 'no');
assert.equal(C.review({ ...base, score_status: 'suspended' }).total, null);
assert.equal(C.priority(4.2), 'yes');
assert.equal(C.priority(4.1996), 'no');
assert.equal(C.priority(null), null);
assert.equal(C.priority(4.21, [4.1, 4.2]), 'pending');
assert.equal(C.priority(null, [4.2, 4.5]), 'yes');
assert.equal(C.priority(null, [3.9, 4.1999]), 'no');
assert.equal(C.priority(null, [4.5, 2]), null);
assert.equal(C.formatScore(4.16), '4.16');
assert.equal(C.formatScore(4.1), '4.10');
assert.equal(C.formatScore(4.3), '4.30');
assert.equal(C.formatScore(3.46), '3.5');
assert.equal(C.formatScore(4.7), '4.7');
assert.notEqual(C.formatScore(4.98), '5.0');
assert.equal(C.formatScore(null), '—');
assert.equal(new Set(C.anchors.map(x => x.id)).size, C.anchors.length);
for (const [id, score] of Object.entries({
  'alon-zheng': '2.02',
  'corsten-frankl': '2.54',
  'karagila-schlicht': '3.08',
  gkms: '4.14',
  huang: '4.24',
  cohen: '5.00'
})) {
  const theorem = byId(id);
  assert.ok(theorem, 'Missing published reference: ' + id);
  assert.equal(theorem.total.toFixed(2), score, id);
}
const evidence = require('./web/evidence.js');
assert.deepEqual(Object.keys(evidence).sort(), C.anchors.map(a => a.id).sort());
for (const a of C.anchors) {
  const notesForAxis = evidence[a.id];
  assert.match(notesForAxis.paper, /^https:\/\//);
  for (const lang of ['zh', 'en']) {
    assert.equal(notesForAxis[lang].length, 6, a.id + ' primary field and five reasons');
    assert.ok(
      notesForAxis[lang].every(s => typeof s === 'string' && s.trim()),
      a.id
    );
  }
  const path = require('node:path'),
    fs = require('node:fs');
  const notes = fs.readFileSync(path.join(__dirname, a.notes), 'utf8');
  assert.ok(notes.includes('<a name="' + a.id + '"></a>'), 'No evidence link for ' + a.id);
  assert.match(a.doi, /^10\.\d+\//);
  assert.equal(a.v.length, 5);
  assert.ok(a.whyZh && a.whyEn);
}
assert.deepEqual(
  C.examples.map(a => a.total.toFixed(2)),
  ['2.08', '2.92', '4.22', '4.70']
);
assert.equal(C.nearest(4.16).id, 'gkms');
assert.equal(C.nearest(null), null);
assert.equal(C.isClose(4.14, 4.24), false);
assert.equal(C.isClose(4.19, 4.24), true);
assert.equal(C.isClose(4.32, 4.14, [4.1, 4.46]), true);
assert.equal(C.isClose(4.32, 4.14, [4.14, 4.46]), true);
assert.equal(C.isClose(4.32, 4.14, [4.16, 4.46]), false);
assert.equal(C.isClose(4.16, 4.14, [4.16, 4.46]), true);
assert.equal(C.isClose(null, 4.14), false);
console.log('Calibration checks passed');
