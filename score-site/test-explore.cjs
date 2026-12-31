// Run with node score-site/test-explore.cjs [path/to/score-data.json]
const assert = require('node:assert/strict');
const fs = require('node:fs');
const path = require('node:path');
const Cal = require('./web/calibration.js');
const source = path.join(__dirname, 'web/explore.js');
assert.ok(fs.existsSync(source), 'Need a subject and distribution filter for the static index');
const E = require(source);
const a = {
  subject: 'set-theory',
  difficulty: 5,
  _total: 4.2,
  _sel: null,
  _rankable: true,
  _range: { bounds: [4, 4.4] }
};
const b = {
  subject: 'set-theory',
  difficulty: 3,
  _total: null,
  _sel: 5,
  _rankable: true,
  _range: { bounds: [3, 4] }
};
const c = { subject: 'inner-models', difficulty: 3, _total: 0, _sel: 3.95, _rankable: true };
const d = { subject: 'new-topic', _total: null, _sel: null, _rankable: false, _range: { bounds: [1, 3] } };
const data = [a, b, c, d];
assert.equal(E.group(d), 'additional');
assert.equal(
  E.field({ field_zh: '计算复杂性', field_en: 'Complexity' }),
  E.field({ field_zh: '计算复杂性', field_en: 'Computational complexity' })
);
assert.equal(E.field({ field_en: 'Geology' }), 'Geology');
assert.equal(E.field({}), '');
assert.deepEqual(
  data.map(r => E.bucket(r, 'difficulty')),
  ['5', '3', '3', 'unknown']
);
assert.deepEqual(
  data.map(r => E.bucket(r, 'actual')),
  ['4', 'range', '0', 'unknown']
);
assert.deepEqual(
  data.map(r => E.bucket(r, 'selection')),
  ['unknown', '4', '3.5', 'unknown']
);
assert.equal(E.bucket({ ...b, _selRange: { bounds: [1, 3] }, _sel: null }, 'selection'), 'range');
assert.equal(E.bucket({ ...a, difficulty: 1.5 }, 'difficulty'), 'unknown');
assert.equal(E.bucket({ ...a, difficulty: 0 }, 'difficulty'), 'unknown');
assert.deepEqual(
  [0, 2.4996, 2.5, 3, 3.5, 3.9996, 4, 5].map(_total => E.bucket({ ...a, _total }, 'actual')),
  ['0', '0', '2.5', '3', '3.5', '3.5', '4', '4']
);
// Changing one filter should show the other choices, not erase the chart.
const view = E.facet(data, { subject: 'set-theory', mode: 'difficulty', band: '3' });
assert.deepEqual(view.rows, [b]);
assert.equal(view.bySubject.get('inner-models'), 1);
assert.equal(view.bySubject.get('set-theory'), 1);
assert.equal(view.bySubject.get(''), 2);
assert.equal(view.byBand.get('5'), 1);
assert.equal(view.byBand.get('3'), 1);
assert.equal(view.byBand.get(''), 2);
assert.deepEqual(E.facet(data, { mode: 'actual', band: 'range' }).rows, [b]);
assert.deepEqual(E.facet(data, { mode: 'actual', band: 'unknown' }).rows, [d]);
assert.deepEqual(E.facet([], { mode: 'difficulty', band: '3' }).rows, []);
assert.deepEqual(E.facet(data, { mode: 'selection', band: '4' }).rows, [b]);
assert.deepEqual(E.facet(data, { mode: 'difficulty', subject: 'additional' }).rows, [d]);
assert.deepEqual(E.facet(data, { mode: 'actual' }).rows, data);
const flagged = E.facet(data, { mode: 'actual', band: 'pending' });
assert.deepEqual(flagged.rows, [a]);
assert.equal(flagged.bySubject.get('set-theory'), 1);
assert.equal(flagged.byBand.get(''), 4);
assert.equal(flagged.byPriority.get('pending'), 1);
assert.equal(flagged.byPriority.get('no'), 2);
assert.equal(flagged.byPriority.get('yes') || 0, 0);
assert.deepEqual(E.facet(data, { mode: 'selection', band: 'yes' }).rows, [b]);
assert.deepEqual(E.facet(data, { mode: 'selection', band: 'no' }).rows, [c]);
assert.deepEqual(E.facet(data, { mode: 'actual', band: 'no' }).rows, [b, c]);
assert.deepEqual(E.facet(data, { mode: 'actual', band: 'no', subject: 'inner-models' }).rows, [c]);
assert.deepEqual(
  E.facet([{ ...a, _total: null, _range: { bounds: [4.2, 5] } }], { mode: 'actual', band: 'yes' }).rows.length,
  1
);
assert.deepEqual(E.sortByDifficulty(data, 'asc'), [b, c, a, d]);
assert.deepEqual(E.sortByDifficulty(data, 'desc'), [a, b, c, d]);
if (process.argv[2]) {
  const { records } = JSON.parse(fs.readFileSync(process.argv[2], 'utf8'));
  const manifest = require('../research-audits/TopicBranchManifest.json');
  for (const branch of manifest.branches)
    assert.ok(
      E.subjects.some(s => s.id === branch.branch.split('/').at(-1)),
      branch.branch
    );
  for (const row of records) {
    if (row.difficulty != null)
      assert.ok(Number.isInteger(row.difficulty) && row.difficulty >= 1 && row.difficulty <= 5, row.id);
    const total = Cal.review(row).total;
    assert.equal(total, row.total, row.id);
    if (total !== null) assert.equal(Cal.priority(total, row.score_range), row.over_threshold, row.id);
    assert.equal(
      !!row.requires_second_review,
      total !== null && total >= 4.5 - 1e-9 && row.score_status !== 'dual_review',
      row.id
    );
  }
  assert.ok(
    records.some(r => r.difficulty != null),
    'The index is missing all difficulty estimates'
  );
  console.log('Checked', records.length, 'records');
}
console.log('Explorer checks passed');
