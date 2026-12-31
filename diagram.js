'use strict';
// An orthographic projection of a (2,3) torus knot. A fixed SVG with one
// short reveal avoids a canvas loop while the reader is browsing the index.
(() => {
  const root = document.getElementById('knot');
  const tau = 2 * Math.PI,
    { cos, sin } = Math;
  const point = (u, r = 1) => {
    const radius = 2.18 + r * cos(3 * u);
    const x = radius * cos(2 * u),
      y = radius * sin(2 * u),
      z = r * sin(3 * u);
    return [248 + 70 * x - 10 * y, 110 + 15 * y - 43 * z - 2.5 * x];
  };
  const xy = p => p.map(n => n.toFixed(1)).join(' ');
  function path(d, cls) {
    const node = document.createElementNS(root.namespaceURI, 'path');
    node.setAttribute('d', d);
    node.setAttribute('class', cls);
    root.append(node);
    return node;
  }
  function curve(fn, n, closed = false) {
    let d = 'M' + xy(fn(0));
    for (let i = 1; i <= n; i++) d += 'L' + xy(fn(i / n));
    return d + (closed ? 'Z' : '');
  }
  // Construction lines are kept separate from the ink of the knot.
  path('M15 112H505M260 10V208M78 195L442 29', 'guides');
  path('M498 109l7 3-7 3M257 17l3-7 3 7', 'guides');
  for (const r of [90, 158]) {
    path(
      curve(t => [260 + r * cos(tau * t), 112 + r * 0.34 * sin(tau * t) - r * 0.12 * cos(tau * t)], 128, true),
      'ellipse'
    );
  }
  const wire = document.createElementNS(root.namespaceURI, 'g');
  wire.setAttribute('class', 'wire');
  root.append(wire);
  // Vary the minor radius continuously to form a ruled ribbon.
  for (let i = 0; i <= 24; i++) {
    const r = 0.42 + (0.89 * i) / 24;
    const node = path(
      curve(t => point(t * tau, r), 270, true),
      i % 12 ? 'strand' : 'strand spine'
    );
    node.setAttribute('pathLength', '1');
    node.style.setProperty('--delay', i * 11 + 'ms');
    wire.append(node);
  }
  // The cross-lines share their paint and reveal timing. Draw them together.
  let crossLines = '';
  for (let i = 0; i < 132; i++) {
    const u = (i * tau) / 132;
    crossLines += 'M' + xy(point(u, 0.42)) + 'L' + xy(point(u, 1.31));
  }
  wire.append(path(crossLines, 'rib'));
  for (const [i, r] of [
    [0.035, 1.31],
    [0.38, 0.42],
    [0.62, 1.31],
    [0.8, 1.31]
  ]) {
    const [cx, cy] = point(i * tau, r);
    const dot = document.createElementNS(root.namespaceURI, 'circle');
    for (const [k, v] of Object.entries({ cx, cy, r: 3.8, class: 'node' })) dot.setAttribute(k, v);
    root.append(dot);
  }
})();
