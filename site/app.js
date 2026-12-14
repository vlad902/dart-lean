"use strict";

// Marks for a fact proved directly in Lean (the Lean logo, a <symbol> in index.html) and one
// derived by the closure.
const LEAN = '<svg class="lean-logo" role="img" aria-label="Lean"><use href="#lean-logo"/></svg>';
const DERIVED = '<span class="derived">⟹</span>';

let D = null;
// URL: the page is the query string and view options are the fragment, e.g. `?ring/6#show=undecided`
// (row filter, back to "all" on any other page) or `?theorems#prop=84` (theorems involving one
// property). "Why?" pages // (`#why/<ring>/<cell>`, `#why/P_<n>/MP_<m>`) are fragment-only.
// Old `#/<path>?<options>` links are rewritten on load.
let SHOW = "all";     // row filter on ring/property pages
let PROP = null;      // property the theorems page is filtered to
let SUBSET = null;    // ... or subset
let DIM = null;       // ... or dimension
let PATH = "";

const FILTERS = {
  all: ["All", () => true],
  undecided: ["Undecided", cells => cells.some(c => !c)],
  direct: [LEAN, cells => cells.some(c => c && c[1])],
  "formal-only": ["Formal-only", cells => cells.some(c => isFormalOnly(c))],
};

// In-app link to `path` with parameters `extra`; the row filter is not carried over.
function href(path, extra = {}) {
  const p = extra;
  const q = new URLSearchParams();
  if (p.show && p.show !== "all") q.set("show", p.show);
  if (p.prop) q.set("prop", p.prop);
  if (p.subset) q.set("subset", p.subset);
  if (p.dim) q.set("dim", p.dim);
  const qs = q.toString();
  if (path.startsWith("why/")) return `./#${path}`;
  return `${path ? "?" + path : "./"}${qs ? "#" + qs : ""}`;
}

const esc = s => String(s).replace(/[&<>"]/g, c => ({"&": "&amp;", "<": "&lt;", ">": "&gt;", '"': "&quot;"}[c]));
const byNum = (a, b) => Number(a) - Number(b);

// The whole source file of `origin`, for "Lean definition" links.
const fileUrl = origin => `${D.meta.github}/blob/${D.meta.commit}/${D.files[origin[0]]}`;

function srcUrl(origin) {
  const [f, line] = origin;
  return `${D.meta.github}/blob/${D.meta.commit}/${D.files[f]}#L${line}`;
}

// ✓ / ✗ / ? glyph for a boolean cell (or decided/undecided for value cells).
function glyph(state) {
  if (state === true || state === 1) return '<span class="yes">✓</span>';
  if (state === false || state === 0) return '<span class="no">✗</span>';
  return '<span class="unk">?</span>';
}

// Lean icon (linked to the Lean source) for direct proofs, implication for closure-derived facts.
// `why` (a path, `why/<ring>/<cell>`) makes the implication a link to that fact's "Why?" page.
function originIcon(cell, why = null) {
  if (!cell) return "";
  if (cell[1]) return `<a class="src" href="${srcUrl(cell[1])}" target="_blank" title="${esc(D.files[cell[1][0]])}:${cell[1][1]}">${LEAN}</a>`;
  if (why) return `<a class="implication" href="${href(why)}" title="Why? (derived by the closure)">${DERIVED}</a>`;
  return `<span title="derived by the closure">${DERIVED}</span>`;
}

// Formal-only: Lean decides the cell but DaRT records nothing.
const isFormalOnly = cell => cell && !cell[2];

const ringLink = n => `<a href="${href(`ring/${n}`)}">R_${n}</a>`;
const propLink = n => `<a href="${href(`property/${n}`)}">P_${n}</a>`;
const ringName = n => `<a href="${href(`ring/${n}`)}">${esc(D.rings[n].name || "—")}</a>`;
const propName = n => `<a href="${href(`property/${n}`)}">${esc(D.props[n].name)}</a>`;

// A titled table whose rows ({cells, html}) are filtered by the current SHOW setting.
function filteredTable(title, head, rows) {
  const keep = FILTERS[SHOW][1];
  const shown = rows.filter(r => keep(r.cells));
  const count = SHOW === "all" ? "" : ` <span class="count">${shown.length} of ${rows.length} shown</span>`;
  const body = shown.length
    ? `<div class="scroll"><table>${head}${shown.map(r => r.html).join("")}</table></div>`
    : '<p class="note">No rows match the filter.</p>';
  return `<h2>${title}${count}</h2>${body}`;
}

// Bold the whole row when any of its cells is new relative to DaRT.
const rowClass = cells => cells.some(c => isFormalOnly(c)) ? ' class="new"' : "";

// Glyph and origin icon as two separate table cells.
function splitCells(cell, span = 1, why = null) {
  const cs = span > 1 ? ` colspan="${span}"` : "";
  const cls = `c${isFormalOnly(cell) ? " new" : ""}`;
  return [`<td class="${cls}"${cs}>${glyph(cell ? cell[0] : null)}</td>`,
          `<td class="${cls}"${cs}>${originIcon(cell, why)}</td>`];
}
// "View in DaRT" link line for the list pages.
const dartList = path => `<div class="links"><a href="${D.meta.dart_url}/${path}" target="_blank">View in DaRT</a></div>`;
const dartRing = n => `${D.meta.dart_url}/rings/ring/${n}/`;
const dartProp = n => `${D.meta.dart_url}/properties/property/${n}/`;

const LEGEND = `<div class="legend">✓ holds · ✗ fails · ? undecided ·
  ${LEAN} proved in Lean · ${DERIVED} derived by the closure ·
  <b>bold</b>: formalized but not recorded in DaRT</div>`;

// A subset/dimension value. Plain math (`2`, `∞`, `ℵ₀`, `(0)`, `R \\ {0}`, `{0, 1}`) and the Loewy
// length's `undefined` are shown as text; anything else is a Lean term, marked "Lean:".
const MATH_VALUE = /^[-0-9∞ℵ₀𝔠R(){}\\,^+*/ ]+$/;
function valueHtml(v) {
  if (v === "undefined" || MATH_VALUE.test(v)) return `<span class="val">${esc(v)}</span>`;
  return `<span class="leanval"><span class="tag" title="A Lean term; names in it refer to the ring's Lean file">Lean:</span> ` +
    `<code class="lean">${esc(v.replace(/\s+/g, " "))}</code></span>`;
}

// ---------------------------------------------------------------- pages

const symmetricDimension = i => D.symmetric_dimensions.includes(String(i));

// Pick the side with a direct proof when both sides describe the same value.
function dimensionSides(r, i, cells) {
  if (!r.comm && !symmetricDimension(i)) return [0, 1];
  const [left, right] = cells;
  return [right && (!left || (!left[1] && right[1])) ? 1 : 0];
}

// Undecided rows on a ring's page (same counting as the Undecided filter there).
function undecidedCounts(r) {
  const subsets = Object.keys(D.subsets).filter(i => !r.subsets[i] && !subsetNA(r, i)).length;
  let dims = 0;
  for (const i of Object.keys(D.dimensions)) {
    const cells = r.dims[i] || [];
    dims += dimensionSides(r, i, cells).filter(side => !cells[side]).length;
  }
  let props = 0;
  for (const p of Object.keys(D.props)) {
    const c = r.props[p];
    if (!c) props++;
    else if (!D.props[p].sym && !r.comm && (!c[0] || !c[1])) props++;
  }
  return {subsets, dims, props};
}

function ringsPage() {
  const plural = (k, one, many) => `${k} ${k === 1 ? one : many}`;
  const rows = Object.keys(D.rings).sort(byNum).map(n => {
    const u = undecidedCounts(D.rings[n]);
    const parts = [
      u.props && plural(u.props, "property", "properties"),
      u.dims && plural(u.dims, "dimension", "dimensions"),
      u.subsets && plural(u.subsets, "subset", "subsets"),
    ].filter(Boolean);
    const und = parts.length ? `<a href="${href(`ring/${n}`, {show: "undecided"})}">${parts.join(", ")}</a>` : "";
    return `<tr><td>${ringLink(n)}</td><td>${ringName(n)}</td><td class="und">${und}</td></tr>`;
  }).join("");
  return `<h1>Rings</h1>${dartList("rings/")}<div class="scroll"><table><tr><th>ID</th><th>Name</th><th>Undecided</th></tr>${rows}</table></div>`;
}

// `label`, explaining DaRT's commutative-only properties on hover (`side`: the popover's anchor).
const COMM_TEXT = "DaRT defines these properties only for commutative rings, so a ring that is not " +
  "commutative lacks them. Properties such as Jacobson or Euclidean domain sometimes have " +
  "noncommutative analogs; those are not what is meant here.";
const FAMILY_TEXT = "DaRT describes this ring with a free parameter (e.g. the n in Mₙ(ℚ)). It is " +
  "formalized as the whole family, and a property shown as holding or failing does so for every member.";
// `label` with `text` shown on hover (`side`: "right" anchors the popover at the label's right edge).
const hint = (label, text, side = "") =>
  `<span class="cite hint" tabindex="0">${label}<span class="pop ${side}">${text}</span></span>`;
const commHint = (label, side = "") => hint(label, COMM_TEXT, side);

function propertiesPage() {
  const rows = Object.keys(D.props).sort(byNum).map(n =>
    `<tr><td>${propLink(n)}</td><td>${propName(n)}</td><td class="c">${glyph(D.props[n].sym)}</td>` +
    `<td class="c">${n === "1" ? "–" : glyph(D.props[n].comm)}</td></tr>`).join("");
  const comm = commHint("Commutative only", "right");
  return `<h1>Properties</h1>${dartList("properties/")}<div class="scroll"><table><tr><th>ID</th><th>Name</th>` +
    `<th class='c'>Symmetric</th><th class='c'>${comm}</th></tr>${rows}</table></div>`;
}

const SIDE_WORD = {"": "", l: "left ", r: "right ", lr: "left and right ", "l|r": "left or right "};

// One hypothesis/conclusion of a theorem, in plain English.
function atomHtml([kind, n, side, neg, rhs]) {
  if (kind === "p") {
    const hl = String(n) === PROP ? ' class="hl"' : "";
    const link = `<a${hl} href="${href("theorems", {prop: n})}" title="P_${n}">${esc(D.props[n].name)}</a>`;
    return `${neg ? "not " : ""}${SIDE_WORD[side]}${link}`;
  }
  const names = kind === "s" ? D.subsets : D.dimensions;
  const sel = kind === "s" ? SUBSET : DIM;
  const name = id => {
    const hl = String(id) === sel ? ' class="hl"' : "";
    const to = href("theorems", kind === "s" ? {subset: id} : {dim: id});
    const prefix = kind === "d" && symmetricDimension(id) ? "" : SIDE_WORD[side];
    return `${prefix}<a${hl} href="${to}">${esc(names[id])}</a>`;
  };
  const value = typeof rhs === "number" ? name(rhs) : valueHtml(rhs);
  return `${name(n)} ${neg ? "≠" : "="} ${value}`;
}

// Book icon that shows the theorem's citations in a popover on hover (or tap/focus).
function citeCell(cites) {
  if (!cites.length) return "";
  const items = cites.map(([key, loc]) => {
    const p = D.pubs[key] || {};
    const link = p.doi ? ` <a href="https://doi.org/${esc(p.doi)}" target="_blank">doi:${esc(p.doi)}</a>`
               : p.url ? ` <a href="${esc(p.url)}" target="_blank">link</a>` : "";
    return `<li>${esc(p.authors)}${p.year ? ` (${p.year})` : ""}. <i>${esc(p.title)}</i>.
      ${p.venue ? esc(p.venue) + "." : ""}${link}${loc ? `<div class="loc">${esc(loc)}</div>` : ""}</li>`;
  }).join("");
  return `<span class="cite" tabindex="0">📖<div class="pop"><ul>${items}</ul></div></span>`;
}

const statement = ([, iff, hyps, concl]) =>
  hyps.map(atomHtml).join(" ∧ ") + (iff ? " ⇔ " : " ⇒ ") + concl.map(atomHtml).join(" ∧ ");

function theoremsPage() {
  // the property, subset or dimension the page is filtered to
  const [kind, sel, label] =
    PROP && D.props[PROP] ? ["p", PROP, `${propLink(PROP)}: ${esc(D.props[PROP].name)}`]
    : SUBSET && D.subsets[SUBSET] ? ["s", SUBSET, esc(D.subsets[SUBSET])]
    : DIM && D.dimensions[DIM] ? ["d", DIM, esc(D.dimensions[DIM])] : [null, null, null];
  const involves = t => t[2].concat(t[3]).some(a => a[0] === kind &&
    (String(a[1]) === sel || (kind !== "p" && typeof a[4] === "number" && String(a[4]) === sel)));
  const shown = kind ? D.theorems.filter(involves) : D.theorems;
  const rows = shown.map(t => `<tr><td><a href="${srcUrl(t[4])}" target="_blank" title="Lean source">${esc(t[0])}</a></td>
    <td class="c">${citeCell(t[5])}</td><td>${statement(t)}</td></tr>`).join("");
  const title = kind
    ? `<h1>Theorems involving ${label}
         <a class="clear" href="${href("theorems")}" title="Show all theorems">✕</a></h1>
       <p class="note">${shown.length} of ${D.theorems.length} theorems</p>`
    : `<h1>Theorems</h1>${dartList("rings/logics")}<p class="note">Click a property, subset or dimension to show only the theorems that involve it.</p>`;
  return `${title}
    <div class="scroll"><table><tr><th>ID</th><th class='c'>Cite</th><th>Statement</th></tr>${rows}</table></div>`;
}

// The home page's introduction, written statically in index.html so that crawlers and link
// previews that don't run JavaScript see it.
const INTRO = document.getElementById("main").innerHTML;

function homePage() {
  const fmt = x => x.toLocaleString("en-US");
  return `${INTRO}
    <p>This snapshot covers ${fmt(Object.keys(D.rings).length)} rings, ${fmt(Object.keys(D.props).length)} properties
    and ${fmt(D.theorems.length)} theorems.</p>
    ${provenanceTable()}
    <p class="note">(Each side of a one-sided property or dimension counts separately. Some properties, dimensions, and subsets may depend on the choice of parameter for a given family of rings. More over, some dimensions may be indepdendent of ZFC. Some of these undecided values have been informally decided to be parameter-dependent or ZFC-independent, but this has not yet made it to the formalizaton.)</p>
    <p>See the <a href="${D.meta.github}" target="_blank">source on GitHub</a>.</p>`;
}

// How many cells are proved directly in Lean, derived by the closure, or undecided: a ring's
// property (one cell for a symmetric property, one per side otherwise), subset, dimension and a
// property's metaproperty. Dimension cells are counted as on ring pages.
function provenanceTable() {
  const props = [], subs = [], dims = [], mps = [];
  let nProps = 0, nSubs = 0, nDims = 0, nMps = 0;
  for (const r of Object.values(D.rings)) {
    for (const [p, P] of Object.entries(D.props)) {
      const c = r.props[p];
      nProps += P.sym ? 1 : 2;
      if (c) P.sym ? props.push(c) : props.push(...c);
    }
    for (const i of Object.keys(D.subsets)) {
      if (r.subsets[i]) subs.push(r.subsets[i]);
      if (!subsetNA(r, i)) nSubs++;
    }
    for (const i of Object.keys(D.dimensions)) {
      const cells = r.dims[i] || [];
      for (const side of dimensionSides(r, i, cells)) {
        nDims++;
        dims.push(cells[side]);
      }
    }
  }
  for (const P of Object.values(D.props)) {
    nMps += Object.keys(D.metaprops).length;
    mps.push(...Object.values(P.mps));
  }
  const fmt = x => x.toLocaleString("en-US");
  const row = (name, cells, possible = null) => {
    const all = cells.filter(c => c), direct = all.filter(c => c[1]).length;
    return `<tr><td>${name}</td><td class="n">${fmt(direct)}</td>
      <td class="n">${fmt(all.length - direct)}</td><td class="n">${fmt(all.length)}</td>
      <td class="n">${possible === null ? "" : fmt(possible - all.length)}</td></tr>`;
  };
  const holds = cs => cs.filter(c => c && c[0] === 1), fails = cs => cs.filter(c => c && c[0] === 0);
  const split = cs => row(`&emsp;${glyph(1)} holds`, holds(cs)) + row(`&emsp;${glyph(0)} fails`, fails(cs));
  return `<table><tr><th></th><th class="n">Proved directly</th><th class="n">From the closure</th>
    <th class="n">Total</th><th class="n">Undecided</th></tr>
    ${row("Ring properties", props, nProps)}${split(props)}
    ${row("Subsets", subs, nSubs)}${row("Dimensions", dims, nDims)}
    ${row("Metaproperties", mps, nMps)}${split(mps)}
    </table>`;
}

// "Unique maximal ideal" (SUBSET_10) has no value unless the ring is local (P_23), so it is
// not applicable, rather than undecided, for rings proven not local.
const UNIQUE_MAX = "10", LOCAL = "23";
const subsetNA = (r, i) => i === UNIQUE_MAX && !r.subsets[i] && r.props[LOCAL] && r.props[LOCAL][0] === 0;

// Row for a not-applicable value; it matches no filter except All.
const naRow = (name, why) => ({cells: [], html: `<tr><td>${esc(name)}</td>
  <td class="note">n/a (${esc(why)})</td><td class="c"><span class="unk">—</span></td><td class="c"></td></tr>`});

function valueRow(name, cell, why = null) {
  return {cells: [cell], html: `<tr${isFormalOnly(cell) ? ' class="new"' : ""}><td>${esc(name)}</td>
    <td>${cell ? valueHtml(cell[0]) : ""}</td>
    <td class="c">${glyph(cell ? 1 : null)}</td>
    <td class="c">${originIcon(cell, why)}</td></tr>`};
}

// Every relation this ring takes part in, as sentences.
function ringRelations(n) {
  const rrs = Object.keys(D.rels).filter(rr => String(D.rels[rr][1]) === n || String(D.rels[rr][2]) === n)
    .sort((x, y) => Number(x.slice(3)) - Number(y.slice(3)));
  if (!rrs.length) return "";
  const rows = rrs.map(rr => `<tr><td>${rrLink(rr)}</td><td>${relationSentence(rr, {self: n})}</td></tr>`).join("");
  return `<h2>Relations</h2><div class="scroll"><table>
    <tr><th>ID</th><th>Relation</th></tr>${rows}</table></div>`;
}

function ringPage(n) {
  const r = D.rings[n];
  if (!r) return `<h1>No ring R_${esc(n)}</h1>`;
  const links = [
    r.dart ? `<a href="${dartRing(n)}" target="_blank">View in DaRT</a>` : '<span class="note">not in DaRT</span>',
    `<a href="${fileUrl(r.src)}" target="_blank">Lean definition</a>`,
  ];
  const head = "<tr><th>Name</th><th>Value</th><th class='c'>Decided?</th><th class='c'>Source</th></tr>";

  const subs = Object.keys(D.subsets).sort(byNum)
    .map(i => subsetNA(r, i) ? naRow(D.subsets[i], "not local")
      : valueRow(D.subsets[i], r.subsets[i], valueWhy(n, "s", i, false, r.subsets[i])));

  const dims = Object.keys(D.dimensions).sort(byNum).flatMap(i => {
    const cells = r.dims[i] || [];
    const sides = dimensionSides(r, i, cells);
    return sides.map(side => {
      const suffix = sides.length === 1 ? "" : side ? " (right)" : " (left)";
      return valueRow(D.dimensions[i] + suffix, cells[side], valueWhy(n, "d", i, !!side, cells[side]));
    });
  });

  const propHead = r.comm
    ? "<tr><th>ID</th><th>Property</th><th class='c'>Value</th><th class='c'>Source</th></tr>"
    : "<tr><th>ID</th><th>Property</th><th class='c'>Left</th><th class='c'>Right</th>" +
      "<th class='c'>Source (left)</th><th class='c'>Source (right)</th></tr>";
  const props = Object.keys(D.props).sort(byNum).map(p => {
    const c = r.props[p], P = D.props[p];
    let cells, data;
    if (P.sym || r.comm) {
      const cell = P.sym ? c : (c ? (c[0] || c[1]) : null);
      const side = P.sym || !c || c[0] ? 0 : 1;
      cells = splitCells(cell, r.comm ? 1 : 2, propWhy(n, p, side)).join("");
      data = [cell];
    } else {
      const [l, rt] = c || [null, null];
      const [gl, ol] = splitCells(l, 1, propWhy(n, p, 0)), [gr, or] = splitCells(rt, 1, propWhy(n, p, 1));
      cells = gl + gr + ol + or;
      data = [l, rt];
    }
    return {cells: data, html: `<tr${rowClass(data)}><td>${propLink(p)}</td><td>${propName(p)}</td>${cells}</tr>`};
  });

  return `<h1>R_${n}: ${esc(r.name || "")}</h1>
    <div class="links">${links.join("")}</div>
    <div>${r.comm ? "Commutative" : "Noncommutative"}${r.family ? ` · ${hint("parametrized family", FAMILY_TEXT)}` : ""}</div>
    ${LEGEND}
    ${ringRelations(n)}
    ${filteredTable("Subsets", head, subs)}
    ${filteredTable("Dimensions", head, dims)}
    ${filteredTable("Properties", propHead, props)}`;
}

const REL_WORDS = {
  SUBRING_OF: "a subring of", IMAGE_OF: "a homomorphic image of", MORITA_EQ_TO: "Morita equivalent to",
  POLYNOMIAL_RING_OF: "a polynomial ring over", MATRIX_RING_OF: "a matrix ring over",
  CORNER_OF: "a corner ring of", FULL_CORNER_OF: "a full corner ring of", COMPLETION_OF: "a completion of",
  LOCALIZATION_OF: "a localization of", POWER_SERIES_OF: "a power series ring over",
  RING_OF_QUOTIENTS_OF: "a ring of quotients of", CENTER_OF: "the center of",
};

const rrLink = rr => `<a class="rr" href="${srcUrl(D.rels[rr][5])}" target="_blank" title="Lean source">${esc(rr)}</a>`;

// "R_6 is a polynomial ring over R_1". Rings are linked unless `plain`; `self` is never linked.
function relationSentence(rr, {self = null, plain = false} = {}) {
  const [type, a, b, sa, sb] = D.rels[rr];
  const ring = (n, side) => (side === "member" ? "a member of " : "") +
    (plain || String(n) === String(self) ? `R_${n}` : ringLink(n));
  const every = sa === "family" || sb === "family" ? " (for every parameter)" : "";
  return `${ring(a, sa)} is ${REL_WORDS[type] || esc(type)} ${ring(b, sb)}${every}`;
}

function propertyPage(n) {
  const P = D.props[n];
  if (!P) return `<h1>No property P_${esc(n)}</h1>`;
  const links = [
    `<a href="${dartProp(n)}" target="_blank">View in DaRT</a>`,
    `<a href="${fileUrl(P.src)}" target="_blank">Lean definition</a>`,
  ];

  const mps = Object.keys(D.metaprops).sort(byNum).map(m => {
    const c = P.mps[m];
    return {cells: [c], html: `<tr${isFormalOnly(c) ? ' class="new"' : ""}><td>MP_${m}</td><td>${D.metaprops[m]}</td>
      <td class="c">${glyph(c ? c[0] : null)}</td>
      <td class="c">${originIcon(c, c && c[3] ? `why/P_${n}/MP_${m}` : null)}</td></tr>`};
  });

  const ringHead = P.sym
    ? "<tr><th>Ring</th><th>Name</th><th class='c'>Value</th><th class='c'>Source</th></tr>"
    : "<tr><th>Ring</th><th>Name</th><th class='c'>Has on the left</th><th class='c'>Has on the right</th>" +
      "<th class='c'>Source (left)</th><th class='c'>Source (right)</th></tr>";
  const rings = Object.keys(D.rings).sort(byNum).map(rn => {
    const R = D.rings[rn], c = R.props[n];
    let cells, data;
    if (P.sym) { cells = splitCells(c, 1, propWhy(rn, n, 0)).join(""); data = [c]; }
    else {
      const [l, rt] = c || [null, null];
      const [gl, ol] = splitCells(l, 1, propWhy(rn, n, 0)), [gr, or] = splitCells(rt, 1, propWhy(rn, n, 1));
      cells = gl + gr + ol + or;
      data = [l, rt];
    }
    return {cells: data, html: `<tr${rowClass(data)}><td>${ringLink(rn)}</td><td>${ringName(rn)}</td>${cells}</tr>`};
  });

  return `<h1>P_${n}: ${esc(P.name)}</h1>
    <div class="links">${links.join("")}</div>
    <div>${P.sym ? "Symmetric" : "Not symmetric"}${P.comm ? ` · ${commHint("commutative only")}` : ""}</div>
    ${LEGEND}
    ${filteredTable("Metaproperties",
      "<tr><th>ID</th><th>Metaproperty</th><th class='c'>Value</th><th class='c'>Source</th></tr>",
      mps)}
    ${filteredTable("Rings", ringHead, rings)}`;
}

// ---------------------------------------------------------------- why (closure provenance)

// Meta-property moving properties along each kind of relation link.
const KIND_MP = {morita: 1, matrix: 2, subring: 3, image: 4, corner: 7, full_corner: 8,
  localization: 9, center: 10, polynomial: 12, completion: 13, power_series: 14};

let WHY = {}, PROP_ATOM = null, THM = null;

// The ring's decided facts: key atom*2+right -> [value, step].
function whyMap(ring) {
  if (!WHY[ring]) {
    const m = new Map(), a = D.prov.why[ring] || [];
    for (let i = 0; i < a.length; i += 3) m.set(a[i], [a[i + 1], a[i + 2]]);
    WHY[ring] = m;
  }
  return WHY[ring];
}

const propAtom = p => {
  if (!PROP_ATOM) {
    PROP_ATOM = {};
    D.prov.atoms.forEach((a, i) => { if (typeof a === "number") PROP_ATOM[a] = i; });
  }
  return PROP_ATOM[p];
};

// Path of a property cell's "Why?" page: `why/6/P_84/left` (no side for a symmetric property).
function propWhy(ring, p, right) {
  if (propAtom(Number(p)) === undefined) return null;
  return `why/${ring}/P_${p}${D.props[p].sym ? "" : right ? "/right" : "/left"}`;
}

// Atom `a` at `ring`: from `D.prov.atoms.length` on, the ring's own local value statements.
function atomAt(ring, a) {
  const N = D.prov.atoms.length;
  return a < N ? D.prov.atoms[a] : ((D.prov.local || {})[ring] || [])[a - N];
}

// What a subset/dimension atom says on side `right`: kind, DaRT id, whether about Rᵒᵖ.
function valueInfo(atom, right) {
  const op = !!atom.op || right === 1;
  if (atom.k === "d") return {k: "d", id: atom.ids[0], op};
  const base = atom.base ?? atom.ids[0];
  if (atom.op) return {k: "s", id: right ? null : atom.ids[0], op, base};
  return {k: "s", id: atom.ids[right], op, base};
}

// The fact [atom, right] stating that subset/dimension `id` (on side `right`, for a dimension)
// of `ring` has value `value`, if the closure records it.
function valueAtom(ring, k, id, right, value) {
  const m = whyMap(ring), n = D.prov.atoms.length + ((D.prov.local || {})[ring] || []).length;
  for (let a = 0; a < n; a++) {
    const atom = atomAt(ring, a);
    if (typeof atom === "number" || atom.k !== k || atom.eq || atom.v !== value) continue;
    for (const rt of [0, 1]) {
      const info = valueInfo(atom, rt);
      if (String(info.id) === String(id) && (k === "s" || info.op === right) &&
          (m.get(a * 2 + rt) || [])[0] === 1) return [a, rt];
    }
  }
  return null;
}

// Path of a derived subset/dimension cell's "Why?" page: `why/6/S_5`, `why/6/D_4/left`.
function valueWhy(ring, k, id, right, cell) {
  if (!cell || cell[1] || !valueAtom(ring, k, id, right, cell[0])) return null;
  return k === "s" ? `why/${ring}/S_${id}` : `why/${ring}/D_${id}/${right ? "right" : "left"}`;
}

// The statement of a fact, without its truth value.
function factText(ring, a, right) {
  const atom = atomAt(ring, a);
  if (typeof atom === "number") {
    const P = D.props[atom];
    const side = P.sym ? "" : right ? "right " : "left ";
    return `${ringLink(ring)} is ${side}<a href="${href(`property/${atom}`)}">${esc(P.name)}</a>`;
  }
  const info = valueInfo(atom, right);
  const name = (inf) => inf.k === "s"
    ? (inf.id != null ? esc(D.subsets[inf.id]) : `${esc(D.subsets[inf.base])} of Rᵒᵖ`)
    : `${symmetricDimension(inf.id) ? "" : inf.op ? "right " : "left "}${esc(D.dimensions[inf.id])}`;
  const rhs = typeof atom.v === "object"
    ? name({k: atom.v.head[0], id: Number(atom.v.head.slice(1)), op: info.op, base: Number(atom.v.head.slice(1))})
    : valueHtml(atom.v);
  return `${ringLink(ring)}: ${name(info)} = ${rhs}`;
}

// The Lean-proof source of an input fact, if it is a stated cell.
function inputSource(ring, a, right) {
  const atom = atomAt(ring, a), r = D.rings[ring];
  if (typeof atom === "number") {
    const c = r.props[atom];
    const cell = !c ? null : D.props[atom].sym ? c : c[right];
    if (cell && cell[1]) return originIcon(cell);
  } else if (!atom.eq) {
    const info = valueInfo(atom, right);
    const cell = info.k === "s" ? r.subsets[info.id] : (r.dims[info.id] || [])[info.op ? 1 : 0];
    // a local statement's value may print differently from the cell's (`↑m` for the ideal `m`)
    if (cell && cell[1] && (cell[0] === atom.v || a >= D.prov.atoms.length)) return originIcon(cell);
  }
  return '<span class="note" title="a fact given to the closure without a tagged declaration for this cell">input</span>';
}

// One premise or conclusion: truth glyph, statement, and how it was decided.
function factLine(ring, a, right) {
  const [v, step] = whyMap(ring).get(a * 2 + right) || [null, null];
  const how = step === -1 ? inputSource(ring, a, right)
    : step === null ? "" : `<a class="expand" href="#" data-why="${ring},${a},${right}" title="Why?">${DERIVED} ▸</a>`;
  return `${glyph(v)} ${factText(ring, a, right)} ${how}`;
}

// Left/right subset pairs (e.g. left and right singular ideal), from the closure's atoms.
let SUBSET_PAIR = null;
function subsetPair(id) {
  if (!SUBSET_PAIR) {
    SUBSET_PAIR = {};
    for (const x of D.prov.atoms)
      if (typeof x !== "number" && x.k === "s" && !x.op && x.ids[1] != null) {
        SUBSET_PAIR[x.ids[0]] = x.ids[1]; SUBSET_PAIR[x.ids[1]] = x.ids[0];
      }
  }
  return SUBSET_PAIR[id] ?? id;
}

// Whether the closure step `lits` uses theorem `t` in its mirror image (every left and right
// swapped): the one-sided hypotheses/conclusions of the mirrored statement match the step's
// literals strictly better than those of `t` as stated.
function isMirrored(t, lits) {
  const keys = new Set(lits.map(([la, lr]) => {
    const x = D.prov.atoms[la];
    if (typeof x === "number") return `p${x}:${lr}`;
    if (x.k === "d") return `d${x.ids[0]}:${valueInfo(x, lr).op ? 1 : 0}`;
    return x.op ? "" : `s${x.ids[lr]}`;
  }));
  const score = u => u[2].concat(u[3]).filter(([k, n, s]) =>
    k === "s" ? subsetPair(n) !== n && keys.has(`s${n}`)
      : (s === "l" || s === "r") && keys.has(`${k}${n}:${s === "r" ? 1 : 0}`)).length;
  return score(mirrorTheorem(t)) > score(t);
}

// Theorem `t` with left and right swapped.
const MIRROR_SIDE = {l: "r", r: "l"};
function mirrorTheorem(t) {
  const flip = ([k, n, s, neg, rhs]) => k === "s"
    ? [k, subsetPair(n), s, neg, typeof rhs === "number" ? subsetPair(rhs) : rhs]
    : [k, n, MIRROR_SIDE[s] ?? s, neg, rhs];
  return [t[0], t[1], t[2].map(flip), t[3].map(flip), ...t.slice(4)];
}

// A ring's copy of one of its own values (`local.R_<n>`): along an equation between two
// subsets/dimensions, from R to Rᵒᵖ, or between the left and right value of a dimension.
function localRuleText(ring, lits) {
  const atoms = lits.map(([a]) => atomAt(ring, a));
  if (atoms.some(x => typeof x === "object" && x.eq)) return ruleText("copy");
  if (atoms.some(x => typeof x === "number")) return ruleText("valAnti");
  if (atoms.every(x => x.k === "s"))
    return "the subset of Rᵒᵖ is the image of the same subset of R under the bijection R → Rᵒᵖ";
  return ruleText("valSymm");
}

// The rule behind a closure step; `lits` (the step's literals) tells a theorem's mirror image apart.
function ruleText(name, lits) {
  const T = name.match(/^T_\d+(?:_\d+)?$/);
  if (T) {
    if (!THM) { THM = {}; for (const t of D.theorems) THM[t[0]] = t; }
    const t = THM[name];
    if (!t) return `by ${esc(name)}`;
    const link = `<a href="${srcUrl(t[4])}" target="_blank">${esc(name)}</a>`;
    return lits && isMirrored(t, lits)
      ? `by ${link} (<span title="the theorem as stated, with left and right swapped">mirrored</span>): ${statement(mirrorTheorem(t))}`
      : `by ${link}: ${statement(t)}`;
  }
  const [kind, arg] = name.split(".");
  if (kind === "symm") return `${propLink(arg.slice(2))} is symmetric: its left and right versions agree`;
  if (kind === "anti") return `on an anti-automorphic ring (${propLink(162)}), ${propLink(arg.slice(2))} holds on the left iff on the right`;
  if (kind === "comm") return `DaRT defines ${propLink(arg.slice(2))} only for commutative rings, so a ring that is not commutative lacks it`;
  if (kind.startsWith("excl")) return "two different values of the same subset/dimension exclude each other";
  if (kind === "local") return localRuleText(Number(arg.slice(2)), lits);
  if (kind.startsWith("copy")) return "equal subsets/dimensions have the same value";
  if (kind.startsWith("valSymm")) return "this subset/dimension is the same on both sides";
  if (kind.startsWith("valAnti")) return `on an anti-automorphic ring (${propLink(162)}), left and right values agree`;
  return esc(name);
}

// Schema step `step` deciding (ring, a, right) as `v`: the rule's text and the premises' lines.
// A copy along an equation (`X = Y`, `X = v` ⟹ `Y = v`) whose equation a rule derives shows that
// rule in its place: "by T_n: …", T_n's premises, then `X = v`. A copy that refutes an equation
// (`X = v`, `Y ≠ v` ⟹ `X ≠ Y`) says so.
function schemaStep(ring, a, right, v, step) {
  const lits = D.prov.schemas[step].map(x => [x >> 2, (x >> 1) & 1, x & 1]);
  const rule = D.prov.rules[D.prov.schemaRule[step]], copy = /^(copy|local)[._]/.test(rule);
  const seen = new Set(), premises = [];
  let eq = null;
  for (const [la, lr, pos] of lits) {
    const key = la * 2 + lr;
    if ((la === a && lr === right && pos === v) || seen.has(key)) continue;
    seen.add(key);
    const x = atomAt(ring, la);
    if (copy && typeof x === "object" && x.eq) eq = [la, lr];
    else premises.push(factLine(ring, la, lr));
  }
  const [ev, estep] = eq ? whyMap(ring).get(eq[0] * 2 + eq[1]) || [] : [];
  if (eq && ev === 1 && estep >= 0) {
    const e = schemaStep(ring, eq[0], eq[1], ev, estep);
    return {rule: e.rule, premises: e.premises.concat(premises)};
  }
  if (eq) premises.unshift(factLine(ring, eq[0], eq[1]));
  const concl = atomAt(ring, a);
  return {rule: copy && typeof concl === "object" && concl.eq
    ? "the two sides have different values, so they are not equal" : ruleText(rule, lits), premises};
}

// Why the fact (ring, atom, right) was decided: the step and the facts it used.
function explain(ring, a, right) {
  const [v, step] = whyMap(ring).get(a * 2 + right) || [null, null];
  if (step === null) return '<p class="note">Not decided.</p>';
  if (step === -1) return `<p>Input fact ${inputSource(ring, a, right)}</p>`;
  if (step >= 0) {
    const {rule, premises} = schemaStep(ring, a, right, v, step);
    return `<p>${rule}</p>` + (premises.length ? `<ul>${premises.map(l => `<li>${l}</li>`).join("")}</ul>` : "");
  }
  const [src, , kind, val, j] = D.prov.links[-2 - step];
  const rr = D.prov.relations[j];
  const p = D.prov.atoms[a], mp = KIND_MP[kind];
  const mpCell = typeof p === "number" ? D.props[p].mps[mp] : null;
  const rel = D.rels[rr] ? `${rrLink(rr)}: ${relationSentence(rr, {plain: true})}` : esc(rr);
  return `<p>moved along a ring relation, because ${propLink(p)} ${esc(D.metaprops[mp] || "MP_" + mp)} (MP_${mp}):
    ${rel}</p><ul><li>${factLine(src, a, right)}</li>
    <li>${glyph(mpCell ? mpCell[0] : null)} ${propLink(p)}: ${esc(D.metaprops[mp] || "")} ${originIcon(mpCell)}</li></ul>`;
}

function renderMath(el) {
  if (window.renderMathInElement)
    renderMathInElement(el, {delimiters: [
      {left: "$$", right: "$$", display: true}, {left: "$", right: "$", display: false},
      {left: "\\(", right: "\\)", display: false}], throwOnError: false});
}

// The "Why?" page of one cell: `cell` is P_<n>, S_<n> or D_<n>, `side` "left"/"right".
function whyPage(ring, cell, side) {
  const r = D.rings[ring];
  const m = (cell || "").match(/^([PSD])_(\d+)$/);
  if (!r || !m) return "<h1>Why?</h1><p class=\"note\">Unknown cell.</p>";
  const right = side === "right" ? 1 : 0;
  let fact = null;
  if (m[1] === "P") {
    const a = propAtom(Number(m[2]));
    if (a !== undefined) fact = [a, D.props[m[2]] && D.props[m[2]].sym ? 0 : right];
  } else if (m[1] === "S") {
    const c = r.subsets[m[2]];
    if (c) fact = valueAtom(Number(ring), "s", m[2], false, c[0]);
  } else {
    const c = (r.dims[m[2]] || [])[right];
    if (c) fact = valueAtom(Number(ring), "d", m[2], !!right, c[0]);
  }
  const back = `<div class="links"><a href="${href(`ring/${ring}`)}">Back to R_${ring}</a></div>`;
  if (!fact || !whyMap(Number(ring)).has(fact[0] * 2 + fact[1]))
    return `<h1>Why?</h1>${back}<p class="note">The closure does not decide this cell.</p>`;
  const [a, rt] = fact;
  return `<h1>Why?</h1>${back}
    <p class="fact">${factLine(Number(ring), a, rt).replace(/<a class="expand"[^]*?<\/a>/, "")}</p>
    <div class="whytree">${explain(Number(ring), a, rt)}</div>
    <p class="note">${DERIVED} ▸ expands a fact the closure derived; ${LEAN} links to a direct Lean proof.</p>`;
}

// A property's meta-property cell as a line: truth glyph, statement, and how it was decided.
function mpLine(p, m) {
  const c = D.props[p].mps[m];
  const how = !c ? "" : c[1] ? originIcon(c)
    : c[3] ? `<a class="implication" href="${href(`why/P_${p}/MP_${m}`)}" title="Why?">${DERIVED}</a>` : "";
  return `${glyph(c ? c[0] : null)} ${propLink(p)} ${esc(D.props[p].name)}: ${esc(D.metaprops[m] || "MP_" + m)} (MP_${m}) ${how}`;
}

// The "Why?" page of a meta-property cell (`#why/P_<n>/MP_<m>`): the closure refutes a
// meta-property by a ring relation it would move the property along, or because it implies
// another meta-property that fails; it derives one that holds from other meta-properties of the
// same property that imply it.
function mpWhyPage(p, mpId) {
  const P = D.props[p], m = (mpId || "").replace(/^MP_/, "");
  if (!P || !D.metaprops[m]) return "<h1>Why?</h1><p class=\"note\">Unknown cell.</p>";
  const c = P.mps[m];
  const back = `<div class="links"><a href="${href(`property/${p}`)}">Back to P_${p}</a></div>`;
  const head = `<h1>Why?</h1>${back}<p class="fact">${mpLine(p, m).replace(/<a class="implication"[^]*?<\/a>/, "")}</p>`;
  if (!c) return `${head}<p class="note">Not decided.</p>`;
  if (c[1]) return `${head}<p>Proved in Lean ${originIcon(c)}</p>`;
  const x = c[3];
  if (!x) return `${head}<p class="note">No explanation recorded.</p>`;
  if (x.via) return `${head}<div class="whytree"><p>it would imply another meta-property, which fails:</p>
    <ul><li>${mpLine(p, x.via)}</li></ul></div>`;
  if (x.implied) return `${head}<div class="whytree"><p>by <code>${esc(x.lemma)}</code>:
    ${x.implied.map(k => `MP_${k}`).join(" ∧ ")} ⟹ MP_${m}</p>
    <ul>${x.implied.map(k => `<li>${mpLine(p, k)}</li>`).join("")}</ul></div>
    <p class="note">${DERIVED} links to why a derived meta-property holds; ${LEAN} links to a direct Lean proof.</p>`;
  const a = propAtom(Number(p)), rt = !P.sym && x.side === "right" ? 1 : 0;
  const rel = D.rels[x.rel] ? `${rrLink(x.rel)}: ${relationSentence(x.rel, {plain: true})}` : esc(x.rel);
  return `${head}<div class="whytree"><p>the property would move along ${rel}, but:</p>
    <ul><li>${factLine(Number(x.has), a, rt)}</li><li>${factLine(Number(x.lacks), a, rt)}</li></ul></div>
    <p class="note">${DERIVED} ▸ expands a fact the closure derived; ${LEAN} links to a direct Lean proof.</p>`;
}

// Expand/collapse a derived premise in place on a "Why?" page.
document.addEventListener("click", e => {
  const t = e.target.closest("a.expand");
  if (!t) return;
  e.preventDefault();
  const [ring, a, right] = t.dataset.why.split(",").map(Number);
  const li = t.closest("li");
  const open = li.querySelector(":scope > .sub");
  if (open) { open.remove(); t.innerHTML = `${DERIVED} ▸`; return; }
  const sub = document.createElement("div");
  sub.className = "sub";
  sub.innerHTML = explain(ring, a, right);
  li.appendChild(sub);
  t.innerHTML = `${DERIVED} ▾`;
  renderMath(sub);
});

// ---------------------------------------------------------------- routing

let lastKey = null;

// Top-bar controls: the row filter on ring/property pages, the format toggle on theorems.
function controls(page) {
  const opts = (table, param, current) => Object.entries(table).map(([k, v]) =>
    `<a class="${k === current ? "on" : ""}" href="${href(PATH, {[param]: k})}">${Array.isArray(v) ? v[0] : v}</a>`).join("");
  if (page === "ring" || page === "property") return opts(FILTERS, "show", SHOW);
  return "";
}

// A name for a page title or description (DaRT names contain LaTeX): blackboard bold becomes
// Unicode; any other LaTeX command or group, which a title can't render faithfully, omits the name.
const BB = {Z: "ℤ", Q: "ℚ", R: "ℝ", C: "ℂ", N: "ℕ", F: "𝔽", H: "ℍ"};
function plainName(s) {
  const t = (s || "").replace(/\$/g, "").replace(/\\(?:mathbb|Bbb) ?([A-Z])/g, (m, c) => BB[c] || m);
  return /[\\{}]/.test(t) ? "" : t;
}

const DEFAULT_DESC = document.querySelector('meta[name="description"]').content;

// Title and description of the page at `path`.
function pageMeta(page, id) {
  const r = page === "ring" && D.rings[id], p = page === "property" && D.props[id];
  if (r) {
    const name = plainName(r.name);
    return [`R_${id}${name ? ": " + name : ""}`,
      `Which ring properties R_${id}${name ? ` (${name})` : ""} has, formalized in Lean 4 from the Database of Ring Theory (DaRT).`];
  }
  if (p) {
    const name = plainName(p.name);
    return [`P_${id}${name ? ": " + name : ""}`,
      `Which rings have property P_${id}${name ? ` (${name})` : ""}, and its metaproperties, formalized in Lean 4 from the Database of Ring Theory (DaRT).`];
  }
  const t = {rings: "Rings", properties: "Ring properties", theorems: "Theorems", why: "Why?"}[page];
  return [t, DEFAULT_DESC];
}

function route() {
  // Rewrite an old `#/<path>?<options>` link.
  if (location.hash.startsWith("#/")) {
    const [p, o] = location.hash.slice(2).split("?");
    history.replaceState(null, "", href(p, Object.fromEntries(new URLSearchParams(o || ""))));
  }
  const hash = decodeURIComponent(location.hash.slice(1));
  const isWhy = hash.startsWith("why/");
  const path = isWhy ? hash : decodeURIComponent(location.search.slice(1).split("&")[0]);
  const q = new URLSearchParams(isWhy ? "" : hash);
  SHOW = q.get("show") in FILTERS ? q.get("show") : "all";
  PROP = q.get("prop");
  SUBSET = q.get("subset");
  DIM = q.get("dim");
  PATH = path;
  const [page, id, cell, side] = path.split("/");
  const html = {
    rings: ringsPage, properties: propertiesPage, theorems: theoremsPage,
    ring: () => ringPage(id), property: () => propertyPage(id),
    why: () => /^P_\d+$/.test(id) ? mpWhyPage(id.slice(2), cell) : whyPage(id, cell, side),
  }[page] || homePage;
  const main = document.getElementById("main");
  main.innerHTML = html();
  document.documentElement.classList.remove("pending");
  const [title, desc] = pageMeta(page, id);
  document.title = title ? `${title} · dart-lean` : "dart-lean: a Lean formalization of the Database of Ring Theory";
  document.querySelector('meta[name="description"]').content = desc;
  const tab = {ring: "rings", property: "properties", why: "rings"}[page] || page;
  document.querySelectorAll("nav a[data-tab]").forEach(a => {
    a.classList.toggle("active", a.dataset.tab === tab);
    a.href = href(a.dataset.tab);
  });
  document.querySelector("nav .brand").href = href("");
  const ctl = document.getElementById("controls");
  ctl.innerHTML = controls(page);
  ctl.hidden = !ctl.innerHTML;
  if (window.renderMathInElement)
    renderMathInElement(main, {delimiters: [
      {left: "$$", right: "$$", display: true}, {left: "$", right: "$", display: false},
      {left: "\\(", right: "\\)", display: false}], throwOnError: false});
  // Keep the scroll position when only a view preference changes.
  const key = path + "?" + [PROP, SUBSET, DIM].join(",");
  if (key !== lastKey) window.scrollTo(0, 0);
  lastKey = key;
}

fetch("data.json", {cache: "no-cache"}).then(r => r.json()).then(d => {
  D = d;
  const short = D.meta.commit.slice(0, 8);
  document.getElementById("footer").innerHTML =
    `Generated on ${D.meta.date.slice(0, 10)} · dart-lean commit <a href="${D.meta.github}/tree/${D.meta.commit}" target="_blank">${short}</a>` +
    ` · dart_data commit <a href="https://github.com/rschwiebert/dart_data/tree/${D.meta.dart_data_commit}" target="_blank">${D.meta.dart_data_commit.slice(0, 8)}</a>`;
  // In-app links change the URL without reloading (and re-fetching data.json).
  document.addEventListener("click", e => {
    if (e.defaultPrevented || e.button !== 0 || e.metaKey || e.ctrlKey || e.shiftKey || e.altKey) return;
    const a = e.target.closest("a[href]");
    if (!a || a.target || a.origin !== location.origin || a.pathname !== location.pathname) return;
    e.preventDefault();
    if (a.href !== location.href) history.pushState(null, "", a.href);
    route();
  });
  // Back/forward, and fragment edits in the address bar.
  window.addEventListener("popstate", route);
  route();
});
