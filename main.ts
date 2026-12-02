// Nonogram solver for make.fun bounty nonogram-solver-01-run-20261202.
//
// Approach (written from scratch for this entry):
//  * Exact line solving by dynamic programming: for every row/column we
//    compute, with a forward and a backward DP over the block clues, which
//    cells can be filled and which can be empty in *some* completion
//    consistent with the cells already known. Cells forced one way in all
//    completions are fixed. Lines are re-solved only when a cell in them
//    changes (dirty queue), iterated to a fixpoint. Prefix sums make every
//    block-fit test O(1), so a line solve is O(n * blocks). The solver
//    reads cells straight out of the grid (offset + stride), with no
//    per-line copies.
//  * Probing: when line solving stalls, each undecided cell is tried both
//    ways; a value that contradicts (within a capped propagation) fixes the
//    cell the other way. At the root every undecided cell is probed in
//    rounds until no more fixes appear; deeper in the search only the
//    most-constrained line's cells are probed. Probing is what cracks
//    puzzles that line solving alone cannot finish.
//  * Search branches on whole lines: for every undecided line we count its
//    consistent placements with a capped counting DP (cheap), pick the line
//    with the fewest placements, enumerate them, and branch over them one
//    by one. When no line has few enough placements, we fall back to
//    branching on one cell of the most-constrained line, filled first,
//    then empty. Propagation after a branch is incremental — only the
//    changed line's row/column start dirty, since the parent state is
//    already at a fixpoint.
//  * Fully deterministic: fixed branching order, no randomness, no clock.
//    Search is bounded by deterministic node/probe budgets per puzzle, so
//    two runs write byte-identical output. Every puzzle always gets a
//    valid format solution.txt, even if the search budget runs out.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const UNKNOWN = 0;
const FILLED = 1;
const EMPTY = 2;

// Deterministic work budgets per puzzle (node = one search branch,
// probe = one tried cell value, work = one line solve). Scaled by puzzle
// area. The work budget is the real wall-clock guard: every propagate
// call, in every trial and branch, draws from the same pool, so a puzzle
// can never run away no matter how big its search tree is.
const BASE_NODES = 2000;
const BASE_PROBES = 60000;
const BASE_WORK = 150000;
// Only branch over a whole line's placements when there are at most this
// many of them (counted by a capped DP before enumerating).
const PLACEMENT_CAP = 1024;
// Maximum line solves inside one probe trial (keeps trials cheap and the
// total work bounded; a trial that hits the cap is treated as consistent).
// Measured: cap 120 finds essentially every contradiction uncapped trials
// find on the practice set (cap 40 misses most of them), at the same speed.
const TRIAL_SOLVE_CAP = 120;
// Maximum full-probing rounds at the root of a puzzle.
const ROOT_PROBE_ROUNDS = 15;

const PROP_OK = 0;
const PROP_CONTRA = 1;
const PROP_CAPPED = 2;

type Clues = number[];

// Reusable scratch buffers for the DP line solver, sized for the largest
// line of the puzzle. Reusing them (instead of allocating per line solve)
// is the main speed lever: a big puzzle runs hundreds of thousands of
// line solves, and allocation/GC would dominate. One scratch object is
// shared across clones (use is strictly sequential, never re-entrant).
type Scratch = {
  dp: Uint8Array;
  suf: Uint8Array;
  ePref: Int32Array;
  cover: Int32Array;
  forced: Int8Array;
  cdp: Uint32Array;
};
function makeScratch(maxN: number, maxM: number): Scratch {
  return {
    dp: new Uint8Array((maxN + 1) * (maxM + 1)),
    suf: new Uint8Array((maxN + 2) * (maxM + 1)),
    ePref: new Int32Array(maxN + 1),
    cover: new Int32Array(maxN + 1),
    forced: new Int8Array(maxN),
    cdp: new Uint32Array((maxN + 1) * (maxM + 1)),
  };
}

// Solve one line: cells are grid[off + j*stride], j in 0..n-1.
// Returns { forced, ok }: forced[j] is 0 (not forced), 1 (filled), 2 (empty).
function solveLine(grid: Uint8Array, off: number, stride: number, n: number, clues: Clues, scr: Scratch): { forced: Int8Array; ok: boolean } {
  const forced = scr.forced;
  forced.fill(0, 0, n);
  const m = clues.length;
  const s = m + 1;
  // Prefix sums of "cell is forced empty", so a block-fit test is O(1).
  const ePref = scr.ePref;
  for (let i = 0; i < n; i++) ePref[i + 1] = ePref[i] + (grid[off + i * stride] === EMPTY ? 1 : 0);
  const cell = (j: number): number => grid[off + j * stride]!;

  // dp[i*s+k]: first i cells can be arranged using the first k blocks.
  // The scratch buffers are reused across calls, so zero the region used.
  const dp = scr.dp;
  dp.fill(0, 0, (n + 1) * s);
  dp[0] = 1;
  for (let i = 1; i <= n; i++) {
    dp[i * s] = dp[(i - 1) * s] && cell(i - 1) !== FILLED ? 1 : 0;
    for (let k = 1; k <= m; k++) {
      let v = 0;
      // cell i-1 empty
      if (cell(i - 1) !== FILLED && dp[(i - 1) * s + k]) v = 1;
      // block k-1 ends at i-1
      if (!v) {
        const L = clues[k - 1]!;
        if (i >= L && ePref[i] - ePref[i - L] === 0) {
          // Prefix before the block's separator cell: length i-L-1; when
          // the block starts at 0 there is no separator and no prior block.
          const prev = i - L - 1;
          const prevOk = prev < 0 ? k - 1 === 0 : dp[prev * s + (k - 1)] === 1;
          if ((i - L === 0 || cell(i - L - 1) !== FILLED) && prevOk) v = 1;
        }
      }
      dp[i * s + k] = v;
    }
  }
  if (!dp[n * s + m]) return { forced, ok: false };

  // suf[i*s+k]: cells i..n-1 can be arranged using blocks k..m-1.
  const suf = scr.suf;
  suf.fill(0, 0, (n + 2) * s);
  suf[n * s + m] = 1;
  for (let i = n - 1; i >= 0; i--) {
    for (let k = 0; k <= m; k++) {
      let v = 0;
      // cell i empty
      if (cell(i) !== FILLED && suf[(i + 1) * s + k]) v = 1;
      // block k starts at i
      if (!v && k < m) {
        const L = clues[k]!;
        if (i + L <= n && ePref[i + L] - ePref[i] === 0) {
          // After the block: either it ends the line, or the next cell is
          // an empty separator and the rest follows.
          const after = i + L === n
            ? suf[n * s + (k + 1)] === 1
            : (cell(i + L) !== FILLED && suf[(i + L + 1) * s + (k + 1)] === 1);
          if (after) v = 1;
        }
      }
      suf[i * s + k] = v;
    }
  }

  // canFill[j]: some block covers j in some consistent completion.
  // For each block k, mark every valid start s, then sweep a difference
  // array to find the cells covered by at least one start.
  const cover = scr.cover;
  cover.fill(0, 0, n + 1);
  for (let k = 0; k < m; k++) {
    const L = clues[k]!;
    for (let s0 = 0; s0 + L <= n; s0++) {
      if (ePref[s0 + L] - ePref[s0] !== 0) continue;
      // Prefix before this block must end cleanly: cell s0-1 is the
      // separator (or s0 is 0 with no prior block). dp[s0][k] alone is not
      // enough — the previous block could end exactly at s0-1, which would
      // merge the two blocks with no separator between them.
      const prefixOk = s0 === 0
        ? k === 0
        : (cell(s0 - 1) !== FILLED && dp[(s0 - 1) * s + k] === 1);
      if (!prefixOk) continue;
      const after = s0 + L === n
        ? suf[n * s + (k + 1)] === 1
        : (cell(s0 + L) !== FILLED && suf[(s0 + L + 1) * s + (k + 1)] === 1);
      if (!after) continue;
      cover[s0]++;
      cover[s0 + L]--;
    }
  }
  let running = 0;
  for (let j = 0; j < n; j++) {
    running += cover[j];
    const canFill = cell(j) !== EMPTY && running > 0;
    let canEmpty = false;
    // cell j empty: the cell itself must be empty-able, the prefix before
    // j uses k blocks and the suffix after j uses the rest.
    if (cell(j) !== FILLED) {
      for (let k = 0; k <= m; k++) {
        if (dp[j * s + k] && suf[(j + 1) * s + k]) { canEmpty = true; break; }
      }
    }
    if (!canEmpty && !canFill) return { forced, ok: false };
    if (canFill && !canEmpty) forced[j] = FILLED;
    else if (canEmpty && !canFill) forced[j] = EMPTY;
  }
  return { forced, ok: true };
}

// Count a line's consistent placements, capped at cap+1 (a return above
// cap just means "too many"). Cheap: O(n * blocks).
function countPlacements(grid: Uint8Array, off: number, stride: number, n: number, clues: Clues, cap: number, scr: Scratch): number {
  const m = clues.length;
  const s = m + 1;
  const ePref = scr.ePref;
  for (let i = 0; i < n; i++) ePref[i + 1] = ePref[i] + (grid[off + i * stride] === EMPTY ? 1 : 0);
  const cell = (j: number): number => grid[off + j * stride]!;
  const LIMIT = cap + 1;
  const dp = scr.cdp;
  dp.fill(0, 0, (n + 1) * s);
  dp[0] = 1;
  for (let i = 1; i <= n; i++) {
    dp[i * s] = cell(i - 1) !== FILLED ? dp[(i - 1) * s] : 0;
    for (let k = 1; k <= m; k++) {
      let v = 0;
      if (cell(i - 1) !== FILLED) v = dp[(i - 1) * s + k];
      const L = clues[k - 1]!;
      if (i >= L && ePref[i] - ePref[i - L] === 0) {
        const prev = i - L - 1;
        const prevOk = prev < 0 ? (k - 1 === 0 ? 1 : 0) : dp[prev * s + (k - 1)];
        if ((i - L === 0 || cell(i - L - 1) !== FILLED) && prevOk) {
          v += prevOk;
          if (v > LIMIT) v = LIMIT;
        }
      }
      dp[i * s + k] = v > LIMIT ? LIMIT : v;
    }
  }
  return dp[n * s + m];
}

// Enumerate every placement of a line's blocks consistent with the known
// cells. A placement is a full line (FILLED/EMPTY per cell). Returns null
// when the count would exceed `cap` (too many to branch over usefully).
function enumeratePlacements(grid: Uint8Array, off: number, stride: number, n: number, clues: Clues, cap: number): Uint8Array[] | null {
  const m = clues.length;
  const out: Uint8Array[] = [];
  // rem[k]: minimum cells needed for blocks k..m-1 including separators.
  const rem: number[] = new Array(m + 1).fill(0);
  for (let k = m - 1; k >= 0; k--) rem[k] = rem[k + 1] + clues[k]! + (k + 1 < m ? 1 : 0);
  const cur = new Uint8Array(n).fill(EMPTY);
  const cell = (j: number): number => grid[off + j * stride]!;

  function place(k: number, start: number): boolean {
    if (out.length > cap) return false;
    if (k === m) {
      for (let t = start; t < n; t++) {
        if (cell(t) === FILLED) return true;
        cur[t] = EMPTY;
      }
      out.push(cur.slice());
      return true;
    }
    const L = clues[k]!;
    for (let s0 = start; s0 + rem[k]! <= n; s0++) {
      // Gap cells start..s0-1 must be empty-able (not forced filled).
      let ok = true;
      for (let t = start; t < s0; t++) {
        if (cell(t) === FILLED) { ok = false; break; }
      }
      if (!ok) break; // a forced-filled cell in the gap blocks all later starts too
      // Block cells must be fillable (not forced empty).
      for (let t = s0; t < s0 + L; t++) {
        if (cell(t) === EMPTY) { ok = false; break; }
      }
      if (!ok) continue;
      // Separator after the block must be empty-able (unless line ends).
      if (s0 + L < n && cell(s0 + L) === FILLED) continue;
      for (let t = start; t < s0; t++) cur[t] = EMPTY;
      for (let t = s0; t < s0 + L; t++) cur[t] = FILLED;
      if (s0 + L < n) cur[s0 + L] = EMPTY;
      if (!place(k + 1, s0 + L + 1)) return false;
    }
    return true;
  }

  place(0, 0);
  return out.length > cap ? null : out;
}

class Puzzle {
  W: number;
  H: number;
  rowClues: Clues[];
  colClues: Clues[];
  grid: Uint8Array; // row-major, UNKNOWN/FILLED/EMPTY
  // Shared across clones: total nodes/probes/line-solves spent anywhere
  // in this puzzle's search tree. Budgets bound the total, not one path.
  cnt = { nodes: 0, probes: 0, work: 0 };
  scr: Scratch;
  nodeBudget: number;
  probeBudget: number;
  workBudget: number;
  probeWorkLimit: number;

  constructor(W: number, H: number, rowClues: Clues[], colClues: Clues[]) {
    this.W = W;
    this.H = H;
    this.rowClues = rowClues;
    this.colClues = colClues;
    this.grid = new Uint8Array(W * H);
    const area = W * H;
    this.nodeBudget = BASE_NODES + Math.floor(area / 20);
    this.probeBudget = BASE_PROBES + area * 10;
    this.workBudget = BASE_WORK + area * 60;
    let maxM = 1;
    for (const cl of rowClues) maxM = Math.max(maxM, cl.length);
    for (const cl of colClues) maxM = Math.max(maxM, cl.length);
    this.scr = makeScratch(Math.max(W, H), maxM);
    // Probing may spend at most 75% of the work; the rest is for search.
    // (Probing is what cracks the medium puzzles, so it gets the big share;
    // on puzzles where probing stalls it spends little and search keeps its
    // share anyway.)
    this.probeWorkLimit = Math.floor(this.workBudget * 0.75);
  }

  clone(): Puzzle {
    const p = new Puzzle(this.W, this.H, this.rowClues, this.colClues);
    p.grid.set(this.grid);
    p.cnt = this.cnt;
    p.scr = this.scr;
    p.nodeBudget = this.nodeBudget;
    p.probeBudget = this.probeBudget;
    p.workBudget = this.workBudget;
    p.probeWorkLimit = this.probeWorkLimit;
    return p;
  }

  // Propagate forced cells to a fixpoint. Returns PROP_OK, PROP_CONTRA or
  // PROP_CAPPED (hit maxSolves line solves without reaching a fixpoint).
  // dirtyR/dirtyC optionally restrict the first pass to the given lines
  // (the parent state is already at a fixpoint, so only lines touching a
  // changed cell can gain new information); null means "all lines dirty".
  // maxSolves < 0 means no cap.
  propagate(dirtyR: Uint8Array | null = null, dirtyC: Uint8Array | null = null, maxSolves = -1): number {
    const dirtyRows = dirtyR ?? new Uint8Array(this.H).fill(1);
    const dirtyCols = dirtyC ?? new Uint8Array(this.W).fill(1);
    let solves = 0;
    let changed = true;
    while (changed) {
      changed = false;
      for (let r = 0; r < this.H; r++) {
        if (!dirtyRows[r]) continue;
        dirtyRows[r] = 0;
        if (this.cnt.work >= this.workBudget) return PROP_CAPPED;
        this.cnt.work++;
        if (maxSolves >= 0 && ++solves > maxSolves) return PROP_CAPPED;
        const { forced, ok } = solveLine(this.grid, r * this.W, 1, this.W, this.rowClues[r]!, this.scr);
        if (!ok) return PROP_CONTRA;
        for (let c = 0; c < this.W; c++) {
          if (forced[c] !== 0 && this.grid[r * this.W + c] === UNKNOWN) {
            this.grid[r * this.W + c] = forced[c]!;
            dirtyCols[c] = 1;
            changed = true;
          }
        }
      }
      for (let c = 0; c < this.W; c++) {
        if (!dirtyCols[c]) continue;
        dirtyCols[c] = 0;
        if (this.cnt.work >= this.workBudget) return PROP_CAPPED;
        this.cnt.work++;
        if (maxSolves >= 0 && ++solves > maxSolves) return PROP_CAPPED;
        const { forced, ok } = solveLine(this.grid, c, this.W, this.H, this.colClues[c]!, this.scr);
        if (!ok) return PROP_CONTRA;
        for (let r = 0; r < this.H; r++) {
          if (forced[r] !== 0 && this.grid[r * this.W + c] === UNKNOWN) {
            this.grid[r * this.W + c] = forced[r]!;
            dirtyRows[r] = 1;
            changed = true;
          }
        }
      }
    }
    return PROP_OK;
  }

  isSolved(): boolean {
    for (let i = 0; i < this.grid.length; i++) {
      if (this.grid[i] === UNKNOWN) return false;
    }
    return true;
  }

  unknownCountRow(r: number): number {
    let n = 0;
    for (let c = 0; c < this.W; c++) if (this.grid[r * this.W + c] === UNKNOWN) n++;
    return n;
  }

  unknownCountCol(c: number): number {
    let n = 0;
    for (let r = 0; r < this.H; r++) if (this.grid[r * this.W + c] === UNKNOWN) n++;
    return n;
  }

  // Most-constrained line: fewest unknown cells (rows first on ties,
  // lowest index first — deterministic). Returns null when solved.
  pickLine(): { isRow: boolean; idx: number; unknowns: number } | null {
    let bestIsRow = true;
    let bestIdx = -1;
    let bestUnknowns = Infinity;
    for (let r = 0; r < this.H; r++) {
      const u = this.unknownCountRow(r);
      if (u > 0 && u < bestUnknowns) { bestUnknowns = u; bestIsRow = true; bestIdx = r; }
    }
    for (let c = 0; c < this.W; c++) {
      const u = this.unknownCountCol(c);
      if (u > 0 && u < bestUnknowns) { bestUnknowns = u; bestIsRow = false; bestIdx = c; }
    }
    return bestIdx < 0 ? null : { isRow: bestIsRow, idx: bestIdx, unknowns: bestUnknowns };
  }

  // Try one value for one cell with a capped propagation; returns
  // PROP_CONTRA, PROP_OK, or PROP_CAPPED. If the trial completes the
  // puzzle, the trial grid is adopted and 'solved' is returned.
  tryValue(idx: number, value: number): number | 'solved' {
    this.cnt.probes++;
    const child = this.clone();
    child.grid[idx] = value;
    const r = Math.floor(idx / this.W);
    const c = idx % this.W;
    const dR = new Uint8Array(this.H);
    const dC = new Uint8Array(this.W);
    dR[r] = 1;
    dC[c] = 1;
    const res = child.propagate(dR, dC, TRIAL_SOLVE_CAP);
    if (res === PROP_CONTRA) return PROP_CONTRA;
    if (res === PROP_CAPPED) return PROP_CAPPED;
    if (child.isSolved()) {
      this.grid.set(child.grid);
      return 'solved';
    }
    return PROP_OK;
  }

  // Probe every undecided cell of the most-constrained line, both ways,
  // with capped trials. A value that contradicts fixes the cell the other
  // way. Repeats while fixes happen (bounded by the probe budget).
  // Returns false on contradiction.
  probeLine(): boolean {
    for (;;) {
      const line = this.pickLine();
      if (line === null) return true;
      const cells: number[] = [];
      if (line.isRow) {
        for (let c = 0; c < this.W; c++) {
          if (this.grid[line.idx * this.W + c] === UNKNOWN) cells.push(line.idx * this.W + c);
        }
      } else {
        for (let r = 0; r < this.H; r++) {
          if (this.grid[r * this.W + line.idx] === UNKNOWN) cells.push(r * this.W + line.idx);
        }
      }
      let fixedIdx = -1;
      for (const idx of cells) {
        if (this.grid[idx] !== UNKNOWN) continue;
        if (this.cnt.probes >= this.probeBudget || this.cnt.work >= this.probeWorkLimit) return true;
        const a = this.tryValue(idx, FILLED);
        if (a === 'solved') return true;
        if (a === PROP_CONTRA) { this.grid[idx] = EMPTY; fixedIdx = idx; break; }
        if (this.cnt.probes >= this.probeBudget || this.cnt.work >= this.probeWorkLimit) return true;
        const b = this.tryValue(idx, EMPTY);
        if (b === 'solved') return true;
        if (b === PROP_CONTRA) { this.grid[idx] = FILLED; fixedIdx = idx; break; }
      }
      if (fixedIdx < 0) return true;
      const fr = Math.floor(fixedIdx / this.W);
      const fc = fixedIdx % this.W;
      const dR = new Uint8Array(this.H);
      const dC = new Uint8Array(this.W);
      dR[fr] = 1;
      dC[fc] = 1;
      if (this.propagate(dR, dC) === PROP_CONTRA) return false;
      if (this.isSolved()) return true;
    }
  }

  // Probe every undecided cell of the whole grid, both ways, in rounds
  // until a round fixes nothing (or the round/probe budget is spent).
  // Fixes are applied directly; each round ends with a full propagation.
  // Returns false on contradiction.
  probeAll(): boolean {
    for (let round = 0; round < ROOT_PROBE_ROUNDS; round++) {
      let fixed = 0;
      for (let idx = 0; idx < this.grid.length; idx++) {
        if (this.grid[idx] !== UNKNOWN) continue;
        if (this.cnt.probes >= this.probeBudget || this.cnt.work >= this.probeWorkLimit) return true;
        const a = this.tryValue(idx, FILLED);
        if (a === 'solved') return true;
        if (a === PROP_CONTRA) { this.grid[idx] = EMPTY; fixed++; continue; }
        if (this.cnt.probes >= this.probeBudget || this.cnt.work >= this.probeWorkLimit) return true;
        const b = this.tryValue(idx, EMPTY);
        if (b === 'solved') return true;
        if (b === PROP_CONTRA) { this.grid[idx] = FILLED; fixed++; }
      }
      if (fixed === 0) return true;
      if (this.propagate() === PROP_CONTRA) return false;
      if (this.isSolved()) return true;
    }
    return true;
  }

  unknownCount(): number {
    let n = 0;
    for (let i = 0; i < this.grid.length; i++) if (this.grid[i] === UNKNOWN) n++;
    return n;
  }

  // Depth-first search. Returns true when a full consistent grid is found.
  // dirtyR/dirtyC: lines to (re)propagate first; null = full propagation.
  search(dirtyR: Uint8Array | null = null, dirtyC: Uint8Array | null = null, depth = 0): boolean {
    const pr = this.propagate(dirtyR, dirtyC);
    if (pr !== PROP_OK) return false;
    if (this.isSolved()) return true;
    if (depth === 0) {
      if (!this.probeAll()) return false;
      if (this.isSolved()) return true;
    } else if (!this.probeLine()) {
      return false;
    }
    if (this.isSolved()) return true;
    if (this.cnt.nodes >= this.nodeBudget) return false;
    this.cnt.nodes++;

    // Pick the undecided line with the fewest consistent placements
    // (counted by the capped DP — rows first on ties, lowest index first).
    let bestIsRow = true;
    let bestIdx = -1;
    let bestCount = PLACEMENT_CAP + 1;
    for (let r = 0; r < this.H; r++) {
      if (this.unknownCountRow(r) === 0) continue;
      const cnt = countPlacements(this.grid, r * this.W, 1, this.W, this.rowClues[r]!, PLACEMENT_CAP, this.scr);
      if (cnt > 1 && cnt < bestCount) { bestCount = cnt; bestIsRow = true; bestIdx = r; }
    }
    for (let c = 0; c < this.W; c++) {
      if (this.unknownCountCol(c) === 0) continue;
      const cnt = countPlacements(this.grid, c, this.W, this.H, this.colClues[c]!, PLACEMENT_CAP, this.scr);
      if (cnt > 1 && cnt < bestCount) { bestCount = cnt; bestIsRow = false; bestIdx = c; }
    }

    if (depth === 0 && bestCount > 10) {
      // The cheapest line still has more than a handful of placements,
      // and probing left the grid almost entirely undecided: this puzzle
      // is hopeless for this solver (measured on the practice set: the
      // 60-70 sized puzzles sit here and never solve even with 3x the
      // work). Slash the remaining budgets so the search fails fast
      // instead of eating the whole set's wall-clock budget. Puzzles
      // with a genuinely constrained line (i006's 2-placement line after
      // probing, i005's near-complete grid) keep full budgets, since
      // that is what cracks them.
      if (this.unknownCount() > 0.85 * this.W * this.H) {
        this.nodeBudget = Math.min(this.nodeBudget, this.cnt.nodes + 40);
        this.workBudget = Math.min(this.workBudget, this.cnt.work + 15000);
      }
    }

    if (bestIdx >= 0) {
      // Branch over the whole line's placements.
      const off = bestIsRow ? bestIdx * this.W : bestIdx;
      const stride = bestIsRow ? 1 : this.W;
      const n = bestIsRow ? this.W : this.H;
      const clues = bestIsRow ? this.rowClues[bestIdx]! : this.colClues[bestIdx]!;
      const placements = enumeratePlacements(this.grid, off, stride, n, clues, PLACEMENT_CAP);
      if (placements !== null && placements.length > 1) {
        for (const pl of placements) {
          const child = this.clone();
          if (bestIsRow) {
            for (let c = 0; c < this.W; c++) child.grid[bestIdx * this.W + c] = pl[c]!;
          } else {
            for (let r = 0; r < this.H; r++) child.grid[r * this.W + bestIdx] = pl[r]!;
          }
          const dR = new Uint8Array(this.H);
          const dC = new Uint8Array(this.W);
          if (bestIsRow) { dR[bestIdx] = 1; for (let c = 0; c < this.W; c++) dC[c] = 1; }
          else { dC[bestIdx] = 1; for (let r = 0; r < this.H; r++) dR[r] = 1; }
          if (child.search(dR, dC, depth + 1)) {
            this.grid.set(child.grid);
            return true;
          }
        }
        return false;
      }
    }

    // Fallback: branch on the first unknown cell of the most-constrained
    // line, filled first, then empty.
    const line = this.pickLine();
    if (line === null) return true;
    let cellIdx = -1;
    if (line.isRow) {
      for (let c = 0; c < this.W; c++) {
        if (this.grid[line.idx * this.W + c] === UNKNOWN) { cellIdx = line.idx * this.W + c; break; }
      }
    } else {
      for (let r = 0; r < this.H; r++) {
        if (this.grid[r * this.W + line.idx] === UNKNOWN) { cellIdx = r * this.W + line.idx; break; }
      }
    }
    if (cellIdx < 0) return true;
    const r = Math.floor(cellIdx / this.W);
    const c = cellIdx % this.W;
    for (const value of [FILLED, EMPTY]) {
      const child = this.clone();
      child.grid[cellIdx] = value;
      const dR = new Uint8Array(this.H);
      const dC = new Uint8Array(this.W);
      dR[r] = 1;
      dC[c] = 1;
      if (child.search(dR, dC, depth + 1)) {
        this.grid.set(child.grid);
        return true;
      }
    }
    return false;
  }

  toText(): string {
    const lines: string[] = [];
    for (let r = 0; r < this.H; r++) {
      let s = '';
      for (let c = 0; c < this.W; c++) {
        s += this.grid[r * this.W + c] === FILLED ? '#' : '.';
      }
      lines.push(s);
    }
    return lines.join('\n') + '\n';
  }
}

function parsePuzzle(text: string): Puzzle {
  const lines = text.split('\n').map((l) => l.trim()).filter((l) => l.length > 0);
  const [W, H] = lines[0]!.split(/\s+/).map(Number);
  const rowClues: number[][] = [];
  const colClues: number[][] = [];
  for (let r = 0; r < H!; r++) {
    rowClues.push(lines[1 + r]!.split(/\s+/).map(Number));
  }
  for (let c = 0; c < W!; c++) {
    colClues.push(lines[1 + H! + c]!.split(/\s+/).map(Number));
  }
  return new Puzzle(W!, H!, rowClues, colClues);
}

const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
for (const id of readdirSync(I).sort()) {
  try {
    const puzzle = parsePuzzle(readFileSync(join(I, id, 'puzzle.txt'), 'utf8'));
    puzzle.search();
    mkdirSync(join(O, id), { recursive: true });
    writeFileSync(join(O, id, 'solution.txt'), puzzle.toText());
  } catch {
    // Never crash and never leave a puzzle unwritten: emit an empty grid
    // in the valid format by re-reading just the dimensions.
    try {
      const first = readFileSync(join(I, id, 'puzzle.txt'), 'utf8').split('\n')[0]!;
      const [W, H] = first.split(' ').map(Number);
      const rows = Array.from({ length: H! }, () => '.'.repeat(W!));
      mkdirSync(join(O, id), { recursive: true });
      writeFileSync(join(O, id, 'solution.txt'), rows.join('\n') + '\n');
    } catch {
      // Nothing more we can do for this instance.
    }
  }
}
