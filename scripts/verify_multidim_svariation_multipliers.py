"""Numerical checks for the paper on multidimensional s-variation.

Usage: python3 scripts/verify_multidim_svariation_multipliers.py
Writes scripts/multidim_svariation_multipliers_verification.json. Every check comes with a control:
a false variant of the statement, or data violating the hypotheses, to which the same test is
applied and which has to be rejected. Exits with 1 if a check fails or a control is accepted.
The checks illustrate the statements on small examples; they are not part of any proof. The
theorems on multipliers of Section 6 are not tested, only elementary facts used in their proofs.
"""
import itertools
import json
import math
import sys
from pathlib import Path

import numpy as np

rng = np.random.default_rng(20261222)
out, ok, control = {}, {}, {}


def grids(n):
    """All subsets of the points 0..n-1 with at least two elements."""
    for m in range(2, n + 1):
        yield from (np.array(c) for c in itertools.combinations(range(n), m))


def grid_var(f, s):
    """Vitali s-variation over product grids, by enumeration, for a matrix of values."""
    best = 0.0
    cols = list(grids(f.shape[1]))
    for r in grids(f.shape[0]):
        d = np.diff(f[r], axis=0)
        for c in cols:
            best = max(best, (np.abs(np.diff(d[:, c], axis=1)) ** s).sum())
    return best ** (1 / s)


def inc(f, a, b, c, d):
    return f[b, d] - f[a, d] - f[b, c] + f[a, c]


def packing_var(f, s):
    """s-variation over the packings obtained by recursive cuts (a lower bound for the variation
    over all packings), by dynamic programming."""
    n, m = f.shape
    memo = {}

    def go(a, b, c, d):
        if (a, b, c, d) in memo:
            return memo[a, b, c, d]
        v = abs(inc(f, a, b, c, d)) ** s
        for x in range(a + 1, b):
            v = max(v, go(a, x, c, d) + go(x, b, c, d))
        for y in range(c + 1, d):
            v = max(v, go(a, b, c, y) + go(a, b, y, d))
        memo[a, b, c, d] = v
        return v

    return go(0, n - 1, 0, m - 1) ** (1 / s)


# 1. grids and packings
def dyadic_pieces(u, v, drop=None):
    """The decomposition of [u, v) used in the proof of the comparison theorem: a dictionary with
    keys (level, side). With drop=l the pieces of level l are left out (control)."""
    res, l = {}, 0
    while u < v:
        if u % 2:
            res[l, 0] = (u << l, (u + 1) << l)
            u += 1
        if u < v and v % 2:
            res[l, 1] = ((v - 1) << l, v << l)
            v -= 1
        u, v, l = u // 2, v // 2, l + 1
    return {k: p for k, p in res.items() if k[0] != drop}


def random_packing(a, b, c, d, depth):
    """A packing by random cuts; some of the boxes are left out."""
    if depth == 0 or (b - a < 2 and d - c < 2) or rng.random() < 0.15:
        return [(a, b, c, d)] if rng.random() < 0.9 else []
    if d - c < 2 or (b - a >= 2 and rng.random() < 0.5):
        x = int(rng.integers(a + 1, b))
        return random_packing(a, x, c, d, depth - 1) + random_packing(x, b, c, d, depth - 1)
    y = int(rng.integers(c + 1, d))
    return random_packing(a, b, c, y, depth - 1) + random_packing(a, b, y, d, depth - 1)


def pieces_test(boxes, f, drop=None):
    """(the pieces add up to the mixed differences, equal indices give different cells of one grid)"""
    cells, exact = {}, True
    for a, b, c, d in boxes:
        tot = 0
        for (k1, p) in dyadic_pieces(a, b, drop).items():
            for (k2, q) in dyadic_pieces(c, d, drop).items():
                cells.setdefault((k1, k2), []).append((p, q))
                tot += inc(f, *p, *q)
        exact &= bool(tot == inc(f, a, b, c, d))
    return exact, all(len(set(v)) == len(v) for v in cells.values()), len(cells)


s, L = 1.5, 4
exact = distinct = True
rejected_drop = rejected_overlap = True
most = 0
for _ in range(200):
    f = rng.integers(-1000, 1000, size=(2 ** L, 2 ** L))
    boxes = random_packing(0, 2 ** L - 1, 0, 2 ** L - 1, 5)
    e, u, m = pieces_test(boxes, f)
    exact, distinct, most = exact and e, distinct and u, max(most, m)
    big = [(1, 2 ** L - 2, 1, 2 ** L - 2)]
    rejected_drop &= not pieces_test(big, f, drop=0)[0]
    rejected_overlap &= not pieces_test(big + [(1, 5, 1, 5)], f)[1]
out["packing_indices_used_and_allowed"] = [most, (2 * (L + 1)) ** 2]
ok["packing_pieces_add_up"] = exact
ok["packing_pieces_are_cells_of_grids"] = distinct and most <= (2 * (L + 1)) ** 2
control["packing_pieces_level_left_out"] = rejected_drop
control["packing_with_overlapping_boxes"] = rejected_overlap
excess, excess1 = 0.0, 0.0
n = 6
for _ in range(25):
    f = np.zeros((n, n))
    f[1:, 1:] = rng.normal(size=(n - 1, n - 1))
    excess = max(excess, packing_var(f, s) / grid_var(f, s))
    excess1 = max(excess1, packing_var(f, 1) / grid_var(f, 1))
out["packing_over_grid_max"] = excess
out["packing_over_grid_max_exponent_one"] = excess1
ok["packings_can_exceed_grids"] = excess > 1 + 1e-6
control["packings_can_exceed_grids_exponent_one"] = not excess1 > 1 + 1e-6

# 2. the s-th power of the grid variation is not superadditive
best, best1 = 0.0, 0.0
for _ in range(400):
    f = np.zeros((5, 4))
    f[1:, 1:] = rng.normal(size=(4, 3))
    best = max(best, (grid_var(f[:3], s) ** s + grid_var(f[2:], s) ** s) / grid_var(f, s) ** s)
    best1 = max(best1, (grid_var(f[:3], 1) + grid_var(f[2:], 1)) / grid_var(f, 1))
out["superadditivity_defect"] = best
out["superadditivity_defect_exponent_one"] = best1
ok["grid_variation_not_superadditive"] = best > 1 + 1e-6
control["grid_variation_not_superadditive_exponent_one"] = not best1 > 1 + 1e-6


# 3. one variable: partitions adapted to the function, and equal dyadic partitions
def omega(f, s):
    """The s-th power of the s-variation on [0, j], by dynamic programming."""
    w = np.zeros(len(f))
    for j in range(1, len(f)):
        w[j] = max(w[j - 1], max(w[i] + abs(f[j] - f[i]) ** s for i in range(j)))
    return w


def levels(f, param, levels_, tau):
    """l^tau norms of the differences of consecutive step functions; the point which represents a
    cell is kept by one of its two children."""
    N = len(f)
    prev = {0: 0}
    norms = []
    for m in range(1, levels_ + 1):
        cell = np.minimum((param * 2 ** m).astype(int), 2 ** m - 1)
        cur, tot = {}, 0.0
        for k in sorted(set(cell)):
            par = prev[k // 2]
            r = par if cell[par] == k else int(np.flatnonzero(cell == k)[0])
            cur[k] = r
            tot += abs(f[r] - f[par]) ** tau
        norms.append(tot ** (1 / tau))
        prev = cur
    return norms


tau = 2.0
delta = 1 / s - 1 / tau
ratio = 0.0
for _ in range(10):
    f = np.cumsum(rng.normal(size=300))
    f[rng.integers(300):] += 20
    w = omega(f, s)
    V = w[-1] ** (1 / s)
    a = levels(f, w / w[-1] * (1 - 1e-12), 12, tau)
    ratio = max(ratio, max(x / (V * 2 ** (-m * delta)) for m, x in enumerate(a)))
out["adapted_level_ratio"] = ratio
ok["adapted_partitions_decay"] = ratio <= 1 + 1e-9
grid = np.arange(3 ** 8) / 3 ** 8
step = (grid >= 1 / 3).astype(float)
eq = levels(step, grid, 10, tau)
w = omega(step[::27], s)
ad = levels(step[::27], w / w[-1] * (1 - 1e-12), 10, tau)
out["equal_partition_levels_of_a_step"] = eq
ok["equal_partitions_no_decay"] = sum(eq) >= 5
# control: the bound for adapted partitions fails for equal partitions and this function (V = 1)
control["equal_partitions_decay"] = not all(x <= 2 ** (-m * delta) + 1e-9 for m, x in enumerate(eq))
control["adapted_partitions_no_decay"] = not sum(ad) >= 5


# 4. Rudin-Shapiro polynomials and Dirichlet sums
def shapiro(N):
    r = np.ones(N)
    for k in range(1, N):
        r[k] = r[k // 2] * ((-1) ** (k // 2) if k % 2 else 1)
    return r


def mean_p(w, p, M):
    v = np.abs(np.fft.fft(w, M))
    return (v ** p).mean() ** (1 / p)


flat, slopes = 0.0, {}
for n_ in range(1, 12):
    N = 2 ** n_
    flat = max(flat, (np.abs(np.fft.fft(shapiro(N), 16 * N)) ** 2).max() / (2 * N))
out["shapiro_flatness"] = flat
ok["shapiro_flat"] = flat <= 1 + 1e-9
control["constant_signs_flat"] = not (np.abs(np.fft.fft(np.ones(2048), 2 ** 15)) ** 2).max() / 4096 <= 1 + 1e-9
good = True
for p in (1.25, 4 / 3, 3.0, 4.0, 6.0):
    q = []
    for n_ in (9, 13):
        N = 2 ** n_
        r, d = mean_p(shapiro(N), p, 16 * N), mean_p(np.ones(N), p, 16 * N)
        q.append(max(r / d, d / r))
    slopes[f"{p:.3f}"] = [math.log(q[1] / q[0]) / math.log(16), abs(1 / 2 - 1 / p)]
    good &= abs(slopes[f"{p:.3f}"][0] - slopes[f"{p:.3f}"][1]) < 0.06
out["growth_exponent_measured_and_predicted"] = slopes
ok["growth_exponent"] = good
control["growth_exponent_shifted"] = not all(abs(a - b - 0.1) < 0.06 for a, b in slopes.values())


# 5. the diagonal symbol
sh = shapiro(64)


def sym(x, y):
    a, b = np.floor(x).astype(int), np.floor(y).astype(int)
    return np.where((x >= 0) & (x < 64) & (a == b), sh[np.clip(a, 0, 63)], 0.0)


t = np.linspace(-2, 66, 6801)
lv = 0.0
for y in rng.uniform(-1, 65, size=200):
    lv = max(lv, np.abs(np.diff(sym(t, np.full_like(t, y)))).sum(),
             np.abs(np.diff(sym(np.full_like(t, y), t))).sum())
out["line_variation_max"] = lv
ok["line_variation_at_most_two"] = lv <= 2
# control: for equal indices the symbol depends on one variable and has large variation
control["line_variation_equal_indices"] = not np.abs(np.diff(sym(t, t))).sum() <= 2
mix = []
for N in (8, 16, 32, 64):
    k = np.arange(0, N + 0.25, 0.5) - 0.25
    X, Y = np.meshgrid(k, k, indexing="ij")
    mix.append((np.abs(np.diff(np.diff(sym(X, Y), axis=0), axis=1)) ** s).sum() / N)
out["mixed_variation_per_square"] = mix
ok["mixed_variation_grows"] = min(mix) >= 1
sq = []
for N in (8, 16, 32, 64):
    k = np.arange(0, N + 0.25, 0.5) - 0.25
    h = ((k >= 0) & (k < N - 1)).astype(float)
    sq.append((np.abs(np.diff(np.diff(np.outer(h, h), axis=0), axis=1)) ** s).sum() / N)
control["mixed_variation_of_one_square_grows"] = not min(sq) >= 1


# 6. elementary facts used in the section on multipliers
def hk(f, s):
    """The Hardy-Krause norm of a matrix, by enumeration."""
    def line(v):
        return omega(v, s)[-1] ** (1 / s)
    r = np.abs(f).max() + max(line(v) for v in f) + max(line(v) for v in f.T)
    return r + (grid_var(f, s) if min(f.shape) > 1 else 0.0)


def extended(f):
    g = np.zeros((f.shape[0] + 2, f.shape[1] + 2))
    g[1:-1, 1:-1] = f
    return g


worst = 0.0
for s_ in (1.0, 1.5, 3.0):
    for shape in ((1, 1), (2, 2), (3, 3), (2, 4)):
        for f in [np.ones(shape)] + [rng.normal(size=shape) for _ in range(10)]:
            worst = max(worst, hk(extended(f), s_) / hk(f, s_))
out["extension_by_zero_ratio"] = worst
ok["extension_by_zero_at_most_9"] = worst <= 9 + 1e-9
control["extension_by_zero_at_most_8"] = not worst <= 8


def number_of_rectangles(x, wrong=False):
    """In how many rectangles of the partition into 2d families the point x lies. The control uses
    the bound 2^n for all variables other than j."""
    cnt = 0
    for n_ in range(-4, 12):
        for j_ in range(len(x)):
            if 2.0 ** n_ <= abs(x[j_]) < 2.0 ** (n_ + 1):
                cnt += all(abs(x[i]) < 2.0 ** (n_ + (0 if i < j_ or wrong else 1))
                           for i in range(len(x)) if i != j_)
    return cnt


pts = [tuple(p) for d_ in (1, 2, 3) for p in rng.integers(-40, 41, size=(3000, d_)) / 4.0 if np.any(p)]
ok["one_parameter_partition"] = all(number_of_rectangles(p) == 1 for p in pts)
control["one_parameter_partition_smaller_rectangles"] = not all(
    number_of_rectangles(p, True) == 1 for p in pts)


def product_rule(g, h, wrong=False):
    """The mixed difference of gh over a cell as a sum over the sets of variables in which g is
    differenced; there h stands at the upper end point (control: at the lower one)."""
    u = 0 if wrong else 1
    tot = 0
    for A in itertools.product((0, 1), repeat=2):
        dg = dh = 0
        for e in itertools.product((0, 1), repeat=2):
            if all(e[i] == 0 for i in (0, 1) if not A[i]):
                dg += (-1) ** sum(1 - e[i] for i in (0, 1) if A[i]) * g[e]
            if all(e[i] == u for i in (0, 1) if A[i]):
                dh += (-1) ** sum(1 - e[i] for i in (0, 1) if not A[i]) * h[e]
        tot += dg * dh
    f = g * h
    return tot == f[1, 1] - f[0, 1] - f[1, 0] + f[0, 0]


pairs = [rng.integers(-50, 51, size=(2, 2, 2)) for _ in range(200)]
ok["product_rule"] = all(product_rule(*p) for p in pairs)
control["product_rule_wrong_end_point"] = not all(product_rule(*p, True) for p in pairs)

out["checks"] = {k: bool(v) for k, v in ok.items()}
out["controls_rejected"] = {k: bool(v) for k, v in control.items()}
out["all_ok"] = all(ok.values()) and all(control.values())
Path(__file__).with_name("multidim_svariation_multipliers_verification.json").write_text(
    json.dumps(out, indent=2) + "\n")
print(json.dumps({k: out[k] for k in ("checks", "controls_rejected", "all_ok")}, indent=2))
sys.exit(0 if out["all_ok"] else 1)
