"""Recompute the five coupled-offer certificates with exact arithmetic.

Usage from the repository root: python3 -B check_coupled.py
Only the Python standard library is needed. Lean proves the passage
from these finite inequalities to all directions, cuts and biases.
"""

import re
from bisect import bisect_right
from fractions import Fraction as F
from functools import lru_cache
from itertools import accumulate
from math import isqrt
from pathlib import Path

from check_intervals import D, angles, numbers, polygons, require

ROOT = Path(__file__).resolve().parent / "N18" / "Coupled"


def source(module):
    return (ROOT / (module + ".lean")).read_text(encoding="utf-8")


def longitudes():
    """Enclose the extra cosine nodes using integer square bounds."""
    nodes = angles()
    data = source("Rules")
    B = 10 ** int(re.search(r"def B : ℕ := 10\^(\d+)", data)[1])
    low = high = 0
    for n in [2, 4, 8, 16, 32, 64, 128, 256]:
        match = re.search(rf"bracket B {n} (\d+) (\d+)", data)
        l, h = map(int, match.groups())
        require(l*l <= 2*B*B + B*low <= 2*B*B + B*high <= h*h, f"bracket {n}")
        low, high = l, h
    lo, hi, y = [
        numbers(re.search(rf"def {key}256 := lookup \[([\d,\s]+)\]", data)[1])
        for key in ["lower", "upper", "nodes"]
    ]
    require(len(lo) == len(hi) == 257 and len(y) == 256, "angular lengths")
    require(lo[:2] == hi[:2] == [B, B], "initial ordinates")
    for i in range(255):
        require((lo[i+2]+hi[i])*B <= low*lo[i+1] and
                high*hi[i+1] <= (hi[i+2]+lo[i])*B, f"recurrence {i}")
    for i, v in enumerate(y):
        require(lo[i+1] <= hi[i+1] and hi[i+1]*D <= v*B, f"node {i}")
    nodes[256] = y
    return nodes


def limits(a):
    require(a % 4 == 0, "integral quarter")
    return max(-a//4, a-D), min(a, (D-a)//4)


def integer(x):
    require(x.denominator == 1, "exact scaling")
    return x.numerator


@lru_cache(maxsize=None)
def densities(c, z):
    """Evaluate the continuous formulas, interpolating H from its values."""
    c, z = F(c, D), F(z, D)
    q = F("4.51505248")*z - F("4.22")*max(z-F(".228"), 0)
    n = F("4.31")*max(F(".228")-z, 0) + (c-F(".2"))*z
    s = 1 - F(".009620416")*(2-z-max(2*z-1, 0)) - c*z
    h = list(map(F, [".72", "-.15", ".245", ".065", "-.328", "-.384"]))
    i = min(4, int(5*z))
    h = h[i] + (h[i+1]-h[i])*(5*z-i)
    f = F("1.249")*(F(".80045792990224")*q - F("26.466054024")*max(z-F(".287"), 0)
                     + F("26.171001544")*max(z-F(".327"), 0))
    return tuple(integer(w*D**6) for w in (q, n, s, h, f))


def angular(nodes):
    """Sum the three possible tails of the pair of absolute projections."""
    y = sorted(nodes)
    n = len(y)
    prefix = [0] + list(accumulate(y))

    def both(height, threshold, x, amplitude):
        u = max(height, threshold)

        def count(t):
            if amplitude:
                return bisect_right(y, t//amplitude)
            return 0 if t < 0 else n

        def above(t):
            k = count(t)
            return amplitude*(prefix[n]-prefix[k]) - t*(n-k)

        t = x-u
        k = count(t)
        return (2*n*(u-threshold) + above(-t) + t*k - amplitude*prefix[k]
                + above(u+x))

    return both


def endpoint(c, scale, a, b, g, m, nodes, latitudes, directions):
    """Check both edges of the feasible polygon at one bias endpoint."""
    require(0 <= b <= D and abs(g) <= D, "supporting coefficients")
    require({200000, 228000, 287000, 327000, 400000, 500000, 600000, 800000}
            .issubset({z for z, _ in latitudes}), "all correction breakpoints")
    # On this mesh the trapezoid rule integrates the correction exactly.
    # Cancel its integral on the two sides before comparing the sums.
    v0, v1 = limits(a)
    zs = [0] + [z for z, _ in latitudes] + [D]
    terms = []
    for i, (z, y) in enumerate(latitudes):
        q, north, south, h, f = densities(c, z)
        height = c*z*D**5
        terms.append((z*D**5, y*scale*D**3, height,
                      a*north+b*q+g*f-height,
                      a*south+v0*h+height, a*south+v1*h+height,
                      zs[i+2]-zs[i]))
    both = angular(nodes)
    den = 4*len(nodes)*D**8
    bound = [4*len(nodes)*((D-a)*(D-b)+g*v-m*m)*D**6 for v in [v0, v1]]
    smallest = None
    for t, u in directions:
        left = right = 0
        for l, y, height, n, s0, s1, dz in terms:
            x, r = l*t, y*u
            common = both(height, n, x, r)
            left += dz*(common+both(height, s0, x, r))
            right += dz*(common+both(height, s1, x, r))
        delta = min(bound[0]-left, bound[1]-right)
        require(delta >= 0, f"row c={c}, a={a}, t={t}")
        smallest = delta if smallest is None else min(smallest, delta)
    return F(smallest, den)


def check_band(i, nodes, grids, start):
    bounds = source(f"Bounds{i}")
    checks = source(f"Initial{i}") + source(f"Checks{i}")
    desc = re.search(rf"def slab{i} : Slab where(.*?)norm_num", bounds, re.S)[1]
    lo, hi, s0, s1 = map(int, re.findall(r":= (\d+)", desc))
    d, y = map(int, re.findall(r"(\d+)/1000000", desc))
    require(start == lo < hi and 0 < y <= isqrt(D*D-d*d), f"band {i}")
    for c, scale in [(lo, s0), (hi, s1)]:
        require(d*c+y*scale >= D*D, f"tangent {c}")
    lines = re.findall(rf"def line{i}_(\d+) : Line := (.*)", bounds)
    require(len(lines) == checks.count("theorem costs"), f"number of knots {i}")
    previous = [(0, F(".5828")*c, -F(".14")*c, 0) for c in (lo, hi)]
    rows = cells = 0
    smallest = F(1)
    for j, (index, line) in enumerate(lines, 1):
        require(int(index) == j, "knot ordering")
        a, b0, p0, n0, b1, p1, n1, m = numbers(line)
        spec = re.search(rf"theorem costs{i}_{j} :(.*?) := by", checks, re.S)[1]
        tests = re.findall(r"rule(\d+)\.test (\w+) (\w+)\s+([^\n]+?) = true", spec)
        require(len(tests) == 4, f"four corners {i}.{j}")
        n, z, t = tests[0][:3]
        require(t == f"direction{i}_{j}", "direction mesh")
        for k, (c, scale, b, g) in enumerate([(lo, s0, b0, p0-n0), (hi, s1, b1, p1-n1)]):
            last, lb, lg, lm = previous[k]
            require(last < a and not (last < D//5 < a or last < 4*D//5 < a), "affine pieces")
            for e, (v, lv) in enumerate(zip(limits(a), limits(last))):
                test = tests[2*k+e]
                require(test[:3] == (n, z, t), "common mesh")
                args = [c, scale, a, max(v, 0), max(-v, 0), b, max(g, 0), max(-g, 0), m]
                require(numbers(test[3]) == args, f"arguments {i}.{j}.{k}.{e}")
                require((a-last)*(b-lb)+(v-lv)*(g-lg) <= (m+lm)**2, f"chord {i}.{j}.{k}.{e}")
            previous[k] = a, b, g, m
            margin = endpoint(c, scale, a, b, g, m, nodes[int(n)], grids[z], grids[t])
            smallest = min(smallest, margin)
        rows += 4*len(grids[t])
        cells += 4*len(grids[t])*len(grids[z])
    require(previous[0][0] == 992000, "analytic tail")
    print(f"Interval {i} passed for {len(lines)} knots and {rows} rows.")
    return hi, len(lines), rows, cells, smallest


def main():
    nodes = longitudes()
    grids = polygons(source("Data"))
    start = D//5
    knots = rows = cells = 0
    margin = F(1)
    for i in range(1, 6):
        start, k, r, s, value = check_band(i, nodes, grids, start)
        knots += k
        rows += r
        cells += s
        margin = min(margin, value)
    require(start == D//4, "upper endpoint")
    print(f"Checked {knots} knots, {rows} rows and {cells} latitude evaluations for 1/5 ≤ 2p−1 ≤ 1/4.")
    print(f"Smallest remaining row margin after the interpolation reserve is {float(margin):.9g}.")


if __name__ == "__main__":
    main()
