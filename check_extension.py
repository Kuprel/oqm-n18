"""Independent exact check of the four additional N18 certificates.

Read the constants, polygons, anchor chains and row tests from Lean.
Use integers to evaluate the two proposal laws directly. Account for
the exact correction from the positive part of 2z - 1 in the trapezoids.
"""

import re
from fractions import Fraction

from check_intervals import ROOT, D, angles, polygons, require


EXT = ROOT / "Extension"
DATA = (EXT / "Data.lean").read_text(encoding="utf-8")
G = int(re.search(r"def G : ℕ := (\d+)", (EXT / "Table.lean").read_text(encoding="utf-8"))[1])
DELTA = Fraction(G, D)


def bands():
    previous = 3 * D // 10
    for j in range(1, 5):
        block = re.search(rf"def band{j} : Band where(.*?)norm_num", DATA, re.S)[1]
        l, h, k0, s0, k1, s1 = map(int, re.findall(r":= (\d+)", block))
        d, r = map(int, re.findall(r"(\d+)/1000000", block))
        require(0 < l < h == previous and d*r > 0 and d*d+r*r <= D*D, f"band {j}")
        previous = l
        edges = [(l, k0, s0), (h, k1, s1)]
        for c, k, s in edges:
            w, v = 2*d+5*G, 2*c+5*G
            require((k-c-G)*w*w <= 2*(D-2*G)**2*(2*w-v), f"slope tangent {j}")
            require(D**2-c*d <= r*s, f"circle tangent {j}")
        proof = (EXT / f"Band{j}.lean").read_text(encoding="utf-8")
        checks = (EXT / f"Checks{j}.lean").read_text(encoding="utf-8")
        b0 = int(re.search(r"Anchor.mk 0 \(read D (\d+)\) 0", proof)[1])
        require(b0 <= D and b0*((l+G)*(2*l+5*G)+2*(D-2*G)**2) <= 2*l*D*(2*l+5*G),
                f"initial anchor {j}")
        pat = (r"\(anchor (\d+) (\d+) (\d+)\).Valid p :=\s+"
               rf"Extension.validate band{j} angles(\d+) (\w+) (\w+) .*?\s+knot{j}_(\d+)\.1")
        points = []
        a0, m0 = 0, 0
        for i, match in enumerate(re.findall(pat, proof), 1):
            aa, bb, mm, nn, z, t, index = match
            a, b, m, n = map(int, (aa, bb, mm, nn))
            require(str(i) == index and a0 < a <= b <= D and (a-a0)*(b-b0) <= (m+m0)**2,
                    f"chord {j}, {i}")
            spec = f"checkGrid angles{n} {z} {t} {a} {b} {m} band{j}."
            require(spec+"lo" in checks and spec+"hi" in checks, f"endpoint pair {j}, {i}")
            a0, b0, m0 = a, b, m
            points.append((a, b, m, n, z, t))
        require(len(points) == proof.count("Anchor.back") == checks.count("theorem knot"),
                f"number of anchors {j}")
        require(10*a0 >= 9*D and (D-a0)*l <= l*l-4*a0*G, f"tail {j}")
        yield j, edges, points
    require(4*previous == D, "lower bias endpoint")


def row(nodes, latitudes, t, h, a, b, c, k, s):
    """Evaluate both signs of every angular node at each latitude vertex."""
    values = []
    for z, y in latitudes:
        pole = c*z
        base = (D-2*G)*D+G*z
        tip = G*max(2*z-D, 0)
        crop = min(k*z, base+pole)
        first = crop+11*tip
        south = base-pole+tip
        north = base+pole-crop
        sn = (a*south+D*pole)*D**2
        nn = (a*north+b*first-D*pole)*D**2
        ax = t*z*D**2
        hy = s*h*y
        floor = pole*D**2
        total = 2*len(nodes)*(a+11*b)*tip*D**2
        for node in nodes:
            side = node*hy
            for proj in (ax+side, abs(ax-side)):
                maximum = D*max(proj, floor)
                total += max(0, maximum-sn)+max(0, maximum-nn)
        values.append((z, total))
    return sum((u-z)*(x+y) for (z, x), (u, y) in zip(values, values[1:]))


def main():
    require(DELTA == Fraction(7, 500), "correction coefficient")
    nodes = angles()
    grids = polygons(DATA)
    num = rows = pairs = 0
    for j, edges, points in bands():
        rowcount = 0
        for a, b, m, n, z, t in points:
            limit = n*(4*((D-a)*(D-b)-m*m)+(a+11*b)*G)*D**4
            for c, k, s in edges:
                for x, y in grids[t]:
                    val = row(nodes[n], grids[z], x, y, a, b, c, k, s)
                    require(val <= limit, f"band {j}, a={a}, c={c}, t={x}")
                    rowcount += 1
                    pairs += n * len(grids[z])
        print(f"Band {j} passed for {len(points)} interior knots and {rowcount} endpoint rows.")
        num += len(points)
        rows += rowcount
    require((num, rows) == (47, 1626), "extension totals")
    print(f"Checked {num} interior knots, {rows} rows and {pairs} pairs for 1/4 ≤ 2p−1 ≤ 3/10.")


if __name__ == "__main__":
    main()
