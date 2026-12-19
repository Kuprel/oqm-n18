"""Recheck the finite inequalities in the seven N18/Interval*.lean files.

Only integer arithmetic is used. This reads the certificate literals directly.
Lean proves why the inequalities suffice for all settings and all p in range.
"""

import re
from pathlib import Path


ROOT = Path(__file__).resolve().parent / "N18"
DATA = (ROOT / "CertificateData.lean").read_text(encoding="utf-8")
D = 10**6
B = 10**64


def require(ok, context):
    if not ok:
        raise ValueError(f"Failed check in {context}")


def numbers(text):
    return [int(x) for x in re.findall(r"\d+", text)]


def angles():
    """Check the half-angle enclosures and the two-step cosine recurrence."""
    low = high = 0
    result = {}
    for n in [2, 4, 8, 16, 32, 64, 128]:
        match = re.search(rf"bracket B {n} (\d+) (\d+)", DATA)
        l, h = map(int, match.groups())
        require(l*l <= 2*B*B + B*low <= 2*B*B + B*high <= h*h, f"bracket {n}")
        low, high = l, h
        if n == 2:
            continue
        lower, upper, nodes = [
            numbers(re.search(rf"def {name}{n} := lookup \[([\d,\s]+)\]", DATA)[1])
            for name in ["lower", "upper", "nodes"]
        ]
        require(len(lower) == len(upper) == n+1 and len(nodes) == n, f"angles {n}")
        require(lower[:2] == upper[:2] == [B, B], f"initial values {n}")
        for i in range(n-1):
            require((lower[i+2]+upper[i])*B <= l*lower[i+1] and
                    h*upper[i+1] <= (upper[i+2]+lower[i])*B, f"recurrence {n}, {i}")
        for i, y in enumerate(nodes):
            require(lower[i+1] <= upper[i+1] and upper[i+1]*D <= y*B, f"node {n}, {i}")
        result[n] = nodes
    return result


def polygons(data=DATA):
    result = {}
    for name, body in re.findall(r"def (\w+) : Polygon where(.*?)spans :=", data, re.S):
        coords = numbers(body)
        pts = list(zip(coords[::2], coords[1::2]))
        require(len(coords) % 2 == 0 and pts[0][0] == 0 and pts[-1][0] == D, name)
        for (x, y), (u, v) in zip(pts, pts[1:]):
            require(x < u and ((u-x)**2+(v-y)**2)*D**2 <= (u*y-x*v)**2, name)
        result[name] = pts
    return result


def row(nodes, latitudes, t, h, a, b, c, k, s):
    """Sum the two positive parts for each sign, then integrate by trapezoids."""
    values = []
    for z, y in latitudes:
        height = c*z
        taper = min(k*z, D**2+height)
        base = a*D**4
        shift = (D-a)*height*D**2
        extra = (b-a)*taper*D**2
        total = 0
        for node in nodes:
            axial = t*z*D**2
            horizontal = s*h*node*y
            for projection in [axial+horizontal, axial-horizontal]:
                excess = D*max(abs(projection), height*D**2) - base
                total += max(0, excess-shift) + max(0, excess+shift-extra)
        values.append((z, total))
    return sum((u-z)*(x+y) for (z, x), (u, y) in zip(values, values[1:]))


def main():
    nodes, grids = angles(), polygons()
    end = D//2
    count = rows = 0
    for j in range(1, 8):
        src = (ROOT / f"Interval{j}.lean").read_text(encoding="utf-8")
        data = re.search(rf"def strip{j} : Strip where(.*?)norm_num", DATA, re.S)[1]
        lo, hi, k0, s0, k1, s1 = map(int, re.findall(r":= (\d+)", data))
        d, r = map(int, re.findall(r"(\d+)/1000000", data))
        require(0 < lo < hi == end and d*r > 0 and d*d+r*r <= D*D, f"strip {j}")
        end = lo
        edges = [(lo, k0, s0), (hi, k1, s1)]
        for c, k, s in edges:
            require((k-c)*d*d <= (2*d-c)*D*D and D*D-d*c <= r*s, f"tangents {j}")
        a0 = m0 = 0
        b0 = int(re.search(r"Knot.mk 0 \(read D (\d+)\) 0", src)[1])
        require(b0*(D*D+lo*lo) <= 2*D*lo*lo, f"first knot {j}")
        pattern = (r"\(knot D (\d+) (\d+) (\d+)\).Valid p := by\s+"
                   rf"apply validate strip{j} angles(\d+) (\w+) (\w+)")
        for knot in re.findall(pattern, src):
            a, b, m, n = map(int, knot[:4])
            zs, ts = [grids[key] for key in knot[4:]]
            require(a0 < a <= b <= D and (a-a0)*(b-b0) <= (m+m0)**2, f"chord {j}, {a}")
            limit = 4*n*((D-a)*(D-b)-m*m)*D**4
            for c, k, s in edges:
                for t, h in ts:
                    value = row(nodes[n], zs, t, h, a, b, c, k, s)
                    require(value <= limit, f"strip {j}, a={a}, c={c}, t={t}")
                    rows += 1
            a0, b0, m0 = a, b, m
            count += 1
        require(2*(D-a0) <= lo, f"tail {j}")
    require(10*end == 3*D, "lower endpoint")
    print(f"Checked {count} interior knots and {rows} endpoint rows for {end}/1000000 ≤ 2p−1 ≤ 1/2.")


if __name__ == "__main__":
    main()
