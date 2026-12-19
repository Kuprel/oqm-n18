"""Cross-check the paper with the Lean formalization, then rerun three certificate families.

This file needs only Python's standard library. The optional PDF verification
in render.py also calls check_pdf on the checked-in and freshly built files.
"""

from fractions import Fraction
from pathlib import Path
import re
import unicodedata

import check_intervals as cert
import check_extension as ext
import check_coupled as cpl


BASE = Path(__file__).resolve().parent
TEX = (BASE / "N18.tex").read_text(encoding="utf-8")
PIN = "2fb419acbff910cfe0b1a4fc44a32350915b42e6"
REPO = "https://github.com/Kuprel/oqm-n18"
LINKS = re.findall(r"\\src\{([\w/]+)\}\{(\d+)\}\{([\w.]+)\}", TEX)
TABLE = re.findall(
    r"\\(band|strip|coupled)row\{(\d+)\}\{\[(\d+\.\d+),(\d+\.\d+)\]\}\{(\d+)\}\{(\d+)\}", TEX
)
COUPLED = [row for row in TABLE if row[0] == "coupled"]
TABLE = [row for row in TABLE if row[0] != "coupled"]


def require(condition, detail):
    if not condition:
        raise ValueError(f"Manuscript mismatch in {detail}")


def compact(s):
    return "".join(unicodedata.normalize("NFC", s).split())


def source(name):
    return (cert.ROOT / (name + ".lean")).read_text(encoding="utf-8")


def check_text_and_links(printed):
    require(f"{REPO}/blob/{PIN}/N18/" in TEX and f"{REPO}/tree/{PIN}" in TEX, "proof pin")
    require(len(LINKS) == 105, "number of Lean references")
    for mod, number, name in LINKS:
        line = source(mod).splitlines()[int(number)-1]
        require(re.match(r"^(?:theorem|def|structure|abbrev) " + re.escape(name) + r"\s", line),
                f"{mod} line {number}, {name}")
    require(compact(r"For every \(3/5\le p<1\)") in printed, "theorem")
    require("1/2<p<3/5" in printed and "0.6" in printed, "open interval")
    result = compact(source("Coupled/Result"))
    require("theoremthree_fifths_projective{p:ℝ}(hp:3/5≤p)(hq:p<1):Quantum.ProjectiveOneBitp:="
            in result, "projective statement")
    require("Question↔∀p:ℝ,1/2<p→p<3/5→OneBitp" in result, "remaining interval")
    require("theoremfive_eighths{p:ℝ}(hp:5/8≤p)(hq:p<1):OneBitp:=" in
            compact(source("Extension/Result")), "independent range")
    require("theoremcertified_range{p:ℝ}(h:13/20≤p)(hq:p<1):OneBitp:=" in
            compact(source("CertifiedRange")), "earlier range")
    require("theoremmaximally_entangled_projective:Quantum.ProjectiveOneBit(1/2):=" in
            compact(source("Maximal")), "endpoint")
    require("theoremthree_quarters{p:ℝ}(h:3/4≤p)(hq:p<1):OneBitp:=" in
            compact(source("AnalyticRange")), "analytic theorem")
    require("defδ:ℝ:=7/500" in compact(source("Extension/Laws")) and
            r"\delta=7/500" in printed, "density correction")


def check_example(printed, grids, points):
    block = re.search(r"def band4 : Band where(.*?)norm_num", ext.DATA, re.S)[1]
    coeffs = list(map(int, re.findall(r":= (\d+)", block)))[2:]
    tangent = list(map(int, re.findall(r"(\d+)/1000000", block)))
    for v in coeffs + tangent:
        require(f"{v//cert.D}.{v%cert.D:06d}".rstrip("0") in printed, f"E4 parameter {v}")
    for a, b, m, *_ in points[:2]:
        triplet = ",".join(f"{v//cert.D}.{v%cert.D:06d}".rstrip("0") for v in (a,b,m))
        require(f"({triplet})" in printed, f"E4 knot {triplet}")
    a, b, m, n, z, t = points[0]
    require(f"n={n}" in printed and f"{len(grids[z])}latitudevertices" in printed
            and f"{len(grids[t])}directionvertices" in printed, "E4 example grid")
    u, v, w = points[1][:3]
    require(Fraction((u-a)*(v-b), cert.D**2) == Fraction("0.000155639") and
            Fraction((m+w)**2, cert.D**2) == Fraction("0.00015625") and
            "0.000155639" in printed and "0.00015625" in printed, "E4 chord")
    a_last = Fraction(points[-1][0], cert.D)
    require((1-a_last)/8 == Fraction("0.004125") and
            Fraction(1,32)-2*a_last*ext.DELTA == Fraction("0.004174") and
            "a=0.967" in printed and "0.004125" in printed and "0.004174" in printed, "E4 tail")


def check_coupled(printed):
    """Compare the C1 example and all five new tables with the Lean data."""
    grids = cert.polygons(cpl.source("Data"))
    require([int(row[1]) for row in COUPLED] == list(range(1, 6)), "coupled interval order")
    previous, knots, rows, cells = Fraction(1, 5), 0, 0, 0
    for _, i, lo, hi, n, r in COUPLED:
        bounds = cpl.source("Bounds" + i)
        slab = re.search(rf"def slab{i} : Slab where(.*?)norm_num", bounds, re.S)[1]
        ends = [int(x) for x in re.findall(r":= (\d+)", slab)][:2]
        require(previous == Fraction(lo) and ends == [cert.D*Fraction(x) for x in (lo, hi)],
                f"C{i} range")
        previous = Fraction(hi)
        checks = cpl.source("Initial" + i) + cpl.source("Checks" + i)
        tests = re.findall(r"rule(\d+)\.test (\w+) (\w+)", checks)
        require(len(tests) == 4*int(n) and sum(len(grids[t]) for _, z, t in tests) == int(r),
                f"C{i} knots and rows")
        knots += int(n)
        rows += int(r)
        cells += sum(len(grids[t])*len(grids[z]) for _, z, t in tests)
        if i == "1":
            number, z, t = tests[0]
            require(f"n={number}" in printed and f"{len(grids[z])}latitudevertices" in printed
                    and f"{len(grids[t])}directionvertices" in printed
                    and f"{4*len(grids[t])}" in printed, "C1 grid")
            points = []
            for j in (1, 2):
                line = re.search(rf"def line1_{j} : Line := (.*)", bounds)[1]
                a, b, gp, gn, _, _, _, d = cert.numbers(line)
                point = (a, b, gp-gn, d)
                points.append(point)
                label = ",".join(("-" if k < 0 else "") +
                                 f"{abs(k)//cert.D}.{abs(k)%cert.D:06d}".rstrip("0")
                                 for k in point)
                require(f"({label})" in printed, f"C1 knot {j}")
            a, b, g, d = points[0]
            A, B, G, D = points[1]
            require(cpl.limits(a) == (-1500, 6000) and "-0.0015,0.006" in printed,
                    "C1 cut coordinates")
            delta = max((A-a)*(B-b)+(v2-v1)*(G-g)
                        for v1, v2 in zip(cpl.limits(a), cpl.limits(A)))
            require(Fraction(delta, cert.D**2) == Fraction("0.000035334") and
                    Fraction((d+D)**2, cert.D**2) == Fraction("0.000035748441") and
                    "0.000035334" in printed and "0.000035748441" in printed, "C1 chord")
    require(previous == Fraction(1, 4) and (knots, rows, cells) == (124, 12500, 983968)
            and "124&12,500" in printed, "coupled totals and join")
    return knots, rows


def check_laws():
    """Verify the printed law coefficients and the two analytic ends at the breakpoints."""
    pages = TEX.split(r"\newpage")
    printed = compact(pages[8])
    law = cpl.source("Laws").split("def Q ")[1].split("def lift")[0]
    # In Lean [0.228-z]_+ is written 0.228-z+[z-0.228]_+.
    law = law.replace("0.228*L-Z+kink 0.228 L Z", "[0.228*L-Z]_+")
    require(re.findall(r"\d+\.\d+", law) ==
            re.findall(r"\d+\.\d+", printed.split(r"Q&=")[1].split(r"\end{aligned}")[0]),
            "coupled density parameters")
    require("0.5828Q-0.14F" in compact(pages[9]) and
            "0.5828*QLZ-0.14*FLZ" in compact(cpl.source("Start")), "initial knot")
    F = Fraction
    grid = [0, 200000, 228000, 287000, 327000, 400000, 500000, 600000, 800000, cert.D]
    penalty = [10, 20, 60, 60, 10, 1, 10, 10]
    mean = sum(w*(1-F(z, cert.D))**2/2 for w, z in zip(penalty, grid[1:-1]))
    require(mean == F("40.92378") and "40.92378" in pages[10] and
            "40.92378" in cpl.source("Penalty"), "convexity correction")
    for ix, pos in enumerate(grid):
        z = F(pos, cert.D)
        gap = 1-z/2-max(0, z-F(".5"))
        q, n, s, h, f = (F(w,cert.D**6) for w in cpl.densities(200000, pos))
        north = n+z/20
        south = s-z/20
        require(q >= 0 and n >= 0 and -q/4 <= f <= q and south+h >= 0 and south-h/4 >= 0,
                f"positivity at node {ix}")
        require(F(".5828")*q-F(".14")*f <= 2*z, f"start at node {ix}")
        rn, rs = q+n-z/5-1+gap/50, s+z/5-1+gap/50
        require(min(rn, rs) >= 0, f"tail at node {ix}")
        for triple in ("-1,1.61,0.75", "1/4,1.59,0.89"):
            k, j, r = map(F, triple.split(","))
            u = north+F("1.8")*q-F(".08")*f-125*rn
            v = s-k*h-125*rs
            require(triple in pages[10] and max(u, v) <= j and u+v <= j+r and
                    (j*j+r*r)*8/15 <= F("1.8")+F(".08")*k, f"cap {triple} at node {ix}")


def main():
    printed = compact(TEX)
    check_text_and_links(printed)
    check_laws()
    more_knots, more_rows = check_coupled(printed)
    grids = cert.polygons()
    extra_grids = cert.polygons(ext.DATA)
    bands = {j: (edges, points) for j, edges, points in ext.bands()}
    require([(k,int(j)) for k,j,*_ in TABLE] ==
            [("band",j) for j in range(4,0,-1)]+[("strip",j) for j in range(7,0,-1)],
            "interval order")
    knots = rows = 0
    previous = Fraction(1,4)
    for kind, number, lo, hi, count, rowcount in TABLE:
        if kind == "band":
            edges, tests = bands[int(number)]
            endpoints = [e[0] for e in edges]
            size = sum(2*len(extra_grids[g]) for *_, g in tests)
            if number == "4":
                check_example(printed, extra_grids, tests)
        else:
            data = re.search(rf"def strip{number} : Strip where(.*?)norm_num", cert.DATA, re.S)[1]
            endpoints = [int(v) for v in re.findall(r":= (\d+)", data)][:2]
            tests = re.findall(rf"apply validate strip{number} angles(\d+) (\w+) (\w+)",
                               source("Interval" + number))
            size = sum(2*len(grids[g]) for _, _, g in tests)
        require(previous == Fraction(lo) and [Fraction(lo)*cert.D, Fraction(hi)*cert.D]
                == endpoints, f"{kind} {number} range")
        previous = Fraction(hi)
        require(len(tests) == int(count) and size == int(rowcount), f"{kind} {number} sizes")
        knots += len(tests)
        rows += size
    require(previous == Fraction(1,2), "join with the analytic proof")
    require(knots == 104 and rows == 3086 and "104&3,086" in printed, "printed totals")
    require(f"{knots+more_knots}positiveknotsand{rows+more_rows:,}rows" in printed, "grand totals")
    print(f"Checked the main statements, {len(LINKS)} Lean references and sixteen intervals in N18.tex.")
    cert.main()
    ext.main()
    cpl.main()
    print(f"Total for the paper is {knots+more_knots} positive knots and {rows+more_rows:,} rows.")


def check_pdf(pdf):
    require(len(pdf.pages) == 16, "page count")
    pages = [compact(p.extract_text()) for p in pdf.pages]
    require("3/5≤p<1" in pages[0] and "1/2<p<3/5" in pages[15], "printed range")
    for kind, j, l, h, n, rows in TABLE:
        tag = ("E" if kind == "band" else "") + j
        require(f"{tag}[{l},{h}]{n}{rows}" in pages[6], f"printed interval {tag}")
    for _, j, l, h, n, rows in COUPLED:
        require(f"C{j}[{l},{h}]{n}{rows}" in pages[11], f"printed interval C{j}")
    urls = set()
    for page in pdf.pages:
        for annot in page.get("/Annots", []):
            action = annot.get_object().get("/A")
            if action:
                urls.add(str(action.get_object().get("/URI")))
    require(f"{REPO}/tree/{PIN}" in urls, "PDF commit link")
    for mod, num, _ in LINKS:
        require(f"{REPO}/blob/{PIN}/N18/{mod}.lean#L{num}" in urls, f"PDF reference to {mod}:{num}")


if __name__ == "__main__":
    main()
