"""Cross-check the paper with the Lean formalization, then rerun both certificates.

This file needs only Python's standard library. The optional PDF verification
in render.py also calls check_pdf on the checked-in and freshly built files.
"""

from fractions import Fraction
from pathlib import Path
import re
import unicodedata

import check_intervals as cert
import check_extension as ext


BASE = Path(__file__).resolve().parent
TEX = (BASE / "N18.tex").read_text(encoding="utf-8")
PIN = "a31927b3911eddca0e355c0870b3f7afa9a2700b"
REPO = "https://github.com/Kuprel/oqm-n18"
LINKS = re.findall(r"\\src\{([\w/]+)\}\{(\d+)\}\{([\w.]+)\}", TEX)
TABLE = re.findall(
    r"\\(band|strip)row\{(\d+)\}\{\[(\d+\.\d+),(\d+\.\d+)\]\}\{(\d+)\}\{(\d+)\}", TEX
)


def require(condition, detail):
    if not condition:
        raise ValueError(f"Manuscript mismatch in {detail}")


def compact(s):
    return "".join(unicodedata.normalize("NFC", s).split())


def source(name):
    return (cert.ROOT / (name + ".lean")).read_text(encoding="utf-8")


def check_text_and_links(printed):
    require(f"{REPO}/blob/{PIN}/N18/" in TEX and f"{REPO}/tree/{PIN}" in TEX, "proof pin")
    require(len(LINKS) == 68, "number of Lean references")
    for mod, number, name in LINKS:
        line = source(mod).splitlines()[int(number)-1]
        require(re.match(r"^(?:theorem|def|structure|abbrev) " + re.escape(name) + r"\s", line),
                f"{mod} line {number}, {name}")
    require(compact(r"For every \(5/8\le p<1\)") in printed, "theorem")
    require("1/2<p<5/8" in printed and "0.625" in printed, "open interval")
    result = compact(source("Extension/Result"))
    require("theoremfive_eighths_projective{p:ℝ}(hp:5/8≤p)(hq:p<1):Quantum.ProjectiveOneBitp:="
            in result, "projective statement")
    require("Question↔∀p:ℝ,1/2<p→p<5/8→OneBitp" in result, "remaining interval")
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


def main():
    printed = compact(TEX)
    check_text_and_links(printed)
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
    print(f"Checked the main statements, {len(LINKS)} Lean references and eleven intervals in N18.tex.")
    cert.main()
    ext.main()


def check_pdf(pdf):
    require(len(pdf.pages) == 12, "page count")
    pages = [compact(p.extract_text()) for p in pdf.pages]
    require("5/8≤p<1" in pages[0] and "1/2<p<5/8" in pages[11], "printed range")
    for kind, j, l, h, n, rows in TABLE:
        tag = ("E" if kind == "band" else "") + j
        require(f"{tag}[{l},{h}]{n}{rows}" in pages[6], f"printed interval {tag}")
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
