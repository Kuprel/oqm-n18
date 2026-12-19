"""Check the statements, line references and certificate table in N18.tex.

Only the standard library is needed for the source check. The optional PDF
comparison in render.py also calls check_pdf on both copies of the paper.
"""

from fractions import Fraction
from pathlib import Path
import re
import unicodedata

import check_intervals as cert


BASE = Path(__file__).resolve().parent
TEX = (BASE / "N18.tex").read_text(encoding="utf-8")
PIN = "9082cf3fa4d707a97e18838f02d927606045b373"
REPO = "https://github.com/Kuprel/oqm-n18"
LINKS = re.findall(r"\\src\{(\w+)\}\{(\d+)\}\{([\w.]+)\}", TEX)
TABLE = re.findall(r"\\striprow\{(\d+)\}\{\[(\d+\.\d+),(\d+\.\d+)\]\}\{(\d+)\}\{(\d+)\}", TEX)


def require(condition, detail):
    if not condition:
        raise ValueError(f"Manuscript mismatch in {detail}")


def compact(s):
    return "".join(unicodedata.normalize("NFC", s).split())


def source(name):
    return (cert.ROOT / (name + ".lean")).read_text(encoding="utf-8")


def main():
    require(f"{REPO}/blob/{PIN}/N18/" in TEX, "source pin")
    require(len(LINKS) >= 35, "missing source links")
    for mod, number, name in LINKS:
        line = source(mod).splitlines()[int(number)-1]
        require(re.match(r"^(?:theorem|def|structure|abbrev) " + re.escape(name) + r"\s", line),
                f"{mod} line {number}, {name}")
    printed = compact(TEX)
    require(r"For every \(13/20\le p<1\)".replace(" ", "") in printed, "theorem")
    require(r"1/2<p<13/20" in printed, "open interval")
    statement = compact(source("CertifiedRange"))
    require("theoremcertified_projective{p:ℝ}(h:13/20≤p)(hq:p<1):Quantum.ProjectiveOneBitp:=" in statement,
            "projective statement")
    require("Question↔∀p:ℝ,1/2<p→p<13/20→OneBitp" in statement, "remaining interval")
    require("theoremmaximally_entangled_projective:Quantum.ProjectiveOneBit(1/2):=" in
            compact(source("Maximal")), "endpoint")
    require("theoremthree_quarters{p:ℝ}(h:3/4≤p)(hq:p<1):OneBitp:=" in
            compact(source("AnalyticRange")), "analytic theorem")
    grids = cert.polygons()
    require([int(r[0]) for r in TABLE] == list(range(7, 0, -1)), "strip numbers")
    knots = rows = 0
    for number, lo, hi, count, rowcount in TABLE:
        data = re.search(rf"def strip{number} : Strip where(.*?)norm_num", cert.DATA, re.S)[1]
        edges = [int(v) for v in re.findall(r":= (\d+)", data)]
        require([Fraction(lo)*cert.D, Fraction(hi)*cert.D] == edges[:2], f"strip {number} range")
        src = source("Interval" + number)
        tests = re.findall(rf"apply validate strip{number} angles(\d+) (\w+) (\w+)", src)
        size = sum(2*len(grids[g]) for _, _, g in tests)
        require(len(tests) == int(count) and size == int(rowcount), f"strip {number} sizes")
        knots += len(tests)
        rows += size
        if number == "7":
            values = [Fraction(x, cert.D) for x in edges[2:]]
            dr = [Fraction(int(x), cert.D) for x in re.findall(r"(\d+)/1000000", data)]
            for x in values+dr:
                digits = int(x * cert.D)
                decimal = f"{digits // cert.D}.{digits % cert.D:06d}".rstrip("0")
                require(decimal in printed, f"strip 7 parameter {x}")
            points = re.findall(r"\(knot D (\d+) (\d+) (\d+)\).Valid p", src)
            require(points[0] == ("19000", "165130", "2000") and
                    "(0.019,0.16513,0.002)" in printed, "first knot")
            require(points[-1][0] == "850000" and "a=0.85" in printed, "last knot")
            n, z, t = tests[0]
            require(f"n={n}" in printed and f"{len(grids[z])}latitudevertices" in printed
                    and f"{len(grids[t])}directionvertices" in printed, "example grid")
    require(knots == 57 and rows == 1460 and "57&1,460" in printed, "printed totals")
    print(f"Checked the main statements, {len(LINKS)} Lean references and seven strips in N18.tex.")
    cert.main()


def check_pdf(pdf):
    require(len(pdf.pages) == 10, "page count")
    pages = [compact(p.extract_text()) for p in pdf.pages]
    require("13/20≤p<1" in pages[0] and "1/2<p<13/20" in pages[9], "printed range")
    for j, l, h, n, rows in TABLE:
        require(f"{j}[{l},{h}]{n}{rows}" in pages[5], f"printed strip {j}")
    urls = set()
    for page in pdf.pages:
        for annot in page.get("/Annots", []):
            action = annot.get_object().get("/A")
            if action:
                urls.add(str(action.get_object().get("/URI")))
    for mod, num, _ in LINKS:
        require(f"{REPO}/blob/{PIN}/N18/{mod}.lean#L{num}" in urls, f"PDF reference to {mod}:{num}")


if __name__ == "__main__":
    main()
