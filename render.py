# /// script
# requires-python = ">=3.11"
# dependencies = ["pypdf", "reportlab", "fonttools"]
# ///
"""Rebuild the typeset note with Tectonic, ReportLab and pypdf. Run from project root."""

from argparse import ArgumentParser
from datetime import datetime, timezone
from io import BytesIO
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from pypdf import PdfReader, PdfWriter
from reportlab.lib.colors import HexColor
from reportlab.pdfgen import canvas

from check_paper import check_pdf


def page_marks(index, section, count):
    stream = BytesIO()
    page = canvas.Canvas(stream, pagesize=(612, 792), invariant=1)
    page.setFont("Helvetica-Bold", 9)
    page.setFillColor(HexColor("#006A68"))
    page.drawString(72, 749, "N18     /     QUANTUM CORRELATIONS")
    page.setFillColor(HexColor("#435E6A"))
    page.setFont("Helvetica", 9)
    page.drawRightString(540, 749, section)
    page.setLineWidth(0.65)
    page.setStrokeColor(HexColor("#A5BBB9"))
    for y in [740, 62]:
        page.line(72, y, 540, y)
    page.drawString(72, 45, "One bit for partially entangled qubit pairs")
    page.drawRightString(540, 45, f"{index}   /   {count}")
    page.save()
    return PdfReader(stream).pages[0]



def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="compare the checked-in PDF with a fresh build")
    args = parser.parse_args()
    epoch = int(datetime(2026, 12, 19, tzinfo=timezone.utc).timestamp())
    with TemporaryDirectory() as work:
        subprocess.run(["tectonic", "N18.tex", "--outdir", work], check=True,
                       env=dict(os.environ, SOURCE_DATE_EPOCH=str(epoch)))
        pdf = PdfReader(BytesIO((Path(work) / "N18.pdf").read_bytes()))
    titles = [
        "Result and model", "Projective settings and compactness", "Steering and selection",
        "Proposal laws", "Small and large cuts", "Spherical bounds",
        "Certificate data", "Arithmetic checks",
        "Coupled offers", "The two cut coordinates", "Cap and convexity bounds",
        "Coupled certificates", "Analytic overlap", "Clipped projections", "The upper range", "Scope and verification",
    ]
    writer = PdfWriter()
    for i, (page, title) in enumerate(zip(pdf.pages, titles, strict=True), 1):
        writer.add_page(page).merge_page(page_marks(i, title, len(titles)))
        writer.add_outline_item(title=title, page_number=i - 1)
    writer.add_metadata({
        "/Title": pdf.metadata.title, "/Author": pdf.metadata.author,
        "/Subject": "Partial progress on Open Quantum Problems N18",
    })
    out = Path("output/pdf/N18.pdf")
    data = BytesIO()
    writer.write(data)
    built = PdfReader(BytesIO(data.getvalue()))
    check_pdf(built)
    if args.check:
        reference = PdfReader(out)
        check_pdf(reference)
        for i, (left, right) in enumerate(zip(reference.pages, built.pages, strict=True), 1):
            if (left.extract_text() != right.extract_text() or left.mediabox != right.mediabox
                    or left.get_contents().get_data() != right.get_contents().get_data()):
                raise SystemExit(f"Typeset text or drawing commands changed on page {i}")
        print("Checked all sixteen pages and their Lean links against a fresh build.")
    else:
        out.parent.mkdir(parents=True, exist_ok=True)
        out.write_bytes(data.getvalue())
        print(f"Wrote {out}")


if __name__ == "__main__":
    main()
