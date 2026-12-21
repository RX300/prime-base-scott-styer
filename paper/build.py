"""Typeset the mathematics with pdfLaTeX and add ReportLab running furniture."""
from __future__ import annotations
from datetime import datetime, timezone
from io import BytesIO
import os
from pathlib import Path
import subprocess

from pypdf import PdfReader, PdfWriter
from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.colors import HexColor

ROOT = Path(__file__).resolve().parents[1]
TMP = ROOT / "tmp" / "pdfs"
OUT = ROOT / "output" / "pdf" / "prime-base-scott-styer.pdf"
TITLE = "The Scott-Styer conjecture for three distinct prime bases"


def run():
    TMP.mkdir(parents=True, exist_ok=True)
    OUT.parent.mkdir(parents=True, exist_ok=True)
    env = dict(os.environ, SOURCE_DATE_EPOCH=str(int(
        datetime(2026, 12, 21, tzinfo=timezone.utc).timestamp())), FORCE_SOURCE_DATE="1")
    for _ in range(2):
        with (TMP / "typeset.log").open("w", encoding="utf-8") as log:
            subprocess.run(["pdflatex", "-halt-on-error", "-no-shell-escape",
                            "-interaction=nonstopmode", "-output-directory", str(TMP),
                            "main.tex"], check=True, env=env, cwd=ROOT / "paper",
                           stdout=log, stderr=subprocess.STDOUT)
    doc = PdfReader(TMP / "main.pdf")
    pages = len(doc.pages)
    width, height = (float(v) for v in (doc.pages[0].mediabox.width, doc.pages[0].mediabox.height))
    margin = width * 28 / 210
    layers = BytesIO()
    c = Canvas(layers, pagesize=(width, height), invariant=1)
    for i in range(1, pages+1):
        c.setStrokeColor(HexColor("#B5C6C6"))
        c.setLineWidth(.47)
        c.line(margin, height-55, width-margin, height-55)
        c.line(margin, 49, width-margin, 49)
        c.setFillColor(HexColor("#195554"))
        c.setFont("Helvetica-Bold", 8.4)
        c.drawString(margin, height-45, "NUMBER THEORY" if i == 1 else "PRIME BASES IN THE SCOTT-STYER CONJECTURE")
        c.setFont("Helvetica", 8.5)
        c.drawRightString(width-margin, height-45, "21 DEC 2026" if i == 1 else "RESEARCH PREPRINT")
        c.setFillColor(HexColor("#445C61"))
        c.setFont("Helvetica", 8.4)
        c.drawString(margin, 34, "AI-generated preprint. No independent peer review.")
        c.setFont("Helvetica-Bold", 8.4)
        c.drawRightString(width-margin, 34, f"{i}  /  {pages}")
        c.showPage()
    c.save()
    layers.seek(0)
    overlay = PdfReader(layers)
    output = PdfWriter(clone_from=doc)
    for page, furniture in zip(output.pages, overlay.pages):
        page.merge_page(furniture)
    output.add_metadata({"/Title": TITLE, "/Author": "Anonymous",
                         "/Subject": "Exponential Diophantine equations and arithmetic tensor geometry",
                         "/Creator": "pdfLaTeX and ReportLab", "/Producer": "pypdf"})
    with OUT.open("wb") as dest:
        output.write(dest)
    print(f"{OUT.name}, {pages} pages")
    for line in (TMP / "main.log").read_text(encoding="utf-8", errors="replace").splitlines():
        if "Overfull" in line or "Warning:" in line:
            print(line)


if __name__ == "__main__":
    run()
