"""Rebuild the paper with the pinned versions in requirements.txt."""
from io import BytesIO
from pathlib import Path
import re

import typst
from pypdf import PdfReader, PdfWriter
from reportlab.lib.colors import HexColor
from reportlab.pdfgen.canvas import Canvas


HERE = Path(__file__).resolve().parent
OUT = HERE.parent
INK = "#192732"
GREY, RULE = "#465D68", "#B8CBD1"
WIDTH, HEIGHT = 612, 792
MARGIN = 76.32


def label(c, x, y, text, size=8.6, color=GREY, font="Helvetica", align="left"):
    c.setFont(font, size)
    c.setFillColor(HexColor(color))
    {"left": c.drawString, "right": c.drawRightString,
     "center": c.drawCentredString}[align](x, y, text)


def line(c, x, y, x2, y2, color=RULE, width=.5):
    c.setStrokeColor(HexColor(color))
    c.setLineWidth(width)
    c.line(x, y, x2, y2)


def page_furniture(c, i, n, short, subject):
    if i > 1:
        label(c, MARGIN, 754, short, 8.1, INK, "Helvetica-Bold")
        label(c, WIDTH-MARGIN, 754, subject, 8.1, GREY, align="right")
        line(c, MARGIN, 745, WIDTH-MARGIN, 745)
    line(c, MARGIN, 48, WIDTH-MARGIN, 48)
    label(c, MARGIN, 32, "27 December 2026", 8.3)
    if n > 1:
        label(c, WIDTH-MARGIN, 32, f"{i} / {n}", 8.3, INK, align="right")


def render(name, filename, pages, short, subject):
    source = HERE / (name+".typ")
    # Typst parses T_j^b(x) as T_j^{b(x)}. Require explicit grouping even
    # for intentional function-valued scripts, e.g. S_d^(bb(R))(rho).
    for number, line_text in enumerate(source.read_text().splitlines(), 1):
        if re.search(r"\bsqrt\s", line_text):
            raise ValueError(f"{source.name}:{number}: use sqrt(...) for a radical")
        match = re.search(r"[_^][A-Za-z]+\(", line_text)
        if match:
            raise ValueError(f"{source.name}:{number}: group the script at {match[0]}")
    body = typst.compile(str(source), root=str(HERE), timestamp=1798329600,
                         ignore_system_fonts=True, pdf_tags=False)
    base = PdfReader(BytesIO(body))
    assert len(base.pages) == pages, (name, len(base.pages))
    stream = BytesIO()
    c = Canvas(stream, pagesize=(WIDTH, HEIGHT), invariant=True, pageCompression=1)
    for i in range(1, pages+1):
        page_furniture(c, i, pages, short, subject)
        c.showPage()
    c.save()
    overlay = PdfReader(BytesIO(stream.getvalue()))
    writer = PdfWriter(clone_from=base)
    for i, page in enumerate(writer.pages):
        page.merge_page(overlay.pages[i])
        page.compress_content_streams()
    writer.add_metadata({"/Creator": "Typst, ReportLab and pypdf", "/Subject": subject})
    pdf = BytesIO()
    writer.write(pdf)
    check = PdfReader(pdf)
    assert check.metadata.title and len(check.pages) == pages
    assert check.metadata.author == "Daniel Campagnoli"
    assert all(len(page.extract_text()) > 220 for page in check.pages)
    OUT.mkdir(parents=True, exist_ok=True)
    (OUT/filename).write_bytes(pdf.getvalue())
    print(f"{filename}: {pages} pages, {len(pdf.getvalue()):,} bytes")


if __name__ == "__main__":
    render("power-sums", "power-sums.pdf", 16,
           "Power sums", "Components and regular sequences")
    render("power-sums-brief", "power-sums-brief.pdf", 1,
           "Power sums brief", "The four-variable power sum problem")
