"""Build and check the standalone paper with the bundled Typst fonts."""

from io import BytesIO
from pathlib import Path
import re

from pypdf import PdfReader
import typst

HERE = Path(__file__).resolve().parent
SOURCE = HERE / "product-classes.typ"
OUT = HERE.parents[1] / "output/pdf" if HERE.parent.name == "manuscript" else HERE.parent
TARGET = OUT / "product-classes.pdf"
EDITION_EPOCH = 1798545600  # Fixed build time for the manuscript edition (UTC)


def build():
    # In Typst, T_j^b(x) can put the argument in the superscript.
    # Use explicit grouping for function-valued scripts, e.g. R_(w)(n).
    for number, line in enumerate(SOURCE.read_text(encoding="utf-8").splitlines(), 1):
        if re.search(r"\bsqrt\s", line):
            raise ValueError(f"{SOURCE.name}:{number}: use sqrt(...) for a radical")
        match = re.search(r"[_^][A-Za-z]+\(", line)
        if match:
            raise ValueError(f"{SOURCE.name}:{number}: group the script at {match[0]}")

    data = typst.compile(str(SOURCE), root=str(HERE), timestamp=EDITION_EPOCH,
                         ignore_system_fonts=True, pdf_standards=["a-2u"])
    doc = PdfReader(BytesIO(data))
    if doc.metadata.author != "Daniel Campagnoli" or not doc.metadata.title:
        raise ValueError("Check the paper metadata")
    if len(doc.pages) != 10 or any(len(p.extract_text()) < 220 for p in doc.pages):
        raise ValueError("Check pagination")
    if sum(isinstance(i, dict) for i in doc.outline) != 10:
        raise ValueError("Check the section bookmarks")
    OUT.mkdir(exist_ok=True, parents=True)
    TARGET.write_bytes(data)
    print(f"{TARGET.name}: {len(doc.pages)} pages, {len(data):,} bytes")


if __name__ == "__main__":
    build()
