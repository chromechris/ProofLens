"""Render a proof document (and its explanations, if any) as one self-contained HTML page."""
from __future__ import annotations

import json
from pathlib import Path

from . import conventions, linebreaks, safely
from .accuracy import WRONG, caution
from .model import Document

TEMPLATE = Path(__file__).with_name("viewer.html")


def _source_segments(doc: Document) -> list[list[list]]:
    """Split each source line into [text, node id or None] runs.

    Each character belongs to the innermost proof node that covers it, so the
    viewer can light up exactly the text of a step.
    """
    spans = []  # (start, end, depth, id)
    for thm in doc.theorems:
        if thm.root is None:
            continue
        for n in thm.root.walk():
            spans.append((n.start, n.end, n.id.count("."), n.id))

    lines = []
    for i, line in enumerate(doc.source.lines, 1):
        here = [s for s in spans if s[0][0] <= i <= s[1][0]]
        segs: list[list] = []
        for col, ch in enumerate(line):
            best, depth = None, -1
            for start, end, d, nid in here:
                if start <= (i, col) < end and d > depth:
                    best, depth = nid, d
            if segs and segs[-1][1] == best:
                segs[-1][0] += ch
            else:
                segs.append([ch, best])
        lines.append(segs)
    return lines


KATEX_CDN = "https://cdnjs.cloudflare.com/ajax/libs/KaTeX/0.16.9"


def _headings(node: dict) -> list:
    return [h["text"] for h in node["headings"]] + [x for child in node["children"] for x in _headings(child)]


def render(doc: Document, explanations: dict | None, out_path: Path, pending: bool = False,
           katex_base: str = KATEX_CDN, app: dict | None = None) -> str:
    """`pending` marks a page shown while explanations are still being written.
    `katex_base` is where the page loads its maths renderer from: the public CDN for
    a standalone file, or the app's own bundled copy. `app` is given by the desktop app
    alone: which readings are waiting to be written, and which one is being written now.
    The page then offers to explain a proof, which a standalone file cannot do.
    Returns the page's data as JSON: a page that is open takes its updates from that."""
    explanations = explanations or {}
    used = {l for t in doc.theorems if t.root for n in t.root.walk() for l in n.lemmas}
    theorems = [t.to_json() for t in doc.theorems]
    data = {
        "file": Path(doc.file).name,
        "lean": doc.environment or f"Lean {doc.lean_version}",
        "model": explanations.get("model"),
        "pending": pending,
        "source": _source_segments(doc),
        "theorems": theorems,
        "consts": {k: v for k, v in doc.consts.items() if k in used},
        "explanations": explanations.get("theorems", {}),
        "failed": explanations.get("failed", {}),
        "conventionsHead": conventions.HEAD,
        # Long formulas, with more places to go on in the next line: only the drawing takes them, a copied text does not.
        "breaks": linebreaks.changed([explanations.get("theorems", {}), [t["conventions"] for t in theorems],
                                      [_headings(t["root"]) for t in theorems if t["root"]]]),
        "caution": {reader: caution(reader, explanations.get("model")) for reader in WRONG},
        "app": app,
    }
    blob = json.dumps(data, ensure_ascii=False).replace("</", "<\\/")
    html = TEMPLATE.read_text(encoding="utf-8")
    html = html.replace("__KATEX__", katex_base)
    html = html.replace("__TITLE__", Path(doc.file).name).replace("__DATA__", blob)
    out_path.parent.mkdir(parents=True, exist_ok=True)
    safely.write_text(out_path, html, last=False)
    return blob
