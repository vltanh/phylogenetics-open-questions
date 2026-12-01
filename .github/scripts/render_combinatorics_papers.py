#!/usr/bin/env python3
"""Rebuild papers, render every page, and report artifact hashes.

Pass --emit-base64 for explicit artifact recovery when no local executor is
available. Normal CI logs contain only metadata, warnings, and page counts.
"""
from pathlib import Path
import base64
import hashlib
import json
import re
import subprocess
import tempfile
import sys

PROJECTS = (
    "answers/packages/vaniersel2008.10-haplotype-cut-certificates",
    "answers/packages/cardona2020.3-one-component-normal",
    "answers/packages/gramm2003-consensus.33-entry-repair-equivalence",
)

def emit(path, kind, data):
    info = {"path": path, "kind": kind, "bytes": len(data),
            "sha256": hashlib.sha256(data).hexdigest()}
    if "--emit-base64" not in sys.argv:
        print("PAPER_ARTIFACT " + json.dumps(info), flush=True)
        return
    print("COMBINATORICS_ARTIFACT_BEGIN " + json.dumps(info), flush=True)
    encoded = base64.b64encode(data).decode("ascii")
    for start in range(0, len(encoded), 4096):
        print("COMBINATORICS_ARTIFACT_CHUNK " + encoded[start:start+4096], flush=True)
    print("COMBINATORICS_ARTIFACT_END", flush=True)

def main():
    for project in PROJECTS:
        docs = Path(project) / "docs"
        for _ in range(2):
            run = subprocess.run(
                ["pdflatex", "-no-shell-escape", "-interaction=nonstopmode",
                 "-halt-on-error", "-file-line-error", "paper.tex"],
                cwd=docs, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            if run.returncode:
                print(run.stdout)
                raise SystemExit(run.returncode)
        log = (docs / "paper.log").read_text(errors="replace")
        warnings = [line for line in log.splitlines()
                    if any(word in line for word in ("Warning", "Overfull", "Underfull"))]
        print("PAPER_LAYOUT " + json.dumps({"project": project, "warnings": warnings}))
        pdf = docs / "paper.pdf"
        emit(str(pdf), "pdf", pdf.read_bytes())
        with tempfile.TemporaryDirectory(prefix="paper-review-") as tmp:
            prefix = Path(tmp) / "page"
            subprocess.run(["pdftoppm", "-scale-to", "1500", "-png", str(pdf), str(prefix)],
                           check=True)
            pages = sorted(Path(tmp).glob("page-*.png"),
                           key=lambda p: int(re.search(r"-(\d+)\.png$", p.name).group(1)))
            print("PAPER_PAGES " + json.dumps({"project": project, "pages": len(pages)}))
            for page in pages:
                emit(project + "/review/" + page.name, "png", page.read_bytes())

if __name__ == "__main__":
    main()
