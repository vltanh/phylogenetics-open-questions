"""Check the proof exports, source inventory and manuscript snapshot."""
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys
import unicodedata

if not __debug__:
    raise SystemExit("Run with Python assertions enabled")


def snapshot():
    root = Path(__file__).resolve().parents[1]
    pdf = root / "docs/paper.pdf"
    text = subprocess.check_output(["pdftotext", str(pdf), "-"]).decode("utf-8")
    text = unicodedata.normalize("NFKC", text)
    assert "??" not in text
    assert "crossover" in text and "calibration" in text
    assert re.search("localization", text)
    return {"sha256": hashlib.sha256(pdf.read_bytes()).hexdigest(),
            "source_sha256": hashlib.sha256(pdf.with_suffix(".tex").read_bytes()).hexdigest(),
            "unresolved_references": False}


if __name__ == "__main__":
    checks = Path(__file__).resolve().parent
    for name in ["check_package", "audit_sources"]:
        script = checks.parent / f"lean/scripts/{name}.py"
        subprocess.run([sys.executable, "-B", str(script)], check=True)
    assert snapshot() == json.loads((checks / "pdf_check.json").read_text())
    print("PASS manuscript snapshot")
