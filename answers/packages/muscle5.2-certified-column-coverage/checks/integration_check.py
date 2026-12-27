#!/usr/bin/env python3
"""Independent protocol regression review; uses a deterministic fake executable.

This checks controller behavior, not MUSCLE's biological output or Lean compilation.
Pass the path to checks/converge.py as the sole command-line argument.
"""
from pathlib import Path
import json
import subprocess
import sys
import tempfile

base = Path(sys.argv[1]).resolve()
with tempfile.TemporaryDirectory(prefix="muscle-review-") as td:
    p = Path(td)
    (p / "input.fa").write_text(">x\nA\n>y\nA\n")
    fake = p / "fake-muscle.py"
    fake.write_text("#!/usr/bin/env python3\n"
                    "import sys,pathlib\n"
                    "a=sys.argv[1:]\n"
                    "s=int(a[a.index('-perturb')+1])\n"
                    "o=pathlib.Path(a[a.index('-output')+1])\n"
                    "o.write_text('>x\\nA\\n>y\\nA\\n' if s==0 else '>x\\nA-\\n>y\\n-A\\n')\n")
    fake.chmod(0o755)
    common = [sys.executable, str(base), "run", "--input", str(p / "input.fa"),
              "--muscle", str(fake), "--seed-max", "1", "--epsilon", "1/2", "--delta", "1/2"]
    for cap, name in [(100, "complete"), (20, "budget")]:
        result = subprocess.run(common + ["--outdir", str(p / name), "--max-draws", str(cap)],
                                text=True, capture_output=True, check=True)
        report = json.loads(result.stdout)
        if name == "complete":
            assert report["status"] == "certified"
            assert len(report["epochs"]) == 2
            assert len(report["draws"]) == 24
            assert report["process_invocations"] == 8
            assert report["epochs"][0]["replicates_with_unseen_columns"] == dict.fromkeys(["none", "abc", "acb", "bca"], 2)
            assert report["epochs"][0]["seen_before"] == 1
            assert report["epochs"][0]["seen_after"] == 3
            assert report["epochs"][1]["replicates_with_unseen_columns"] == dict.fromkeys(["none", "abc", "acb", "bca"], 0)
        else:
            assert report["status"] == "inconclusive-budget"
            assert report["certificate"] is None
            assert len(report["draws"]) == 8
    result = subprocess.run([sys.executable, str(base), "inspect", str(p / "complete/ensemble.efa"),
                             "--input", str(p / "input.fa")], text=True, capture_output=True, check=True)
    report = json.loads(result.stdout)
    assert report["status"] == "descriptive-only"
    assert report["certificate"] is None
    assert report["replicates"] == 28
    assert report["distinct_columns"] == 3
    mutating = p / "mutating-muscle.py"
    mutating.write_text(fake.read_text() +
                       "i=pathlib.Path(a[a.index('-align')+1])\n"
                       "i.write_text(i.read_text()+'\\n')\n")
    mutating.chmod(0o755)
    cmd = [str(mutating) if arg == str(fake) else arg for arg in common]
    result = subprocess.run(cmd + ["--outdir", str(p / "changed-input")],
                            text=True, capture_output=True)
    assert result.returncode == 2
    report = json.loads((p / "changed-input/report.json").read_text())
    assert report["status"] == "failed"
    assert report["certificate"] is None
    assert "Canonical input changed" in report["error"]
print("Independent acceptance, frozen-batch, cache, budget, old-EFA and file-integrity checks passed.")
