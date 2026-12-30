"""Replay Comparator on fresh exports from a trusted local Lake build."""

import json
import re
import subprocess
import sys
from pathlib import Path
from tempfile import TemporaryDirectory

root = Path(__file__).resolve().parents[1]
lean = Path(sys.argv[1]).resolve() if len(sys.argv) > 1 else root / "lean"
pal = lean / "palomar/IndependentSwitching"
config = json.loads((pal / "comparator.json").read_text())
sysroot = Path(
    subprocess.check_output(["lean", "--print-prefix"], cwd=lean, text=True).strip()
)
source = (sysroot / "src/lean/lake/Lake/CLI/Check.lean").read_text()
primitives = source.split("def primitiveTargets")[1].split("def builtinTargets")[0]
targets = ["Quot", "Quot.mk", "Quot.lift", "Quot.ind"] + config["theorem_names"]
targets += config["permitted_axioms"]
targets += re.findall(
    r"\x60\x60([\w.]+)",
    "\n".join(line.split("--")[0] for line in primitives.splitlines()),
)
config.pop("enable_nanoda", None)
config["external_kernels"] = {
    "nanoda": [str(sysroot / "bin/nanoda_bin")],
    "con-ron": [str(sysroot / "bin/con-ron"), "--verified", "--jobs=2"],
}


def run(*args, **kwargs):
    subprocess.run(["lake", "env", *args], cwd=lean, check=True, **kwargs)


if __name__ == "__main__":
    run("lean", "scripts/Audit.lean")
    scratch = lean / ".lake" / "compare"
    scratch.mkdir(parents=True, exist_ok=True)
    with TemporaryDirectory(dir=scratch) as folder:
        path = Path(folder)
        (path / "config.json").write_text(json.dumps(config))
        for kind in ("challenge", "solution"):
            with (path / kind).open("xb") as output:
                run(
                    "leanexport",
                    config[kind + "_module"],
                    "--",
                    *targets,
                    stdout=output,
                )
        run(
            "lake",
            "comparator",
            f"--config={path}/config.json",
            f"--challenge-from-export={path}/challenge",
            f"--solution-from-export={path}/solution",
        )
