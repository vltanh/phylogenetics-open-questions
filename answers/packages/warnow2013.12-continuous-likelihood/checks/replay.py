"""Audit all local declarations and replay fresh comparison exports in separate kernels."""

import argparse
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory
import tomllib

CON_RON = "ef7244959fe53aa85dfab5ce08ae0d53c3830f24258871620c8c10957287d5de"


def find_checker(prefix, override):
    elan = Path.home() / ".elan/toolchains/leanprover--lean4---v4.37.1/bin/con-ron"
    for path in ([override] if override else [prefix / "bin/con-ron", elan]):
        if path.is_file() and sha256(path.read_bytes()).hexdigest() == CON_RON:
            return path.resolve()
    raise SystemExit(f"Supply --con-ron with the verified executable of SHA-256 {CON_RON}")


def replay(project, scratch, override):
    def run(*args, **options):
        return subprocess.run(args, cwd=project, check=True, **options)

    prefix = Path(run("lean", "--print-prefix", text=True, capture_output=True).stdout.strip())
    verifier = find_checker(prefix, override)
    name = tomllib.loads((project / "lakefile.toml").read_text())["name"]
    target = project / "palomar" / name
    config = json.loads((target / "comparator.json").read_text())
    run("lake", "env", "lean", "scripts/Audit.lean")
    implementation = (prefix / "src/lean/lake/Lake/CLI/Check.lean").read_text()
    block = implementation.split("def primitiveTargets", 1)[1].split("def builtinTargets", 1)[0]
    primitives = re.findall(r"\x60\x60([\w.]+)", re.sub(r"--[^\n]*", "", block))
    assert "Nat" in primitives and "String" in primitives
    declarations = ["Quot", "Quot.mk", "Quot.lift", "Quot.ind", *config["theorem_names"],
                    *config["permitted_axioms"], *primitives, *config["definition_names"]]
    config.pop("enable_nanoda")
    config["external_kernels"] = {
        "nanoda": [str(prefix / "bin/nanoda_bin")],
        "con-ron": [str(verifier), "--verified", "--jobs=2"],
    }
    scratch.mkdir(parents=True, exist_ok=True)
    with TemporaryDirectory(dir=scratch, prefix="replay-") as folder:
        settings = Path(folder) / "kernels.json"
        settings.write_text(json.dumps(config))
        args = ["lake", "env", "lake", "comparator", f"--config={settings}"]
        for role in ("challenge", "solution"):
            filename = Path(folder) / role
            with filename.open("xb") as data:
                run("lake", "env", "leanexport", config[f"{role}_module"],
                    "--", *declarations, stdout=data)
            args.append(f"--{role}-from-export={filename}")
        run(*args)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("project", type=Path, nargs="?",
                        default=Path(__file__).resolve().parents[1] / "lean")
    parser.add_argument("--scratch", type=Path,
                        default=Path.home() / ".local/state/agent-scratch/ContinuousLikelihood")
    parser.add_argument("--con-ron", type=Path)
    args = parser.parse_args()
    replay(args.project.resolve(), args.scratch.resolve(), args.con_ron)
