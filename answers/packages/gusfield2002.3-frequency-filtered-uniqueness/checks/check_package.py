"""Validate pinned dependencies, metadata, theorem exports and the proof map."""

import json
import re
import subprocess
import sys
from pathlib import Path

import jsonschema
import yaml

ROOT = Path(__file__).resolve().parents[1]
LEAN = ROOT / "lean"
PAL = LEAN / "palomar/FrequencyUniqueness"
CHECKS = ROOT / "checks"


def load(path):
    return json.loads(path.read_text())


def run(script, *args):
    subprocess.run([sys.executable, "-B", str(CHECKS / script), *args], check=True)


def check_modules(targets):
    audit = (LEAN / "scripts/Audit.lean").read_text()
    modules = {}
    for path in LEAN.rglob("*.lean"):
        if ".lake" in path.parts or path in (
            PAL / "Challenge.lean",
            LEAN / "scripts/Audit.lean",
        ):
            continue
        code = path.read_text()
        assert code.startswith("module\n"), path
        assert not re.search(r"\b(sorry|admit|axiom|native_decide|sorryAx)\b", code), (
            path
        )
        name = ".".join(path.relative_to(LEAN).with_suffix("").parts).removeprefix(
            "palomar."
        )
        assert name not in modules
        modules[name] = code
    assert modules.keys() == set(
        re.findall(r"^import all ([\w.]+)$", audit, re.MULTILINE)
    )
    listed = audit.split("let included :")[1].split("let required :")[0]
    assert modules.keys() == set(re.findall(r"\x60([\w.]+)", listed))
    required = audit.split("let required :")[1].split("let allowed :")[0]
    assert targets == re.findall(r"\x60([\w.]+)", required)
    challenge = (PAL / "Challenge.lean").read_text()
    assert challenge.count("  sorry\n") == len(targets)
    assert "public import FrequencyUniqueness\n" in modules["FrequencyUniqueness.Solution"]
    pending = [challenge]
    seen = set()
    while pending:
        source = pending.pop()
        for unit in re.findall(
            r"^(?:public )?import (FrequencyUniqueness[\w.]*)$", source, re.MULTILINE
        ):
            assert unit.endswith("Defs") and unit in modules, unit
            assert not re.search(r"\b(theorem|lemma)\b", modules[unit]), unit
            if unit not in seen:
                pending.append(modules[unit])
                seen.add(unit)
    assert "FrequencyUniqueness.Defs" in seen
    return re.findall(r'\("([\w:]+)", \x60\x60FrequencyUniqueness\.([\w.]+)\)', audit)


def check_map(data, config):
    exports = load(CHECKS / "target-map.json")
    names = config["theorem_names"]
    assert names == ["FrequencyUniquenessChallenge." + row["target"] for row in exports]
    assert len(names) == len(set(names))
    assert [r["declaration"] for r in data["status"]["main_results"]] == names
    assert check_modules(names) == [(r["paper"], r["source"]) for r in exports]
    assert data["alignment"]["statements"] == [
        {
            "source": row["paper"],
            "lean": name,
            "module": "FrequencyUniqueness.Solution",
            "status": "formalized",
        }
        for row, name in zip(exports, names)
    ]
    paper = (ROOT / "docs/paper.tex").read_text()
    assert (ROOT / "docs/paper.pdf").read_bytes().startswith(b"%PDF-")
    assert data["project"]["name"] == re.search(r"\\title\{(.*?)\}", paper)[1]
    numbered = re.findall(
        r"\\begin\{(theorem|lemma|corollary|proposition)\}\[.*?\]\\label\{([^}]+)\}",
        paper,
    )
    labels = {
        key: f"{kind.capitalize()} {i} ({key})"
        for i, (kind, key) in enumerate(numbered, 1)
    }
    assert len(labels) == len(numbered) and labels.keys() == {
        e["paper"] for e in exports
    }
    table = ["manuscript\tmodule\tproof\tchallenge"]
    for row in sorted(exports, key=lambda e: list(labels).index(e["paper"])):
        table.append(
            "\t".join(
                (
                    labels[row["paper"]],
                    "FrequencyUniqueness." + row["module"],
                    "FrequencyUniqueness." + row["source"],
                    "FrequencyUniquenessChallenge." + row["target"],
                )
            )
        )
    assert (ROOT / "docs/theorem-map.tsv").read_text().splitlines() == table


def main():
    if not __debug__:
        raise SystemExit("Use Python with assertions enabled.")
    run("generate_palomar.py", "--check")
    data = yaml.safe_load((PAL / "formalization.yaml").read_text())
    jsonschema.validate(data, load(CHECKS / "palomar-v0.4.schema.json"))
    config = load(PAL / "comparator.json")
    status = data["status"]
    assert status["compiled"] is True
    assert data["review"]["status"] == "AI reviewed and Lean verified"
    assert data["alignment"]["verification_status"] == "Lean verified"
    assert status["sorry_count"] == status["sorry_in_definitions"] == 0
    assert status["result_status"] == status["question_status"] == "Claimed"
    assert sorted(status["axioms"]) == sorted(config["permitted_axioms"])
    manifest = load(LEAN / "lake-manifest.json")
    assert manifest["name"] == "FrequencyUniqueness"
    pins = {d["name"]: d["rev"] for d in manifest["packages"]}
    assert all(re.fullmatch(r"[a-f0-9]{40}", rev) for rev in pins.values())
    assert all(d["url"].startswith("https://github.com/") for d in manifest["packages"])
    assert f'rev = "{pins["mathlib"]}"' in (LEAN / "lakefile.toml").read_text()
    check_map(data, config)
    if (LEAN / ".lake/route_deps.tsv").exists():
        run("check_routes.py")
    print(
        "PASS package metadata, statement exports, audit coverage, proof map and dependency pins"
    )


if __name__ == "__main__":
    main()
