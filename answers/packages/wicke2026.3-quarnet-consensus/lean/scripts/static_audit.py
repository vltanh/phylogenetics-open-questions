"""Source/package checks only. This does not execute or elaborate Lean.

Optional --schema validates the metadata with PyYAML and jsonschema.
"""
from pathlib import Path
import argparse
import hashlib
import json
import re
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import package


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--schema", type=Path)
    args = parser.parse_args()
    root = package.ROOT
    generated = package.generate()
    for path, expected in generated.items():
        assert path.read_text() == expected, f"stale generated file: {path}"
    library = sorted((root / "GallConsensus").glob("*.lean"))
    solution = package.OUT / "Solution.lean"
    challenge = package.OUT / "Challenge.lean"
    forbidden = re.compile(r"\b(sorry|sorryAx|admit|axiom|unsafe|native_decide|implemented_by)\b")
    for path in library + [solution]:
        text = package.uncomment(path.read_text())
        assert not forbidden.search(text), f"admission/unchecked construct: {path}"
        for module in re.findall(r"^(?:public )?import\s+([\w.]+)", text, re.M):
            if module.startswith("GallConsensus."):
                assert (root / (module.replace(".", "/") + ".lean")).is_file(), module
    challenge_text = package.uncomment(challenge.read_text())
    assert re.findall(r"^(?:public )?import\s+([\w.]+)", challenge_text, re.M) == [
        "GallConsensus.WordDefs", "GallConsensus.TaxonDefs", "GallConsensus.SliceDefs"]
    for path in library:
        assert f"import all GallConsensus.{path.stem}\n" in (root/"scripts/Audit.lean").read_text()
    assert len(re.findall(r"\bsorry\b", challenge_text)) == len(package.TARGETS)
    assert "Challenge" not in package.uncomment(solution.read_text()).split("\n", 1)[0]
    config = json.loads((package.OUT / "comparator.json").read_text())
    assert config["permitted_axioms"] == ["propext", "Quot.sound", "Classical.choice"]
    assert config["enable_nanoda"] is True
    manifest = json.loads((root / "lake-manifest.json").read_text())
    assert manifest["name"] == "GallConsensus"
    assert all(re.fullmatch(r"[0-9a-f]{40}", p["rev"]) for p in manifest["packages"])
    mathlib = next(p for p in manifest["packages"] if p["name"] == "mathlib")
    assert mathlib["rev"] == "31ce06eaadf4a200c0e1407c5f10953cf606b8f8"
    assert (root / "lean-toolchain").read_text().strip() == "leanprover/lean4:v4.37.0-rc1"
    schema_status = "not requested"
    if args.schema:
        import yaml
        import jsonschema
        metadata = yaml.safe_load((package.OUT / "formalization.yaml").read_text())
        jsonschema.validate(metadata, json.loads(args.schema.read_text()))
        schema_status = "official v0.4 schema: passed"
    hashes = {}
    for path in library + [challenge, solution]:
        hashes[str(path.relative_to(root))] = hashlib.sha256(path.read_bytes()).hexdigest()
    report = {
        "status": "source and package checks passed",
        "proof_modules": len(library),
        "source_theorems": sum(len(re.findall(r"^(?:private )?theorem ", package.uncomment(p.read_text()), re.M)) for p in library),
        "challenge_targets": len(package.TARGETS),
        "proof_admissions": 0,
        "custom_axiom_declarations": 0,
        "challenge_intentional_holes": len(package.TARGETS),
        "exact_generated_text_match": True,
        "immutable_dependency_pins": True,
        "metadata_schema": schema_status,
        "source_sha256": hashes,
    }
    output = root.parent / "checks" / "source-audit.json"
    output.write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps({k: v for k, v in report.items() if k != "source_sha256"}, indent=2))


if __name__ == "__main__":
    main()
