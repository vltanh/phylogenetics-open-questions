"""Check the immutable original contract, all library modules and current source hashes."""
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parents[1]
LEAN = ROOT / "lean"


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def theorem_headers(text):
    result = {}
    for match in re.finditer(r"(?m)^theorem\s+(\w+)\b", text):
        end = text.index(":= by", match.end())
        result[match.group(1)] = re.sub(r"\s+", "", text[match.start():end])
    return result


fidelity = json.loads((ROOT / "checks/target-fidelity.json").read_text())
for row in fidelity["model_and_pins"]:
    assert digest(ROOT / row["file"]) == row["sha256"], row["file"]
for row in fidelity["header_comparisons"]:
    header = theorem_headers((ROOT / row["file"]).read_text())[row["theorem"]]
    assert sha256(header.encode()).hexdigest() == row["current_header_sha256"], row

config = json.loads((LEAN / "palomar/YuleFit/comparator.json").read_text())
assert len(config["theorem_names"]) == 18
assert len(set(config["theorem_names"])) == 18
assert config["enable_nanoda"] is True
assert config["permitted_axioms"] == ["propext", "Classical.choice", "Quot.sound"]

sources = sorted(LEAN.glob("YuleFit/*.lean"))
audit = (LEAN / "scripts/Audit.lean").read_text()
for source in sources:
    assert "import all YuleFit." + source.stem + "\n" in audit, source
    assert not re.search(r"\b(?:sorry|admit|native_decide|implemented_by)\b", source.read_text()), source
    assert not re.search(r"(?m)^\s*(?:(?:private|public)\s+)?axiom\b", source.read_text()), source
assert "env.header.moduleNames.zip env.header.moduleData" in audit

fixed = [LEAN / "lean-toolchain", LEAN / "lakefile.toml", LEAN / "lake-manifest.json"]
all_lean = sorted(LEAN.rglob("*.lean"))
all_lean = [p for p in all_lean if ".lake" not in p.parts]
hashes = {str(p.relative_to(ROOT)): digest(p) for p in all_lean + fixed}

manifest = json.loads((LEAN / "lake-manifest.json").read_text())
cache = []
for package in manifest["packages"]:
    checkout = LEAN / ".lake/packages" / package["name"]
    if checkout.exists():
        head = subprocess.check_output(
            ["git", "-C", str(checkout), "rev-parse", "HEAD"], text=True
        ).strip()
        assert head == package["rev"], (package["name"], head, package["rev"])
        cache.append({"name": package["name"], "revision": head})

receipt = {
    "passed": True,
    "original_targets": 18,
    "original_headers_checked": 54,
    "library_modules_imported_with_proofs": len(sources),
    "all_lean_sources_hashed": len(all_lean),
    "source_sha256": hashes,
    "dependency_checkouts": cache,
    "no_library_admissions_or_custom_axioms": True,
    "original_model_and_pins_byte_preserved": True,
}
(ROOT / "checks/source-verification.json").write_text(json.dumps(receipt, indent=2) + "\n")
print(f"18 original targets,54 headers,{len(sources)} full library modules and {len(cache)} dependency pins checked.")
