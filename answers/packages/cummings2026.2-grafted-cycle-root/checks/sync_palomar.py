"""Check theorem signatures, Comparator order and the audit module list without writing files."""

from pathlib import Path
import json
import re

root = Path(__file__).resolve().parents[1] / "lean"
palomar = root / "palomar/TransversalRooting"
config = json.loads((palomar / "comparator.json").read_text())


def signatures(name):
    text = (palomar / f"{name}.lean").read_text()
    return re.findall(r"^theorem (\w+)([\s\S]*?) := by\n", text, re.MULTILINE)


challenge = signatures("Challenge")
if not challenge or challenge != signatures("Solution"):
    raise SystemExit("Challenge and Solution signatures differ.")
names = [f"TransversalRootingChallenge.{name}" for name, _ in challenge]
if names != config["theorem_names"] or len(set(names)) != len(names):
    raise SystemExit("Comparator targets differ from the ordered Solution declarations.")
audit = (root / "scripts/Audit.lean").read_text()
modules = {f"TransversalRooting.{p.stem}" for p in (root / "TransversalRooting").glob("*.lean")}
modules.update(["TransversalRooting", "TransversalRooting.Solution"])
if set(re.findall(r"^import all ([\w.]+)$", audit, re.MULTILINE)) != modules:
    raise SystemExit("Audit imports differ from the library and Solution modules.")
for field, expected in (("included", sorted(modules)), ("required", names)):
    row = next(line for line in audit.splitlines() if line.startswith(f"  let {field} :"))
    actual = re.findall(r"`([\w.]+)", row)
    if (sorted(actual) if field == "included" else actual) != expected:
        raise SystemExit(f"Audit declaration list differs from {field}.")
print("Signatures, target order and audit imports agree.")
