"""Synchronize the registered Challenge and Solution signatures."""

from argparse import ArgumentParser
import json
from pathlib import Path
import re


CALLS = {
    "read_two": "w hw E S hE hS",
    "cyclic_loss_bound": "likelihood pairs weights hl hp hc hw",
    "drop_heaviest_factor": "hm weights",
    "cyclic_likelihood_factor": "hm likelihood pairs weights chosenCost rootCost hroot hl hp hc hw hpath",
    "forced_internal_likelihood": "T p x assignment hleaf hforced",
}
LEAN = Path(__file__).resolve().parents[1] / "lean"
NAMESPACE = "LikelihoodMSTChallenge"


def synchronize(write):
    library = (LEAN / "LikelihoodMST/Results.lean").read_text()
    targets = LEAN / "palomar/LikelihoodMST"
    names = [f"{NAMESPACE}.{name}" for name in CALLS]
    config = json.loads((targets / "comparator.json").read_text())
    manifest = json.loads((targets / "formalization.yaml").read_text())
    if names != config["theorem_names"] or names != [x["lean"] for x in manifest["alignment"]["statements"]]:
        raise ValueError("The Palomar manifests must list the verified declarations in source order")

    for module in ("Challenge", "Solution"):
        dependency = "Model" if module == "Challenge" else "Results"
        sections = [
            f"import LikelihoodMST.{dependency}",
            "open LikelihoodMST\nopen scoped BigOperators",
            f"namespace {NAMESPACE}",
        ]
        for name, arguments in CALLS.items():
            declaration = re.search(rf"^theorem {name}\b.*? := by", library, re.MULTILINE | re.DOTALL)
            if declaration is None:
                raise ValueError(f"No library declaration for {name}")
            proof = "sorry" if module == "Challenge" else f"exact LikelihoodMST.{name} {arguments}"
            sections.append(f"{declaration.group()}\n  {proof}")
        sections.append(f"end {NAMESPACE}")
        source = "\n\n".join(sections) + "\n"
        path = targets / f"{module}.lean"
        if write:
            path.write_text(source)
        elif path.read_text() != source:
            raise ValueError(f"Generated declaration mismatch in {path}")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    synchronize(parser.parse_args().write)
