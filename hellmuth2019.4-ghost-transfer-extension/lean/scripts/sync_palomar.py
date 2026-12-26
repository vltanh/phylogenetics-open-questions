"""Flatten identical sources and replace only designated Challenge proof bodies."""
from pathlib import Path
import json
import re

LEAN = Path(__file__).resolve().parents[1]
MODULES = ["Input", "Construction", "Degrees", "Reconciliation", "Timing"]
TARGETS = ["vertical_leaf", "network_valid", "internal_path", "tip_reachable_support",
           "transfer_incomparable", "vertical_ancestry", "speciation_reconciliation",
           "arc_dated", "gene_edge_dated", "event_inside", "transfer_landing_overlap",
           "reticulation_exact", "graph_reticulation_exact", "hybrid_bound", "reconciliation_valid", "universal_extension"]


def flatten():
    blocks = []
    for module in MODULES:
        text = (LEAN / "GhostTransfer" / (module + ".lean")).read_text()
        text = re.sub(r"^import .+\n", "", text, flags=re.M)
        text = text.replace("namespace GhostTransfer\n", "namespace GhostTransferChallenge\n")
        text = text.replace("end GhostTransfer\n", "end GhostTransferChallenge\n")
        blocks.append("-- Source: GhostTransfer/" + module + ".lean\n" + text)
    return "import Mathlib\n\n" + "\n".join(blocks)


def main():
    solution = flatten()
    challenge = solution
    signature_records = []
    for name in TARGETS:
        pattern = re.compile(r"^theorem " + re.escape(name) + r"\b[\s\S]*?(?=^(?:(?:private )?(?:def|abbrev|theorem|structure|inductive) |@\[|end\b))", re.M)
        match = pattern.search(challenge)
        assert match, name
        block = match.group()
        signature = block.split(":=", 1)[0]
        signature_records.append(dict(name=name, signature=signature.strip()))
        challenge = challenge[:match.start()] + signature + ":= by\n  sorry\n\n" + challenge[match.end():]
    out = LEAN / "palomar" / "GhostTransfer"
    out.mkdir(parents=True, exist_ok=True)
    (out / "Challenge.lean").write_text(challenge)
    (out / "Solution.lean").write_text(solution)
    definitions = re.findall(r"^(?:def|abbrev|structure|inductive) ([A-Za-z0-9_]+)", solution, re.M)
    assert len(definitions) == len(set(definitions))
    config = dict(challenge_module="GhostTransfer.Challenge", solution_module="GhostTransfer.Solution",
                  theorem_names=["GhostTransferChallenge." + t for t in TARGETS],
                  definition_names=["GhostTransferChallenge." + t for t in definitions],
                  permitted_axioms=["propext", "Quot.sound", "Classical.choice"], enable_nanoda=True)
    (out / "comparator.json").write_text(json.dumps(config, indent=2)+"\n")
    (LEAN / "scripts" / "Audit.lean").write_text("import GhostTransfer.Main\n\n" +
        "\n".join("#print axioms GhostTransfer."+t for t in TARGETS)+"\n")
    (LEAN / "scripts" / "target-signatures.json").write_text(json.dumps(signature_records, indent=2)+"\n")
    print(json.dumps(dict(targets=len(TARGETS), definitions=len(definitions),
                         challenge_holes=len(re.findall(r"\bsorry\b", challenge)),
                         solution_holes=len(re.findall(r"\bsorry\b", solution)))))


if __name__ == "__main__":
    main()
