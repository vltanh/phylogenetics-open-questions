#!/usr/bin/env python3
"""Check the proof-independent definitions import and synchronize challenge statements.

The Challenge and library import the same theorem-free Defs module. This avoids
duplicated structures with incompatible generated recursors. Only mathematical
definitions and Mathlib imports are in that shared module. Challenge statements
are copied verbatim, in matching variable contexts; proof bodies are independent.
"""
import argparse
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
GROUPS = [
    ("Order", "", [("pair_coverage", "hb hX v")]),
    ("Origins", "variable [Fintype V]\n", [
        ("originDistance_eq", "h v w"),
        ("depth_bot", "h h0"),
        ("depth_rankGap", "hT hδ"),
        ("one_parent_origin", "h hp"),
        ("two_parent_origin", "h hpq"),
    ]),
    ("Metric", "variable {X : Set V}\n", [
        ("common_exact", "hb H hm p q"),
        ("common_close", "hb hm hG p q"),
        ("completedDistance_close", "hb hm hG p q"),
        ("ancestralSlack_close", "hb hm hG p q"),
        ("overlap_exact", "H h0 root a b hr"),
        ("overlap_close", "h0 hD root hr"),
    ]),
    ("Recovery", "variable {X : Set V}\n", [
        ("kernel_reconstruction", "hb hX hη hsep hg hG"),
    ]),
    ("Main", "variable [Fintype V] [OrderBot V] {X : Set V}\n", [
        ("tom_reconstruction", "hb hX hT hδ hε hsep hD"),
        ("observed_labels", "a"),
        ("representative_height_error", "hT hD root hr rep hrep v"),
        ("estimated_height_strictMono", "hgap hsep hH"),
        ("maximal_height_parent", "hstrict hpv hmax"),
        ("second_parent_selection", "hstrict hpq ht htp hmax"),
        ("tom_one_parent_weight_error", "hH hp hv"),
        ("tom_two_parent_weight_error", "hH hpq hv"),
        ("recovered_positive", "hw hsep he"),
    ]),
]


def statement(source, name):
    start = re.search(rf"^theorem {name}\b", source, re.M)
    assert start, name
    tail = source[start.start():]
    end = tail.find(" := by")
    if name == "observed_labels":
        end = tail.find(" := inf_idem")
    assert end >= 0, name
    return tail[:end]


def render(solution=False):
    imp = "TomCompletion.Main" if solution else "TomCompletion.Defs"
    out = [f"import {imp}\n\n", "namespace TomCompletionChallenge\n",
           "open TomCompletion\n", "variable {V : Type*} [SemilatticeInf V]\n"]
    for module, variables, entries in GROUPS:
        source = (ROOT / "TomCompletion" / f"{module}.lean").read_text()
        out += [f"\nsection {module}Statements\n", variables]
        for name, args in entries:
            body = f"exact TomCompletion.{name} {args}" if solution else "sorry"
            out += ["\n", statement(source, name), f" := by\n  {body}\n"]
        out += [f"\nend {module}Statements\n"]
    out += ["\nend TomCompletionChallenge\n"]
    return "".join(out)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    defs = (ROOT / "TomCompletion/Defs.lean").read_text()
    assert not re.search(r"^\s*(theorem|lemma|axiom)\s", defs, re.M), "Defs must contain no proof declarations"
    assert not re.search(r"\b(sorry|admit)\b", defs), "Defs must contain no proof holes"
    imports = re.findall(r"^import\s+(\S+)", defs, re.M)
    assert all(i.startswith("Mathlib.") for i in imports), "Defs must not import project proofs"
    target = ROOT / "palomar/TomCompletion"
    target.mkdir(parents=True, exist_ok=True)
    for name, solution in (("Challenge", False), ("Solution", True)):
        path = target / f"{name}.lean"
        expected = render(solution)
        if args.check:
            assert path.read_text() == expected, f"{path.name} statements drifted"
        else:
            path.write_text(expected)
    names = [f"TomCompletionChallenge.{name}" for _, _, entries in GROUPS for name, _ in entries]
    config = {
        "challenge_module": "TomCompletion.Challenge",
        "solution_module": "TomCompletion.Solution",
        "theorem_names": names,
        "definition_names": [],
        "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
        "enable_nanoda": True,
    }
    cfg = target / "comparator.json"
    if args.check:
        assert json.loads(cfg.read_text()) == config, "Comparator declarations drifted"
    else:
        cfg.write_text(json.dumps(config, indent=2) + "\n")
    print(f"PASS: theorem-free shared definitions; {len(names)} synchronized independent Challenge statements")


if __name__ == "__main__":
    main()
