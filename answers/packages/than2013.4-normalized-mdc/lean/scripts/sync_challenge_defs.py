#!/usr/bin/env python3
"""Generate/check Palomar statements with shared, theorem-free canonical definitions."""
from pathlib import Path
import argparse
import re

ROOT = Path(__file__).resolve().parents[1]
TARGETS = {
    "Main": ["universal_witness", "true_minimizer_iff", "rival_minimizer_iff",
             "normalization_expands", "normalization_strictly_expands"],
    "Correction": ["corrected_cat_minimizer_iff", "corrected_bal_minimizer_iff"],
    "Uniqueness": ["shape_weight_classification"],
    "Statistical": ["corrected_caterpillar_iid", "corrected_balanced_iid",
                    "weighted_eventually_prefers_rival"],
}

# Pass every explicit theorem argument. In the consistency theorems, X and Y
# occur only in hypotheses, so `apply ... <;> assumption` can unify them with
# the same branch parameter before reaching the categorical-law hypothesis.
PROOF_ARGUMENTS = {
    "universal_witness": "a b ha hb",
    "true_minimizer_iff": "X Y a b hX hX1 hY hY1 ha hb",
    "rival_minimizer_iff": "X Y a b hX hX1 hY hY1 ha hb",
    "normalization_expands": "X Y hX hX1 hY hY1 hs",
    "normalization_strictly_expands": "",
    "corrected_cat_minimizer_iff": "X Y hX0 hX1 hY0 hY1 s",
    "corrected_bal_minimizer_iff": "X Y hX0 hX1 hY0 hY1 s",
    "shape_weight_classification": "a b c ha hb",
    "corrected_caterpillar_iid": "μ G hG hindep hident X Y hX0 hX1 hY0 hY1 hlaw",
    "corrected_balanced_iid": "μ G hG hindep hident X Y hX0 hX1 hY0 hY1 hlaw",
    "weighted_eventually_prefers_rival": "μ G hG hindep hident hlaw a b ha hb",
}


def render():
    # The Challenge imports exactly the same definition objects as the proof
    # modules, avoiding structural mismatches from re-elaboration. The local
    # dependency closure is checked below and may contain no result declarations.
    check_definition_modules()
    namespace = ("namespace NormalizedMDCChallenge\nopen NormalizedMDC\n"
                 "open MeasureTheory ProbabilityTheory Filter Finset\nopen scoped Topology\n\n")
    challenge = ("module\n\npublic import NormalizedMDC.CriterionDefs\n"
                 "public import Mathlib.Probability.StrongLaw\n"
                 "public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure\n\n"
                 "@[expose] public section\n\n" + namespace)
    solution = ("module\n\npublic import NormalizedMDC.Main\npublic import NormalizedMDC.Correction\npublic import NormalizedMDC.Uniqueness\npublic import NormalizedMDC.Statistical\n\n@[expose] public section\n\n"
                + namespace)
    for module, names in TARGETS.items():
        source = (ROOT / f"NormalizedMDC/{module}.lean").read_text()
        for name in names:
            match = re.search(r"^theorem " + re.escape(name) + r"\b[\s\S]*? := by", source, re.M)
            if not match:
                raise ValueError(f"Cannot find theorem {name}")
            signature = match.group()
            challenge += signature + "\n  sorry\n\n"
            proof = f"exact NormalizedMDC.{name} {PROOF_ARGUMENTS[name]}".rstrip()
            solution += signature + f"\n  {proof}\n\n"
    challenge += "end NormalizedMDCChallenge\n"
    solution += "end NormalizedMDCChallenge\n"
    return {"Challenge.lean": challenge, "Solution.lean": solution}


def check_definition_modules():
    """Keep the shared local dependency closure independent of mathematical proofs."""
    expected = {
        "Defs": set(),
        "CriterionDefs": {"Defs"},
    }
    for module, dependencies in expected.items():
        source = strip_comments((ROOT / f"NormalizedMDC/{module}.lean").read_text())
        forbidden = re.search(r"\b(?:sorry|admit|axiom|opaque|theorem|lemma)\b", source)
        if forbidden:
            raise ValueError(f"Forbidden token {forbidden.group()} in canonical definition module {module}")
        imports = set(re.findall(r"^\s*(?:public\s+)?import NormalizedMDC\.(\w+)\s*$",
                                 source, re.M))
        if imports != dependencies:
            raise ValueError(f"Unexpected local imports in {module}: {sorted(imports)}")


def strip_comments(source):
    """Remove Lean line comments and nested block comments, retaining line breaks."""
    out = []
    i = 0
    depth = 0
    line_comment = False
    in_string = False
    escaped = False
    while i < len(source):
        pair = source[i:i+2]
        ch = source[i]
        if depth:
            if pair == "/-":
                depth += 1
                i += 2
            elif pair == "-/":
                depth -= 1
                i += 2
            else:
                out.append("\n" if ch == "\n" else " ")
                i += 1
        elif line_comment:
            out.append("\n" if ch == "\n" else " ")
            line_comment = ch != "\n"
            i += 1
        elif in_string:
            out.append(ch)
            if escaped:
                escaped = False
            elif ch == "\\":
                escaped = True
            elif ch == '"':
                in_string = False
            i += 1
        elif pair == "/-":
            out.append(" ")
            depth = 1
            i += 2
        elif pair == "--":
            out.append(" ")
            line_comment = True
            i += 2
        else:
            out.append(ch)
            in_string = ch == '"'
            i += 1
    if depth:
        raise ValueError("Unterminated Lean block comment")
    return "".join(out)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    dest = ROOT / "palomar/NormalizedMDC"
    for name, text in render().items():
        path = dest / name
        if args.check:
            if not path.exists() or path.read_text() != text:
                raise SystemExit(f"Out of sync: {path}")
        else:
            path.write_text(text)
    print("Palomar theorem statements match; shared definitions have a proof-independent local dependency closure.")


if __name__ == "__main__":
    main()
