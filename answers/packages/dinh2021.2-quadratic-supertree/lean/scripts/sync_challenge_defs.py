#!/usr/bin/env python3
"""Regenerate independent Palomar targets from the reviewed source statements.

This is a text-level reproducibility check; it does not elaborate Lean.
"""
from pathlib import Path
import argparse
import json
import re

ROOT = Path(__file__).resolve().parents[1]
TARGETS = {
    "Geometry": ["positive_cap_geometry", "negative_cap_geometry", "cap_volume",
                 "cap_volume_pos", "cap_log_separation"],
    "Scalar": ["hell_kernel_separated", "hell_kernel_le_kl", "kl_kernel_upper",
               "density_log_ratio", "density_hellinger_identity"],
    "Information": ["local_coefficient_pos", "arbitrary_direction_patch_lower",
                    "hell_integral_le_kl", "normalized_kl_identity",
                    "normalized_kl_upper", "normalizer_bound", "full_log_ratio_bound"],
    "Likelihood": ["information_from_coverage", "half_likelihood_moment_bound",
                   "mle_net_bound", "sample_net_substitution"],
    "Sharpness": ["globalize_quadratic", "two_point_error_one",
                  "active_locus_information", "square_root_information_budget",
                  "chain_budget", "chain_escape", "shell_union"],
}


def theorem_header(module, name):
    source = (ROOT / "SupertreeRate" / (module + ".lean")).read_text()
    match = re.search(r"(?m)^theorem " + re.escape(name) + r"\b", source)
    assert match, name
    end = source.index(":= by", match.start())
    header = source[match.start():end].rstrip()
    if name in ("positive_cap_geometry", "negative_cap_geometry"):
        header = header.replace("theorem " + name,
            "theorem " + name +
            " {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]", 1)
    return header


def explicit_arguments(header, name):
    """Read top-level binder groups, omitting implicit/typeclass binders."""
    text = header[len("theorem " + name):].lstrip()
    args = []
    closing = {"(": ")", "[": "]", "{": "}"}
    while text and text[0] in closing:
        opener = text[0]
        stack = [closing[opener]]
        i = 1
        while stack:
            if text[i] in closing:
                stack.append(closing[text[i]])
            elif text[i] == stack[-1]:
                stack.pop()
            i += 1
        if opener == "(":
            args.extend(text[1:i-1].split(":", 1)[0].split())
        text = text[i:].lstrip()
    assert text.startswith(":"), (name, text[:80])
    return " ".join(args)


def products():
    defs = (ROOT / "SupertreeRate" / "Defs.lean").read_text()
    opening = "\nopen scoped BigOperators RealInnerProductSpace\n\nnamespace SupertreeRateChallenge\nopen SupertreeRate\n\n"
    challenge = defs + opening
    solution = "import SupertreeRate.Main\n\nnoncomputable section\nopen MeasureTheory\n" + opening
    names = []
    for module, declarations in TARGETS.items():
        challenge += f"/- {module}: exact source statements. -/\n"
        solution += f"/- {module}: exact source statements. -/\n"
        for name in declarations:
            header = theorem_header(module, name)
            challenge += header + " := by\n  sorry\n\n"
            solution += header + " := by\n  exact SupertreeRate." + name + " " + explicit_arguments(header, name) + "\n\n"
            names.append("SupertreeRateChallenge." + name)
    challenge += "end SupertreeRateChallenge\n"
    solution += "end SupertreeRateChallenge\n"
    defnames = re.findall(r"(?m)^(?:def|abbrev) (\w+)", defs)
    comparator = {
        "challenge_module": "SupertreeRate.Challenge",
        "solution_module": "SupertreeRate.Solution",
        "theorem_names": names,
        "definition_names": [],
        "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
        "enable_nanoda": True,
    }
    audit = "import SupertreeRate.Solution\n\n" + "\n".join("#print axioms " + name for name in names) + "\n"
    base = ROOT / "palomar" / "SupertreeRate"
    return {base / "Challenge.lean": challenge, base / "Solution.lean": solution,
            base / "comparator.json": json.dumps(comparator, indent=2) + "\n",
            ROOT / "scripts" / "Audit.lean": audit}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    files = products()
    for path, content in files.items():
        if args.check:
            assert path.read_text() == content, "stale generated file: " + str(path)
        else:
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(content)
    print(json.dumps({"status": "matched" if args.check else "generated",
                      "targets": sum(map(len, TARGETS.values())), "files": len(files)}))


if __name__ == "__main__":
    main()
