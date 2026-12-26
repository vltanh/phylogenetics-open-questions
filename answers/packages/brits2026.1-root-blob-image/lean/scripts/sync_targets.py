#!/usr/bin/env python3
"""Regenerate independent Palomar statements from the exact canonical sources."""
import argparse
import json
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
DEFS = ["Defs", "GraphDefs", "ContinuousDefs", "SemidirectedDefs", "PathDefs"]
# Source module, theorem name, explicit arguments, paper correspondence.
TARGETS = [
    ("Graph", "root_reachability_iff", "e", "Root-position lemma"),
    ("Channels", "kernel_sum", "a", "Stochastic kernel normalization"),
    ("Channels", "mul_strict", "ha hb", "Strictness of a two-edge product"),
    ("Semidirected", "semi_effective_strict", "h", "Lemma 2 / Theorem 5: full semidirected stochastic image necessity"),
    ("Lift", "lift_valid", "h", "Explicit stochastic lift: validity"),
    ("Lift", "lift_effective", "h", "Explicit stochastic lift: exact equality"),
    ("Semidirected", "semi_effective_image_iff", "f hf", "Theorem 5: exact semidirected stochastic effective-channel image"),
    ("Quartet", "network_reduction", "a b c d n i j k l", "Literal four-switching reduction"),
    ("Quartet", "scalar_ratio", "a b c d e", "Observable internal-channel ratio"),
    ("Quartet", "internal_unique", "ha hb hc hd he hE h", "Internal-channel uniqueness with changing pendants"),
    ("Semidirected", "semi_quartet_image_iff", "f ha hb hc hd he hf", "Theorem 5: exact semidirected stochastic quartet criterion"),
    ("Quartet", "boundary_admissible", "", "Stochastic boundary witness: admissibility"),
    ("Quartet", "boundary_not_product", "", "Stochastic boundary witness: no factorization"),
    ("Semidirected", "semi_boundary_not_network", "ha hb hc hd", "Corollary 9: semidirected K2P/K3P counterexample"),
    ("Quartet", "jc_all_realized", "ht0 ht1", "JC equality for the diamond"),
    ("Semidirected", "semi_effective_rate_strict", "b hv hc", "Lemma 6: semidirected continuous-time image necessity"),
    ("Continuous", "continuous_boundary_strict", "", "Continuous-time witness has positive entries"),
    ("Continuous", "continuous_boundary_valid", "", "Continuous-time witness is rate compatible"),
    ("ContinuousLift", "rateLift_valid", "ha hf hr", "Explicit continuous-time lift: validity"),
    ("ContinuousLift", "rateLift_compatible", "ha hf hr", "Explicit continuous-time lift: nonnegative rates"),
    ("ContinuousLift", "rateLift_effective", "ha hf hr", "Explicit continuous-time lift: exact equality"),
    ("Semidirected", "semi_continuous_image_iff", "ha hf", "Theorem 8: semidirected continuous-time K2P effective image"),
    ("Semidirected", "semi_continuous_quartet_image_iff", "ha hb hc hd he hf", "Theorem 8: semidirected continuous-time K2P quartet criterion"),
    ("Semidirected", "semi_continuous_boundary_not_network", "ha hb hc hd", "Corollary 9: semidirected continuous-time counterexample"),
    ("Semidirected", "center_is_arbitrary", "e", "Arbitrary unsplit center-channel representation"),
    ("Semidirected", "network_depends_only_on_center", "a b c d n rU rV h i j k l", "Lemma 1: independence of the central-edge encoding"),
    ("Paths", "path_coefficient_gap", "weight length bound hw hs hbound ha", "Finite-path lift: explicit contraction bound"),
    ("Paths", "path_mixture_factor", "weight length t b", "Finite-path lift: literal finite-sum factorization"),
    ("Paths", "path_lift", "weight length bound hw hs hlen hbound ha f hf", "General rational lift for finite path mixtures"),
    ("Paths", "jc_path_lift", "weight length bound hw hs hlen hbound hq0 hq1", "Universal JC lift for all finite two-terminal path mixtures"),
    ("Semidirected", "k3_rate_image_iff", "a", "Theorem 12. Exact continuous-time K3P image"),
    ("Paths", "jc_marginal", "weight q hs g", "Corollary 11. Conditioning on the exterior law"),
    ("Paths", "jc_glue", "weight length bound hw hs hlen hbound hq0 hq1 g", "Corollary 11. Exact JC lift for every exterior response"),
]


def theorem_header(src, name):
    """Read through the top-level proof assignment, preserving nested `:=`.

    This is a deliberately small lexer for this package's theorem
    declarations, not a general Lean parser. Record updates, binder defaults,
    nested tactic terms, comments and string literals may contain assignments.
    """
    match = re.search(r"^theorem " + re.escape(name) + r"\b", src, re.M)
    if match is None:
        raise ValueError(f"missing theorem {name}")
    start = i = match.start()
    pairs = {"(": ")", "[": "]", "{": "}", "⟨": "⟩", "⦃": "⦄"}
    stack = []
    comment = 0
    string = False
    while i < len(src):
        if comment:
            if src.startswith("/-", i):
                comment += 1
                i += 2
            elif src.startswith("-/", i):
                comment -= 1
                i += 2
            else:
                i += 1
            continue
        if string:
            if src[i] == "\\":
                i += 2
            else:
                string = src[i] != '"'
                i += 1
            continue
        if src.startswith("/-", i):
            comment = 1
            i += 2
        elif src.startswith("--", i):
            newline = src.find("\n", i)
            i = len(src) if newline < 0 else newline + 1
        elif src[i] == '"':
            string = True
            i += 1
        elif src[i] in pairs:
            stack.append(pairs[src[i]])
            i += 1
        elif src[i] in pairs.values():
            if not stack or stack.pop() != src[i]:
                raise ValueError(f"unbalanced delimiter in theorem {name}")
            i += 1
        elif src.startswith(":=", i) and not stack:
            return src[start:i].rstrip()
        else:
            i += 1
    raise ValueError(f"missing top-level proof assignment in theorem {name}")


def header_regressions():
    # The real failure: a field assignment was mistaken for the theorem body.
    expected = """theorem record_update (n : Blob) (rU rV : Channel) :
    {n with rootU := rU, rootV := (by exact rV)} =
      {n with rootU := rU, rootV := rV}"""
    assert theorem_header(expected + " := by\n  rfl\n", "record_update") == expected
    # Defaults, strings and nested comments can also contain misleading tokens.
    expected = '''theorem assignment_text (s : String := ":= by")
    /- outer := /- nested := by -/ -/ : s = s'''
    assert theorem_header(expected + " := by\n  rfl\n", "assignment_text") == expected


def outputs():
    header_regressions()
    copies = {}
    for module in DEFS:
        src = (ROOT / "RootBlobImage" / (module + ".lean")).read_text()
        for dep in DEFS:
            src = src.replace("import RootBlobImage." + dep + "\n",
                              "import RootBlobImage.Statement" + dep + "\n")
        assert all(line == "import Mathlib" or line.startswith("import RootBlobImage.Statement")
                   for line in src.splitlines() if line.startswith("import "))
        copies["Statement" + module + ".lean"] = src
    challenge = "".join("import RootBlobImage.Statement" + m + "\n" for m in DEFS)
    challenge += "\nnoncomputable section\n"
    challenge += "\n\nnamespace RootBlobImageChallenge\nopen RootBlobImage\n\n"
    solution = "import RootBlobImage.Main\n\nnamespace RootBlobImageChallenge\nopen RootBlobImage\n\n"
    for module, name, args, _ in TARGETS:
        src = (ROOT / "RootBlobImage" / (module + ".lean")).read_text()
        header = theorem_header(src, name)
        challenge += header + " := by\n  sorry\n\n"
        solution += header + " := by\n  exact RootBlobImage." + name + (" " + args if args else "") + "\n\n"
    challenge += "end RootBlobImageChallenge\n"
    solution += "end RootBlobImageChallenge\n"
    config = {
        "challenge_module": "RootBlobImage.Challenge",
        "solution_module": "RootBlobImage.Solution",
        "theorem_names": ["RootBlobImageChallenge." + t[1] for t in TARGETS],
        "definition_names": [],
        "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
        "enable_nanoda": True,
    }
    return {**copies, "Challenge.lean": challenge, "Solution.lean": solution,
            "comparator.json": json.dumps(config, indent=2) + "\n"}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    dest = ROOT / "palomar" / "RootBlobImage"
    dest.mkdir(parents=True, exist_ok=True)
    for name, content in outputs().items():
        path = dest / name
        if args.check:
            assert path.read_text() == content, f"stale wrapper: {path}"
        else:
            path.write_text(content)
    print(f"{len(TARGETS)} complete canonical target headers and independent definitions match; "
          "record-update/header regressions pass")


if __name__ == "__main__":
    main()
