#!/usr/bin/env python3
"""Generate independent Challenge definitions and exactly matching signatures.

--check never changes a file. This is source synchronization, not elaboration
or a replacement for the Palomar Comparator.
"""
import argparse
import json
import hashlib
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
DEFINITION_MODULES = ["Defs", "NoInsertionDefs"]
TARGETS = [
    ("Jet", "family_backward_identity", "birth μ ν β c d r z hden"),
    ("Jet", "family_initial", "r z"),
    ("Jet", "family_mean", "p z hp β c d hden"),
    ("Jet", "geometric_inverse_jet", "c p"),
    ("Jet", "jet_cumulants_add", "u v"),
    ("Jet", "family_jet", "β c p u"),
    ("Jet", "root_jet_moments", "i β c p d root"),
    ("Moments", "mean_formula", "M a β c p d"),
    ("Moments", "composition_identity", "M a β c p d"),
    ("Moments", "composition_inverse", "hM hβ hc a p d"),
    ("Moments", "contrast_mean_formula", "M a β c p d"),
    ("Moments", "contrast_square_formula", "M a β c p d"),
    ("Moments", "contrast_quadratic", "M a β c p d"),
    ("Moments", "count_inverse", "hd M a β c p"),
    ("Inverse", "contrast_zero_iff", "hM had"),
    ("Inverse", "rate_inverse_interior", "hM ha haM hp hp1 hd"),
    ("Inverse", "rate_inverse_zero", "ha hd"),
    ("Inverse", "rate_inverse_one", "haM hd"),
    ("Fibres", "scalar_fibres", "hM hβ hc ha hb"),
    ("Alphabet", "alphabet_point_fibres", "hM hβ hc ha hb hsum"),
    ("Alphabet", "root_composition_inverse", "i root hroot hβ hc p d"),
    ("Alphabet", "root_fibres", "root root' hlen hroot hβ hc hd he hp hq hsum"),
    ("Fibres", "substitution_inverse", "μt νt"),
    ("Fibres", "silent_pgf", "M β c d e s w"),
    ("Fibres", "silent_family_pgf", "β c d e r"),
    ("Fibres", "first_moment_collision", "M β c"),
    ("Fibres", "no_insertion_collision", "M β s w"),
    ("Fibres", "empty_pgf", "β c p d s w"),
    ("Moments", "composition_error_bound", "hM hβ hc mean cross mean' cross'"),
    ("Length", "length_geometric_inverse_jet", "c"),
    ("Length", "length_cumulants_add", "u v"),
    ("Length", "length_family_jet", "β c"),
    ("Length", "root_length_jet_moments", "M β c"),
    ("Length", "length_discriminant", "hM hβ c"),
    ("Length", "length_beta_inverse", "hM hβ c"),
    ("Length", "length_c_inverse", "hM hβ c"),
    ("Length", "ancestor_length_inverse", "hM hβ c"),
    ("Length", "length_fibres", "hM hL hβ hγ"),
    ("Length", "indel_c_pos", "hb"),
    ("Length", "scaled_indel_inverse", "birth death"),
    ("Length", "critical_indel_inverse", "rate"),
    ("Joint", "joint_root_fibres", "root root' hroot hroot' hβ hγ hc hk hd he hp hq hsum"),
    ("Joint", "all_root_fibres", "root root' hβ hγ hc hk hd he hp hq hsum"),
    ("Joint", "joint_scaled_root_fibres", "root root' birth death substitution birth' death' substitution' p q hroot hroot' hb hb' hp hq hsum"),
    ("NoInsertion", "count_family_jet", "c p u"),
    ("NoInsertion", "root_count_jet_moments", "i β c p d root"),
    ("NoInsertion", "no_birth_root_observable", "i β p d root"),
    ("NoInsertion", "no_birth_mean", "M a β p d"),
    ("NoInsertion", "no_birth_spread", "M a β p d"),
    ("NoInsertion", "no_birth_skew", "M a β p d"),
    ("NoInsertion", "no_birth_discriminant", "M a β p d"),
    ("NoInsertion", "no_birth_spread_zero_iff", "hd"),
    ("NoInsertion", "no_birth_spread_pos_iff", "ha haM hd"),
    ("NoInsertion", "no_birth_decay_inverse", "hM ha haM hd β p"),
    ("NoInsertion", "no_birth_count_inverse", "hM ha haM hd β p"),
    ("NoInsertion", "no_birth_composition_inverse", "hM ha haM hd hβd p"),
    ("NoInsertion", "no_birth_no_reset", "M a β p"),
    ("NoInsertion", "no_birth_family_pgf", "β d r z"),
    ("NoInsertion", "no_birth_no_reset_pgf", "a b β p q s w"),
    ("NoInsertion", "no_birth_endpoint_pgf", "M β p d s w"),
    ("NoInsertion", "no_birth_endpoint_cumulants", "ha β p d"),
    ("NoInsertion", "no_birth_endpoint_equal", "hM ha hb hu"),
    ("NoInsertion", "no_birth_fibres", "hM ha haM hb hbM hd he"),
    ("NoInsertion", "no_birth_mixed_alphabet_fibres", "a b p q hM ha haM hb hbM hinterior hd he"),
]

def canonical_definitions():
    pieces = []
    for module in DEFINITION_MODULES:
        text = (ROOT / f"TkfComposition/{module}.lean").read_text()
        pieces.append(text[text.index("namespace TkfComposition"):].rstrip() + "\n")
    return "\n".join(pieces)

def definition_inventory(definitions):
    """Record concrete declarations; these are not Comparator definition holes."""
    stack = []
    declarations = []
    members = []
    in_structure = None
    for line in definitions.splitlines():
        match = re.match(r"^namespace\s+(\w+)\s*$", line)
        if match:
            stack.append(match[1])
            in_structure = None
            continue
        if re.match(r"^end(?:\s+\w+)?\s*$", line):
            stack.pop()
            in_structure = None
            continue
        match = re.match(r"^(?:@\[[^]]+\]\s*)?(def|structure)\s+([\w']+)", line)
        if match:
            kind, name = match.groups()
            full = ".".join(stack + [name])
            declarations.append({"name": full, "kind": kind})
            in_structure = full if kind == "structure" else None
            if in_structure:
                members.append(full + ".mk")
            continue
        if in_structure:
            match = re.match(r"^  ([\w']+)\s*:", line)
            if match:
                members.append(in_structure + "." + match[1])
    if stack:
        raise ValueError("unbalanced definition namespace inventory")
    return {
        "purpose": "Concrete canonical declarations copied into Challenge; no definition holes.",
        "namespace": "TkfComposition",
        "source_sha256": hashlib.sha256(definitions.encode()).hexdigest(),
        "declarations": declarations,
        "generated_structure_members": members,
        "comparator_policy": "definition_names remains empty. Comparator compares these dependencies transitively; listing them as holes would permit changing definition bodies.",
        "documentation": "https://lean-lang.org/doc/reference/latest/Build-Tools-and-Distribution/Lake/",
    }


def outputs():
    definitions = canonical_definitions()
    challenge = "import Mathlib\n\nnoncomputable section\nopen scoped BigOperators\n\n"
    challenge += "/- Independent specification: no proof-library imports. -/\n\n"
    challenge += "-- BEGIN SHARED DEFINITIONS\n" + definitions
    challenge += "-- END SHARED DEFINITIONS\n\nnamespace TkfCompositionChallenge\n\nopen TkfComposition\n\n"
    solution = "import TkfComposition.Main\n\nopen scoped BigOperators\n\nnamespace TkfCompositionChallenge\n\nopen TkfComposition\n\n"
    for module, name, args in TARGETS:
        src = (ROOT / f"TkfComposition/{module}.lean").read_text()
        pat = rf"(?ms)^theorem {re.escape(name)}\b.*? := by"
        matches = re.findall(pat, src)
        if len(matches) != 1:
            raise ValueError(f"expected one signature: {module}.{name}")
        signature = matches[0]
        challenge += signature + "\n  sorry\n\n"
        solution += signature + f"\n  exact TkfComposition.{name} {args}\n\n"
    challenge += "end TkfCompositionChallenge\n"
    solution += "end TkfCompositionChallenge\n"
    config = {
        "challenge_module": "TkfComposition.Challenge",
        "solution_module": "TkfComposition.Solution",
        "theorem_names": [f"TkfCompositionChallenge.{t[1]}" for t in TARGETS],
        # Only deliberately unspecified bodies belong here.  All model
        # definitions, including Jet and its operations, are concrete.
        "definition_names": [],
        "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
        "enable_nanoda": True,
    }
    directory = ROOT / "palomar/TkfComposition"
    return {
        directory / "Challenge.lean": challenge,
        directory / "Solution.lean": solution,
        directory / "comparator.json": json.dumps(config, indent=2) + "\n",
        directory / "definitions.json": json.dumps(definition_inventory(definitions), indent=2) + "\n",
    }

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    for path, content in outputs().items():
        if args.check:
            if not path.is_file() or path.read_text() != content:
                raise SystemExit(f"out of sync: {path}")
        else:
            path.write_text(content)
    print(f"{'Checked' if args.check else 'Generated'} {len(TARGETS)} targets and independent definitions.")

if __name__ == "__main__":
    main()
