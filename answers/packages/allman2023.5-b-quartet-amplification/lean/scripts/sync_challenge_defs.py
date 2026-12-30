"""Rebuild the independent Challenge, Solution, Comparator list and proof audit."""
import argparse
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
LIBRARY = "BlobAmplification"
PAL = ROOT / "palomar" / LIBRARY
NAMESPACE = LIBRARY + "Challenge"

# Each target gives the source module, qualified name and section variables.
TARGETS = {
    "closure_closed": ("Closure", "closure_closed", "{α : Type*} [DecidableEq α]"),
    "closure_least": ("Closure", "closure_least", "{α : Type*} [DecidableEq α]"),
    "closure_idempotent": ("Closure", "closure_idempotent", "{α : Type*} [DecidableEq α]"),
    "stable_envelope_exists": ("Envelope", "stable_envelope_exists", "{α : Type*} [DecidableEq α]"),
    "stable_shell_closed": ("Closure", "stable_shell_closed", "{α : Type*} [DecidableEq α]"),
    "amplification_superadd": ("Envelope", "amplification_superadd", ""),
    "amplification_lt_succ": ("Envelope", "amplification_lt_succ", ""),
    "shell_card_bound": ("Envelope", "shell_card_bound", "{α : Type*} [DecidableEq α]"),
    "closure_card_bound": ("Closure", "closure_card_bound", "{α : Type*} [DecidableEq α]"),
    "closure_card_universe_bound": ("Closure", "closure_card_universe_bound", "{α : Type*} [DecidableEq α]"),
    "complete_collapse_requires_seeds": ("Closure", "complete_collapse_requires_seeds", "{α : Type*} [DecidableEq α]"),
    "support_locality": ("Closure", "support_locality", "{α : Type*} [DecidableEq α]"),
    "activeTaxa_card_bound": ("Closure", "activeTaxa_card_bound", "{α : Type*} [DecidableEq α]"),
    "matching_splits": ("Validity", "matching_splits", "{α : Type*} [DecidableEq α]"),
    "matching_ordered": ("Validity", "matching_ordered", ""),
    "fan_two": ("Sharp", "fan_two", "{α : Type*} [DecidableEq α]"),
    "fan_levels": ("Sharp", "fan_levels", "{α : Type*} [DecidableEq α]"),
    "fan_forces": ("Sharp", "fan_forces", "{α : Type*} [DecidableEq α]"),
    "endpoint_separation": ("Sharp", "endpoint_separation", ""),
    "caterpillar_fan_full": ("Sharp", "caterpillar_fan_full", ""),
    "caterpillar_minimum": ("Sharp", "caterpillar_minimum", ""),
    "output_bound_attained": ("Sharp", "output_bound_attained", ""),
    "champion_mem": ("Selection", "champion_mem", "{α : Type*} [DecidableEq α]"),
    "champion_forces": ("Selection", "champion_forces", "{α : Type*} [DecidableEq α] {T : Table α} {X : Finset α} {y : α} {a : α} {c : α}"),
    "one_step": ("Selection", "one_step", "{α : Type*} [DecidableEq α] {T : Table α} {X : Finset α} {y : α} {a : α} {c : α} {d : α} {B : Finset (Finset α)}"),
    "basis_size": ("Basis", "basis_size", "{α : Type*} [DecidableEq α]"),
    "basis_spec": ("Basis", "basis_spec", "{α : Type*} [DecidableEq α] {T : Table α} {U : Finset α} {a : α} {c : α} {d : α}"),
    "extra_bound": ("Basis", "extra_bound", "{α : Type*} [DecidableEq α]"),
    "need_extra": ("Basis", "need_extra", "{α : Type*} [DecidableEq α]"),
    "anchored_extension": ("Extremal", "anchored_extension", "{α : Type*} [DecidableEq α] {T : Table α} {U : Finset α} {X : Finset α} {a : α} {c : α}"),
    "extension_minimum": ("Extremal", "extension_minimum", "{α : Type*} [DecidableEq α] {T : Table α} {U : Finset α} {X : Finset α}"),
    "minimum_for_table": ("Extremal", "minimum_for_table", "{α : Type*} [DecidableEq α] {T : Table α} {U : Finset α}"),
    "extension_growth": ("Extremal", "extension_growth", "{α : Type*} [DecidableEq α] {T : Table α} {U : Finset α} {X : Finset α}"),
    "exact_growth": ("Extremal", "exact_growth", "{α : Type*} [DecidableEq α] {T : Table α} {U : Finset α}"),
    "one_false_seed_collapse": ("OneError", "one_false_seed_collapse", "{α : Type*} [DecidableEq α]"),
    "missing_count": ("Errors", "missing_count", "{α : Type*} [DecidableEq α] {L : Finset α} {R : Finset α}"),
    "false_output": ("Errors", "false_output", "{α : Type*} [DecidableEq α] {L : Finset α} {R : Finset α}"),
    "polytomy_closed": ("Noise", "polytomy_closed", "{α : Type*} [DecidableEq α] {L : Finset α} {R : Finset α} {T : Table α}"),
    "collapse_iff": ("Noise", "collapse_iff", "{α : Type*} [DecidableEq α] {L : Finset α} {R : Finset α} {T : Table α}"),
    "mass_total": ("Noise", "mass_total", "{α : Type*} [DecidableEq α]"),
    "collapse_probability": ("Noise", "collapse_probability", "{α : Type*} [DecidableEq α] {L : Finset α} {R : Finset α} {T : Table α}"),
    "common_error_rate": ("Noise", "common_error_rate", "{α : Type*} [DecidableEq α] {L : Finset α} {R : Finset α} {T : Table α}"),
    "card_bridgeRows": ("Bridge", "card_bridgeRows", "{α : Type*} [DecidableEq α] {β : Type*} [DecidableEq β] {L : Finset α} {R : Finset α}"),
    "bridge_erasure": ("Bridge", "bridge_erasure", "{α : Type*} [DecidableEq α] {β : Type*} [DecidableEq β] {U : Finset α} {L : Finset α} {R : Finset α} {g : α → β} {T : Table α} {B : Finset (Finset α)}"),
    "bridge_loss": ("Bridge", "bridge_loss", "{α : Type*} [DecidableEq α] {β : Type*} [DecidableEq β] {U : Finset α} {L : Finset α} {R : Finset α} {g : α → β}"),
    "word_iff": ("Masks", "word_iff", "{α : Type*} [DecidableEq α] {C : Finset α} {q : Finset α} {T : Table α} {B : Finset (Finset α)} {x : α} {y : α}"),
    "fresh_unseen": ("Masks", "fresh_unseen", "{α : Type*} [DecidableEq α] {q : Finset α} {T : Table α} {blocks : Finset (Finset α)} {B : Finset (Finset α)}"),
    "fresh_sound": ("Masks", "fresh_sound", "{α : Type*} [DecidableEq α] {U : Finset α} {q : Finset α} {T : Table α} {seeds : Finset (Finset α)} {blocks : Finset (Finset α)} {B : Finset (Finset α)}"),
    "advance_complete": ("Masks", "advance_complete", "{α : Type*} [DecidableEq α] {blocks : Finset (Finset α)} {T : Table α} {x : α} {y : α}"),
    "report_bound": ("Trace", "report_bound", "{α : Type*} [DecidableEq α] {q : Finset α}"),
    "trace_spec": ("Trace", "trace_spec", "{α : Type*} [DecidableEq α] {U : Finset α} {T : Table α} {seeds : Finset (Finset α)} {blocks : Finset (Finset α)} {l : List (Finset α)}"),
    "solve_spec": ("Scanner", "solve_spec", "{α : Type*} [DecidableEq α] {U : Finset α} {seeds : Finset (Finset α)} {blocks : Finset (Finset α)} {order : List (Finset α)}"),
    "solve_bounds": ("Scanner", "solve_bounds", "{α : Type*} [DecidableEq α] {U : Finset α} {seeds : Finset (Finset α)} {blocks : Finset (Finset α)} {order : List (Finset α)}"),
    "sparse_scan_bound": ("Cost", "sparse_scan_bound", "{α : Type*} [DecidableEq α]"),
    "singleton_bound": ("Scanner", "singleton_bound", "{α : Type*} [DecidableEq α] {U : Finset α} {seeds : Finset (Finset α)} {order : List (Finset α)}"),
    "round_closed": ("Product", "round_closed", "{α : Type*} [DecidableEq α]"),
    "round_sandwich": ("Rounds", "round_sandwich", "{α : Type*} [DecidableEq α] {U : Finset α} {B : Finset (Finset α)}"),
    "finite_rounds": ("Rounds", "finite_rounds", "{α : Type*} [DecidableEq α] {U : Finset α} {B : Finset (Finset α)}"),
    "entry_positive": ("Product", "entry_positive", "{α : Type*} [DecidableEq α]"),
    "squareEntry_iff": ("Product", "squareEntry_iff", "{α : Type*} [DecidableEq α] {q : Finset α} {a : α} {b : α}"),
    "square_to_round": ("Product", "square_to_round", "{α : Type*} [DecidableEq α]"),
    "round_to_squares": ("Product", "round_to_squares", "{α : Type*} [DecidableEq α] {U : Finset α} {T : Table α}"),
    "square_closed": ("Product", "square_closed", "{α : Type*} [DecidableEq α] {U : Finset α} {T : Table α}"),
    "iter_compare": ("Rounds", "iter_compare", "{α : Type*} [DecidableEq α] {U : Finset α} {T : Table α}"),
    "square_rounds": ("Rounds", "square_rounds", "{α : Type*} [DecidableEq α] {U : Finset α} {T : Table α} {B : Finset (Finset α)}"),
    "fan_depth": ("Rounds", "fan_depth", "{α : Type*} [DecidableEq α] {U : Finset α} {T : Table α}"),
    "caterpillar_depth": ("Rounds", "caterpillar_depth", ""),
    "caterpillar_square_depth": ("Rounds", "caterpillar_square_depth", ""),
}

CONFIG = {
    "challenge_module": LIBRARY + ".Challenge",
    "solution_module": LIBRARY + ".Solution",
    "theorem_names": [NAMESPACE + "." + n for n in TARGETS],
    "definition_names": [],
    "enable_nanoda": True,
    "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
}


def arguments(body):
    """Read positional arguments from the result's outer binders."""
    s = body.strip()
    names = []
    while s[0] in "({[":
        closing = {"(": ")", "{": "}", "[": "]"}[s[0]]
        depth = 1
        for end in range(1, len(s)):
            depth += (s[end] == s[0]) - (s[end] == closing)
            if not depth:
                break
        if s[0] == "(":
            names.extend(s[1:end].split(":")[0].split())
        s = s[end+1:].strip()
    assert s.startswith(":"), s
    return " ".join(names)


def read_targets():
    """Take each signature from its labelled declaration."""
    files = sorted((ROOT / LIBRARY).glob("*.lean"))
    sources = {p.stem: p.read_text() for p in files}
    for module, source in sources.items():
        assert not re.search(r"^\s*(axiom|constant)\b|\b(sorry|admit|native_decide)\b", source, re.M)
        if module.endswith("Defs"):
            assert not re.search(r"\b(?:theorem|lemma)\b", source)
            for imp in re.findall(r"^(?:public )?import (\S+)", source, re.M):
                assert imp.startswith("Mathlib.") or imp.endswith("Defs"), imp
    heads = {}
    for key, (module, reference, section) in TARGETS.items():
        name = reference.rsplit(".", 1)[1] if "." in reference else reference
        pattern = (r"^/-- [\x60]([\w:]+)[\x60] [^\n]*? -/\ntheorem " +
                   re.escape(name) + r"\b([\s\S]*?)(?: := by| :=| where)\n")
        ((label, body),) = re.findall(pattern, sources[module], re.M)
        assert "\ntheorem " not in body, name
        if section:
            body = " " + section + "\n    " + body.strip()
        heads[key] = (label, body)
    return files, heads


def wrappers(heads, challenge):
    imports = ["BranchDefs","LayerDefs","MatrixDefs","NoiseDefs","RootDefs","TraceDefs"] if challenge else ["Main"]
    out = ["module", ""]
    out += ["public import " + LIBRARY + "." + m for m in imports]
    out += ["", "set_option autoImplicit false", "", "@[expose] public section",
            "noncomputable section", "", "namespace " + NAMESPACE,
            "open BlobAmplification",
            "open Finset", "open scoped Classical", ""]
    for name, (_, body) in heads.items():
        _, reference, _ = TARGETS[name]
        proof = "sorry" if challenge else f"exact {LIBRARY}.{reference} {arguments(body)}".rstrip()
        theorem = "theorem " + name + body + " := by\n  " + proof
        out.extend([theorem, ""])
    return "\n".join(out) + "\nend " + NAMESPACE + "\n"


def audit(files):
    text = (ROOT / "scripts" / "Audit.template.txt").read_text()
    imports = ["import all " + LIBRARY + "." + p.stem for p in files]
    imports.append("import all " + CONFIG["solution_module"])
    text = text.replace("__IMPORTS__", "\n".join(imports))
    text = text.replace("__PAPER_RESULTS__", "  [" + ",\n   ".join(
        '("' + n + '", ' + chr(96)*2 + LIBRARY + "." + ref + ")"
        for n, (_, ref, _) in TARGETS.items()) + "]")
    text = text.replace("__SOLUTION_RESULTS__", "  [" + ",\n   ".join(
        chr(96)*2 + n for n in CONFIG["theorem_names"]) + "]")
    return text


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    opts = parser.parse_args()
    files, heads = read_targets()
    for path, content in {
        PAL / "Challenge.lean": wrappers(heads, True),
        PAL / "Solution.lean": wrappers(heads, False),
        PAL / "comparator.json": json.dumps(CONFIG, indent=2) + "\n",
        ROOT / "scripts" / "Audit.lean": audit(files),
    }.items():
        if opts.check:
            assert path.read_text() == content, path
        else:
            path.write_text(content)


if __name__ == "__main__":
    main()
