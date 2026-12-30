"""Synchronize the challenge, proof wrappers, Comparator targets and module audit."""
import argparse
import json
from pathlib import Path
import re

root = Path(__file__).resolve().parents[1] / "lean"
library = "TripletPareto"
directory = root / "palomar" / library
namespace = library + "Challenge"
targets = {
    "agreement_profile": "",
    "weights_correct": "",
    "fitScore_eq_score": "",
    "fitScore_le_rawScore": "",
    "split_certificate": "",
    "rawScore_le_upper": "",
    "fitScore_le_36": "",
    "witness_score": "",
    "input_scores": "",
    "input_triple_counts": "",
    "pareto_counterexample": "",
    "two_inputs": "{X : Type} {A B H : Family X}",
    "force_cluster": "{X : Type} {H : Family X}",
    "same_from_triples": "{X : Type} {H K : Family X}",
    "six_refinement": "{X : Type} {H : Family X}",
    "anchor_certificate": "",
    "adjusted_bound": "",
    "projected_bounds": "{X : Type} {H : Family X}",
    "grown_binary": "{t : Tree}",
    "copy_display": "{r : Nat} {t : Tree}",
    "extra_display": "{t : Tree}",
    "extra_size": "",
    "input_properties": "{r : Nat}",
    "profile_distinct": "{r : Nat}",
    "score_formula": "{r : Nat}",
    "listed_nodup": "{r : Nat}",
    "supported_list": "{r : Nat}",
    "fit_formula": "{r : Nat}",
    "score_bound": "{r : Nat} {H : Family (Label r)}",
    "witness_attains": "{r : Nat}",
    "first_attains": "{r : Nat}",
    "witness_maximizes": "{r : Nat}",
    "exclusion_bound": "{r : Nat} {H : Family (Label r)}",
    "exact_loss": "{r : Nat}",
    "robust_reversal": "{r : Nat} {H : Family (Label r)}",
    "optimal_pinned": "{r : Nat} {H : Family (Label r)}",
    "force_front": "{r : Nat} {H : Family (Label r)}",
    "force_shape": "{r : Nat} {H : Family (Label r)}",
    "unique_shape": "{r : Nat} {H : Family (Label r)}",
    "shared_shape": "{r : Nat}",
    "star_reversal": "{r : Nat}",
    "family_counterexample": "{r : Nat}",
    "seven_scores": "",
    "triplet_fit_counterexample": "",
    "sharp_deficit": "",
    "pattern_mem": "",
    "pattern_realized": "",
    "dominating_mixture": "",
    "small_dominance": "",
    "small_exception": "",
    "optimal_inputs": "",
    "balanced_iff": "",
    "unsupported_improves": "",
    "five_checked": "",
    "five_bound": "{H : Family (Fin 5)}",
    "unsupported_five": ""
}
files = sorted((root / library).glob("*.lean"))
heads = {}
references = {}


def arguments(body):
    """Read positional arguments from the result's outer binders."""
    s = body.strip()
    names = []
    while s[0] in '({[':
        closing = {'(': ')', '{': '}', '[': ']'}[s[0]]
        depth = 1
        for end in range(1, len(s)):
            depth += (s[end] == s[0]) - (s[end] == closing)
            if not depth:
                break
        if s[0] == '(':
            names.extend(s[1:end].split(':')[0].split())
        s = s[end+1:].strip()
    assert s.startswith(':'), s
    return ' '.join(names)


for p in files:
    source = p.read_text()
    pattern = r"^/-- `(.+?)` [^\n]+ -/\ntheorem (\w+)([\s\S]*?) :=(?: by)?\n"
    for label, name, body in re.findall(pattern, source, re.M):
        assert name not in heads, name
        prefix = targets[name]
        if prefix:
            body = " " + prefix + ("\n    " if len(prefix) > 12 else " ") + body.strip()
        heads[name] = "theorem " + name + body + " := by\n  "
        references[name] = library + "." + name
assert heads.keys() == targets.keys()
for p in files + [root / (library + ".lean")]:
    assert not re.search(r"\b(sorry|admit|axiom|constant|native_decide)\b", p.read_text()), p
definitions = {"PackData", "ScoreData", "FiveData"}
seen = set()
while definitions - seen:
    stem = next(iter(definitions - seen))
    seen.add(stem)
    text = (root / library / (stem + ".lean")).read_text()
    assert not re.search(r"^/-- `", text, re.M)
    for n in re.findall(r"^(?:public )?import (\S+)", text, re.M):
        if n.startswith(library + "."):
            definitions.add(n.split(".")[-1])
        else:
            assert n in {"Std", "Lean.Elab.Tactic.Omega"}, n
config = {
    "challenge_module": library + ".Challenge",
    "solution_module": library + ".Solution",
    "theorem_names": [namespace + "." + n for n in targets],
    "definition_names": [],
    "enable_nanoda": True,
    "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
}
audit = (root / "scripts" / "Audit.template.txt").read_text()
imports = ["import all " + library + "." + p.stem for p in files]
imports.append("import all " + library)
imports.append("import all " + config["solution_module"])
audit = audit.replace("__IMPORTS__", "\n".join(imports))
audit = audit.replace("__PAPER_RESULTS__", "  [" + ",\n   ".join(
    '("' + n + '", ``' + references[n] + ")" for n in targets) + "]")
audit = audit.replace("__SOLUTION_RESULTS__", "  [" + ",\n   ".join(
    "``" + n for n in config["theorem_names"]) + "]")


def wrappers(challenge):
    imports = "public import TripletPareto.ScoreData\npublic import TripletPareto.PackData\npublic import TripletPareto.FiveData" if challenge else "public import TripletPareto"
    header = f"""module

{imports}

set_option autoImplicit false

@[expose] public section
"""
    header += f"""
namespace {namespace}
open TripletPareto
open scoped Classical
"""
    body = []
    for n in targets:
        args = arguments(heads[n].removeprefix('theorem ' + n))
        proof = "sorry" if challenge else f"exact {references[n]} {args}".rstrip()
        body.append(heads[n] + proof)
    return header + "\n" + "\n\n".join(body) + "\n\nend " + namespace + "\n"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    opts = parser.parse_args()
    for path, content in {
        directory / "Challenge.lean": wrappers(True),
        directory / "Solution.lean": wrappers(False),
        directory / "comparator.json": json.dumps(config, indent=2) + "\n",
        root / "scripts" / "Audit.lean": audit,
    }.items():
        if opts.check:
            assert path.read_text() == content, path
        else:
            path.write_text(content)


if __name__ == "__main__":
    main()
