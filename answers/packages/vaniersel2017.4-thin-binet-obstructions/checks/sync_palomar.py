"""Synchronize the challenge, proof wrappers, Comparator targets and module audit."""
import argparse
import json
from pathlib import Path
import re

root = Path(__file__).resolve().parents[1] / "lean"
library = "ThinBinets"
directory = root / "palomar" / library
namespace = library + "Challenge"
targets = {
    "plan_pull": "{X Y : Type}",
    "expr_plan": "{n : ℕ}",
    "plan_expr": "{n : ℕ}",
    "orders": "{X : Type} [Fintype X]",
    "one_collision": "{X : Type} [Fintype X]",
    "total_collision": "{X : Type} [Fintype X] {k : ℕ}",
    "grid_approx": "{X : Type} [Fintype X] {k : ℕ}",
    "moment_identity": "",
    "bad_count_bound": "",
    "finite_obstruction": "",
    "read_encode": "",
    "encode_length": "",
    "expression_is_encoded": "",
    "code_card": "",
    "binet_obstruction": "",
    "momentGap_pos": "",
    "prefix_entropy_eventually_lt": "",
    "pair_card_cast": "",
    "power_certificate_of_entropy": "",
    "binet_certificate_eventually": "",
    "asymptotic_third_obstruction": "",
    "sign_moments": "{X : Type} [Fintype X]",
    "absolute_signs": "{X : Type} [Fintype X]",
    "large_cut": "{X : Type} [Fintype X]",
    "expose_bits": "{X : Type} [Fintype X]",
    "sweep_gain": "{X : Type} [Fintype X]",
    "order_gain": "{X : Type} [Fintype X]",
    "realize_order": "{X : Type} [Fintype X]",
    "upper_opt": "{X : Type} [Fintype X]",
    "sparse_ratio": "{X : Type} [Fintype X]",
    "input_bound": "{X : Type} [Fintype X]",
    "word_lower": "{n : ℕ}",
    "jump_moment": "{ι : Type} [Fintype ι]",
    "selected_jump": "{ι : Type} [Fintype ι]",
    "adjacent": "{n k : ℕ} {t : Plan (Fin n)} {f g : Fin n → ℕ}",
    "mean_increment": "{n : ℕ}",
    "third_rate": "{n : ℕ}",
    "finite_window": "{n : ℕ}",
    "orthogonal": "{F : Type} [Field F] [Fintype F]",
    "variance_bound": "{F : Type} [Field F] [Fintype F]",
    "absolute_bound": "{F : Type} [Field F] [Fintype F]",
    "joint_sample": "{F : Type} [Field F] [Fintype F]",
    "greedy_exists": "{F C : Type} [Field F] [Fintype F] [Fintype C] [Nonempty C]",
    "telescope": "{F C : Type} [Fintype F]",
    "template_bound": "{F C : Type} [Field F] [Fintype F] [Fintype C]",
    "dense_bound": "{F : Type} [Field F] [Fintype F]",
    "trial_count": "{F : Type} [Fintype F]",
    "search_exists": "{F : Type} [Field F] [Fintype F]",
    "dense_ratio": "{F : Type} [Field F] [Fintype F]",
    "cousin_test": "{X : Type}",
    "completeness": "{X M J : Type} [Fintype M] [Fintype J]",
    "iid_third": "",
    "probe_bound": "{M X : Type} [Fintype M] {k : ℕ}",
    "soundness": "{M X J : Type} [Fintype M] {k : ℕ} [Fintype J]",
    "random_pair": "{M : Type} [Fintype M]",
    "random_order": "{M : Type} [Fintype M]",
    "compile_tests": "{X I : Type} [Fintype I]",
    "palette": "",
    "sparse_blow": "{X : Type}",
    "rectangle": "{F : Type} [Field F] [Fintype F]",
    "distortion": "{X : Type} [Fintype X] {k : ℕ} {F : Type} [Field F] [Fintype F]",
    "lift_plan": "{X : Type} [Fintype X]",
    "project_plan": "{X Y : Type} [Fintype X] [Fintype Y]",
    "thin_gap": "{X F : Type} [Fintype X] [Field F] [Fintype F] {K k : ℕ}"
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
    pattern = r"^/-- `(.+?)` [^\n]+ -/\ntheorem (\w+)([\s\S]*?) := by\n"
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
definitions = {"ChainData", "LiftData", "SparseData"}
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
            assert n.startswith("Mathlib."), n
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
    imports = "public import ThinBinets.ChainData\npublic import ThinBinets.LiftData\npublic import ThinBinets.SparseData" if challenge else "public import ThinBinets"
    header = f"""module

{imports}

set_option autoImplicit false

@[expose] public section
"""
    header += f"""
namespace {namespace}
open ThinBinets Filter Topology Finset Function Equiv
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
