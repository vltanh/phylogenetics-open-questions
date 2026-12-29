"""Rebuild the independent Challenge, Solution, Comparator list and proof audit."""
import argparse
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
LIBRARY = "AnchoredCycle"
PAL = ROOT / "palomar" / LIBRARY
NAMESPACE = LIBRARY + "Challenge"

# Each target gives the source module, qualified name and section variables.
TARGETS = {
    "legal_iff_windows": ("Windows", "Window.legal_iff_windows", "{α : Type*} [DecidableEq α] {F : Finset (Qnet α)} {U : Finset α}"),
    "deck_length": ("Choices", "Window.deck_length", "{α : Type*} [LinearOrder α] {p : Finset α}"),
    "option_support": ("Choices", "Window.option_support", "{α : Type*} [LinearOrder α] {p : Finset α}"),
    "choice_iff": ("Choices", "Window.choice_iff", "{α : Type*} [LinearOrder α] {U : Finset α} {F : Finset (Qnet α)} {x : Finset α → Qnet α}"),
    "rows_restrict": ("Choices", "Window.rows_restrict", "{α : Type*} [LinearOrder α] {U Y : Finset α} {x : Finset α → Qnet α}"),
    "chooseAny_spec": ("Search", "Search.chooseAny_spec", "{β γ : Type*} [DecidableEq β]"),
    "solve_spec": ("Search", "Search.solve_spec", "{ι β γ : Type*} [DecidableEq β] {s : ι → List β} {test : ι → (β → γ) → Bool}"),
    "cache_key": ("Search", "Search.cache_key", "{ι β γ : Type*} [DecidableEq β] {s : ι → List β} {test : ι → (β → γ) → Bool}"),
    "covers_slots": ("Inference", "Window.covers_slots", "{α : Type*} [LinearOrder α] {U : Finset α} {t : Search.Plan (Finset α)}"),
    "test_local": ("Inference", "Window.test_local", "{α : Type*} [LinearOrder α] [Fintype α]"),
    "legal_meets": ("Inference", "Window.legal_meets", "{α : Type*} [LinearOrder α] [Fintype α] {U : Finset α} {t : Search.Plan (Finset α)} {x : Finset α → Qnet α}"),
    "run_spec": ("Inference", "Window.run_spec", "{α : Type*} [LinearOrder α] [Fintype α] {U : Finset α} {F : Finset (Qnet α)} {t : Search.Plan (Finset α)}"),
    "mandatory_spec": ("Inference", "Window.mandatory_spec", "{α : Type*} [LinearOrder α] [Fintype α] {U : Finset α} {F : Finset (Qnet α)} {t : Search.Plan (Finset α)}"),
    "mem_closure": ("Forced", "Window.mem_closure", "{α : Type*} [LinearOrder α] {U : Finset α} {F : Finset (Qnet α)} {q : Qnet α}"),
    "closure_contains": ("Forced", "Window.closure_contains", "{α : Type*} [LinearOrder α] {U : Finset α} {F : Finset (Qnet α)}"),
    "closure_mono": ("Forced", "Window.closure_mono", "{α : Type*} [LinearOrder α] {U : Finset α} {F : Finset (Qnet α)} {G : Finset (Qnet α)}"),
    "closure_models": ("Forced", "Window.closure_models", "{α : Type*} [LinearOrder α] {U : Finset α} {F : Finset (Qnet α)} {x : Finset α → Qnet α}"),
    "closure_idempotent": ("Forced", "Window.closure_idempotent", "{α : Type*} [LinearOrder α] {U : Finset α} {F : Finset (Qnet α)}"),
    "infer_none": ("Forced", "Window.infer_none", "{α : Type*} [LinearOrder α] [Fintype α] {U : Finset α} {F : Finset (Qnet α)} {t : Search.Plan (Finset α)}"),
    "infer_some": ("Forced", "Window.infer_some", "{α : Type*} [LinearOrder α] [Fintype α] {U : Finset α} {F : Finset (Qnet α)} {t : Search.Plan (Finset α)}"),
    "displayed_implies_between": ("NormalForm", "displayed_implies_between", "{α : Type*}"),
    "singleCycle_displays_iff": ("NormalForm", "singleCycle_displays_iff", "{α : Type*}"),
    "single_cycle_normal_form": ("NormalForm", "single_cycle_normal_form", "{α : Type*}"),
    "compatibility_iff_betweenness": ("NormalForm", "compatibility_iff_betweenness", "{α : Type*}"),
    "networkScore_le_frontier": ("NormalForm", "networkScore_le_frontier", "{α : Type*}"),
    "singleCycle_score": ("NormalForm", "singleCycle_score", "{α : Type*}"),
    "weighted_threshold_equivalence": ("NormalForm", "weighted_threshold_equivalence", "{α : Type*}"),
    "credit_append": ("Gain", "Opt.credit_append", "{α : Type*}"),
    "credit_full": ("Gain", "Opt.credit_full", "{α : Type*}"),
    "solve_optimal": ("Optimize", "Opt.solve_optimal", "{α : Type*} [DecidableEq α] {F : Finset (Triple α)} {U : Finset α}"),
    "network_optimum": ("Optimize", "Opt.network_optimum", "{α : Type*} [DecidableEq α] {F : Finset (Triple α)} {U : Finset α}"),
    "decision": ("Optimize", "Opt.decision", "{α : Type*} [DecidableEq α] {F : Finset (Triple α)} {U : Finset α}"),
    "sparse_support_closed": ("Obstruction", "sparse_support_closed", "{α : Type*}"),
    "lift_closed_iff": ("Obstruction", "lift_closed_iff", "{α : Type*}"),
    "fano_support_injective": ("Obstruction", "fano_support_injective", ""),
    "fano_support_intersection": ("Obstruction", "fano_support_intersection", ""),
    "fano_size": ("Obstruction", "fano_size", ""),
    "fano_all_rules_closed": ("Obstruction", "fano_all_rules_closed", ""),
    "head_not_between": ("Obstruction", "head_not_between", "{α : Type*}"),
    "fano_no_network": ("Obstruction", "fano_no_network", ""),
    "fano_exact_maximum": ("Obstruction", "fano_exact_maximum", ""),
    "fano_network_exact_maximum": ("Obstruction", "fano_network_exact_maximum", ""),
    "numbered_safe": ("Girth", "Sparse.numbered_safe", ""),
    "escape_exists": ("Escape", "Sparse.escape_exists", "{α : Type*} [DecidableEq α] {d : ℕ} {s : Color → α → α} {F : Finset α}"),
    "private_lower": ("Private", "Sparse.private_lower", "{α : Type*} [DecidableEq α] {d : ℕ} {s : Color → α → α} {F : Finset α}"),
    "hit_once": ("Private", "Sparse.hit_once", "{α : Type*} [DecidableEq α] {d : ℕ} {s : Color → α → α}"),
    "order_of_fit": ("Ranks", "Sparse.order_of_fit", "{α : Type*}"),
    "repair": ("Repair", "Sparse.repair", "{α : Type*} [Fintype α] [DecidableEq α] {d : ℕ} {s : Color → α → α} {F : Finset α} {f : α → ℚ}"),
    "protect": ("Repair", "Sparse.protect", "{α : Type*} [Fintype α] [DecidableEq α] {d : ℕ} {s : Color → α → α} {F : Finset α}"),
    "local_fit": ("Repair", "Sparse.local_fit", "{α : Type*} [Fintype α] [DecidableEq α] {d : ℕ} {s : Color → α → α} {F : Finset α}"),
    "anchored_consequence": ("Anchored", "Sparse.anchored_consequence", "{α : Type*} [Fintype α] [DecidableEq α] {d : ℕ} {s : Color → α → α} {F : Finset α} {a b c : α}"),
    "breaks_ordered": ("Swap", "Sparse.breaks_ordered", ""),
    "breaks_swapped": ("Swap", "Sparse.breaks_swapped", ""),
    "avoid_pair": ("Unanchored", "Sparse.avoid_pair", "{α : Type*} [Fintype α] [DecidableEq α] {s : Color → α → α} {k : ℕ} {a b c d g h : α}"),
    "unanchored_counterexample": ("Unanchored", "Sparse.unanchored_counterexample", "{α : Type*} [Fintype α] [DecidableEq α] {s : Color → α → α} {F : Finset α} {k : ℕ} {a b c d : α}"),
    "impossible": ("Barrier", "Sparse.impossible", "{α : Type*} [DecidableEq α] {d : ℕ} {s : Color → α → α} [Fintype α] [Nonempty α]"),
    "bounded_premises": ("Barrier", "Sparse.bounded_premises", "{α : Type*} [DecidableEq α] {d : ℕ} {s : Color → α → α} [Fintype α] [Nonempty α]"),
    "no_bounded_rules": ("Barrier", "Sparse.no_bounded_rules", ""),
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
        if module in {"Optimize","Search"}:
            body = re.sub(r"(?<!\.)\bsolve\b", ("Opt." if module == "Optimize" else "Search.") + "solve", body)
        heads[key] = (label, body)
    return files, heads


def wrappers(heads, challenge):
    imports = ["ForcedDefs","BarrierDefs","OptDefs","SwapDefs"] if challenge else ["Main"]
    out = ["module", ""]
    out += ["public import " + LIBRARY + "." + m for m in imports]
    out += ["", "set_option autoImplicit false", "", "@[expose] public section",
            "noncomputable section", "", "namespace " + NAMESPACE,
            "open AnchoredCycle AnchoredCycle.Sparse AnchoredCycle.Search AnchoredCycle.Opt AnchoredCycle.Window",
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
