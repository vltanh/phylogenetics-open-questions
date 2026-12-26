#!/usr/bin/env python3
"""Synchronize independent definitions, exact target headers and proof wrappers."""
from pathlib import Path
import argparse
import json
import re

ROOT = Path(__file__).resolve().parents[1]
# module, declaration, explicit arguments, manuscript correspondence
TARGETS = [
    ("Fitch", "fitch_lower", "T o h", "Theorem 1 proof: lower bound for every actual assignment"),
    ("Fitch", "fitch_attains", "T o b hb", "Theorem 1 proof: constructive Fitch attainer"),
    ("Fitch", "fitch_optimal", "T o", "Theorem 1 proof, minimum over assignments"),
    ("Fitch", "pointwise_map", "p hp0 hp1 T o", "Theorem 1, maximum joint mass per observation"),
    ("Enumeration", "histogram_fold", "t T", "Lemma 2: weighted three-set enumeration, credited background"),
    ("Enumeration", "combine_assoc", "t x y z", "Lemma 2: associative pair product"),
    ("Enumeration", "fold_shape_independent", "t T", "Lemma 2: shape-independent fold, credited background"),
    ("Enumeration", "score_sum", "t T", "Lemma 2: actual leaf-pattern score sum"),
    ("Enumeration", "scorePolynomial_recurrence", "t n", "Lemma 2: classical score-polynomial recurrence"),
    ("Exact", "accuracy_score_formula", "p hp k", "Theorem 1: scaled score polynomial equals accuracy recurrence"),
    ("Exact", "complete_history_optimal", "p hp0 hp1 T", "Theorem 1: all deterministic vertex decoders and an attainer"),
    ("Exact", "randomized_history_bound", "p hp0 hp1 T weights hnonneg hnormal", "Theorem 1: all randomized vertex decoders"),
    ("Exact", "topology_independent", "p hp T U hn", "Theorem 1: tree-shape independence of average optimal success"),
    ("Edges", "edgeRecord_injective", "T o", "Theorem 1: complete endpoint-change record determines hidden states"),
    ("Edges", "complete_edges_optimal", "p hp0 hp1 T", "Theorem 1: all deterministic edge-record decoders and an attainer"),
    ("Edges", "randomized_edges_bound", "p hp0 hp1 T weights hnonneg hnormal", "Theorem 1: all randomized edge-record decoders"),
    ("ClosedForm", "accuracy_closed_form", "p hp hp1 k", "Theorem 1, equation (3): exact two-root closed form"),
    ("Asymptotics", "root_characteristic", "p hp hp1", "Theorem 3 proof: characteristic equation"),
    ("Asymptotics", "root_bounds", "p hp hp1", "Theorem 3: 1-p <= R <= 1"),
    ("Asymptotics", "root_positive", "p hp hp1", "Theorem 3 proof: positive dominant root"),
    ("Asymptotics", "root_gap_identity", "p hp hp1", "Theorem 3, exact root-gap identity"),
    ("Asymptotics", "root_lt_one", "p hp hp1", "Theorem 3 proof: strict decay at fixed positive p"),
    ("Asymptotics", "root_global_gap", "p hp hp1", "Theorem 3: global quadratic root-gap bounds"),
    ("Asymptotics", "accuracy_bounds", "p hp hp1 k", "Theorem 3: (1-p)R^k <= accuracy <= R^k"),
    ("Asymptotics", "accuracy_positive", "p hp hp1 k", "Theorem 3: positive finite accuracy"),
    ("Asymptotics", "root_quadratic_bounds", "p hp hp1", "Theorem 3 proof: third-order root certificates"),
    ("Asymptotics", "root_log_error", "p hp hp1", "Theorem 3 proof: sharp logarithmic root estimate"),
    ("Asymptotics", "accuracy_log_bounds", "p hp hp1 k", "Theorem 3 proof: logarithm of the recurrence sandwich"),
    ("Asymptotics", "accuracy_global_log_upper", "p hp hp1 k", "Theorem 3: global logarithmic upper bound"),
    ("Asymptotics", "accuracy_global_upper", "p hp hp1 k", "Corollary 4 proof: global exponential upper bound"),
    ("Asymptotics", "accuracy_log_error", "p hp hp1 k", "Theorem 3, finite-size logarithmic error"),
    ("Limits", "accuracy_log_critical_window", "p k lam hp hp0 hscale", "Corollary 4 proof: logarithmic critical window"),
    ("Limits", "accuracy_critical_window", "p k lam hp hp0 hscale", "Corollary 4(i): general-filter critical window with p -> 0"),
    ("Limits", "flip_tends_zero_of_scale", "p k hp hscale", "Corollary 4(ii) proof: vanishing scale forces p -> 0"),
    ("Limits", "accuracy_consistency_iff", "p hp hpHalf", "Corollary 4(ii): scalar consistency iff scale -> 0"),
    ("Limits", "accuracy_tends_zero_of_scale_top", "p hp hpHalf hscale", "Corollary 4(iii): scalar sufficient vanishing condition"),
    ("Limits", "accuracy_global_log_lower", "p hp hpHalf k", "Theorem 3: global logarithmic lower bound"),
    ("Limits", "accuracy_vanishing_iff", "p hp hpHalf", "Corollary 4(iii): scalar vanishing iff scale -> infinity"),
    ("Main", "flip_tends_zero_of_finite_scale", "p lam hp hscale", "Corollary 4(i) proof: bounded finite-scale limit forces p -> 0"),
    ("Main", "accuracy_sequence_window", "p lam hp hscale", "Corollary 4(i): sequence window without separate p -> 0 premise"),
    ("Main", "tree_critical_window", "p lam hp hpHalf T hn hscale", "Corollary 4(i): arbitrary tree shapes, exact finite-scale hypotheses"),
    ("Main", "tree_consistency_iff", "p hp hpHalf T hn", "Corollary 4(ii): arbitrary tree shapes, both directions"),
    ("Main", "tree_vanishing_iff", "p hp hpHalf T hn", "Corollary 4(iii): arbitrary tree shapes, both directions"),
    ('Prior', 'priorCombine_sym', 't L R hL hR', 'Theorem 5, prior histogram'),
    ('Prior', 'priorHist_sym', 't T', 'Theorem 5, prior histogram'),
    ('Prior', 'priorHist_nonnegative', 't ht T', 'Theorem 5, prior histogram'),
    ('Prior', 'priorHist_tie_bound', 't ht T', 'Theorem 5, prior histogram'),
    ('Prior', 'parent_optimum', 'T o b', 'Theorem 5, prior histogram'),
    ('Prior', 'prior_pointwise', "p a hp hp' ha ha' T o", 'Theorem 5, prior histogram'),
    ('Prior', 'prior_pair', 't T', 'Theorem 5, prior histogram'),
    ('Prior', 'prior_negative', 't T', 'Theorem 5, prior histogram'),
    ('Prior', 'prior_sum', 'p a ht T', 'Theorem 5, prior histogram'),
    ('Prior', 'prior_optimal', "p a hp hp' ha ha' T", 'Theorem 5, prior histogram'),
    ('Prior', 'gain_identity', "a u ha ha' _hu hu'", 'Theorem 6, root split'),
    ('Prior', 'prior_expansion', "p a hp hp' ha ha' T hT", 'Theorem 6, root split'),
    ('Prior', 'split_formula', "p a hp hp' ha ha' l r", 'Theorem 6, root split'),
    ('Prior', 'gain_strict', "a t ht ht'", 'Theorem 6, root split'),
    ('Prior', 'size_bounds', 't ht m n', 'Theorem 6, root split'),
    ('Prior', 'size_separation', 't ht m', 'Theorem 6, root split'),
    ('Prior', 'prior_bounds', "p a hp hp' ha ha' T", 'Corollary 7, uniform prior error'),
    ('Prior', 'prior_error', "p a hp hp' ha ha' T k hn", 'Corollary 7, uniform prior error'),
    ('Prior', 'prior_limits', "p a hp hp' ha ha' T hn c", 'Corollary 7, uniform prior error'),
    ('Prior', 'rounding_bounds', "r hr hr' n x y h", 'Theorem 8, rounding error'),
    ('Prior', 'relative_error', "e he he' n hn x y h", 'Theorem 8, rounding error'),
]


def render():
    definitions = (ROOT / "CompleteHistory/Defs.lean").read_text()
    start = definitions.index("-- BEGIN SHARED DEFINITIONS")
    stop = definitions.index("-- END SHARED DEFINITIONS") + len("-- END SHARED DEFINITIONS")
    shared = definitions[start:stop]
    lead = ("\nnamespace CompleteHistoryChallenge\n\nopen CompleteHistory Filter\n"
            "open scoped BigOperators Topology\n\n")
    challenge = "import Mathlib\n\n" + shared + "\n" + lead
    solution = "import CompleteHistory.Prior\n" + lead
    for module, name, args, _ in TARGETS:
        source = (ROOT / f"CompleteHistory/{module}.lean").read_text()
        start = source.index(f"theorem {name} ")
        stop = source.index(":= by", start)
        header = source[start:stop] + ":= by\n"
        challenge += header + "  sorry\n\n"
        solution += header + f"  exact CompleteHistory.{name} {args}\n\n"
    ending = "end CompleteHistoryChallenge\n"
    comparator = {
        "challenge_module": "CompleteHistory.Challenge",
        "solution_module": "CompleteHistory.Solution",
        "theorem_names": ["CompleteHistoryChallenge." + item[1] for item in TARGETS],
        "definition_names": [],
        "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
        "enable_nanoda": True,
    }
    audit = "import CompleteHistory.Solution\n\n" + "\n".join(
        "#print axioms CompleteHistoryChallenge." + item[1] for item in TARGETS) + "\n"
    return {
        "palomar/CompleteHistory/Challenge.lean": challenge + ending,
        "palomar/CompleteHistory/Solution.lean": solution + ending,
        "palomar/CompleteHistory/comparator.json": json.dumps(comparator, indent=2) + "\n",
        "scripts/Audit.lean": audit,
    }


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    for filename, expected in render().items():
        path = ROOT / filename
        if args.check:
            assert path.read_text() == expected, "source mismatch: " + filename
        else:
            path.write_text(expected)
    for path in ROOT.rglob("*.lean"):
        if path.name == "Challenge.lean" or path.relative_to(ROOT).parts[0] not in ("CompleteHistory", "palomar", "scripts"):
            continue
        source = re.sub(r"/-.*?-/", "", path.read_text(), flags=re.S)
        source = re.sub(r"--[^\n]*", "", source)
        assert not re.search(r"\b(sorry|admit|axiom|native_decide|unsafe)\b", source), path
    print("Shared definitions, headers and admission checks passed.")


if __name__ == "__main__":
    main()
