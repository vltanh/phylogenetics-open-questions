#!/usr/bin/env python3
"""Generate or check the independent Palomar statement environments.

The Challenge imports only Mathlib. The Solution imports the substantive
development, but not the Challenge. Both restate the definitions in a fresh
namespace; all targets are copied literally from the library headers.
This is a source synchronization check, not a Lean elaboration check.
"""

import argparse
import json
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
PACKAGE = ROOT / "palomar" / "PathCubics"
TARGETS = [
    ("Words", "stepWord_counts", "L i", "Lemma 1: actual word columns"),
    ("Words", "no_up_word_classification", "L w hlen hup", "Lemma 1: no-reverse word classification"),
    ("Presentation", "atomColumn_is_word_counts", "L v", "Lemma 1: symbols are actual words"),
    ("WordFibres", "zero_up_monomial_expands", "u hup", "Lemma 1: derive actual word support and statistics"),
    ("WordFibres", "word_fibre_normal_form", "u hu", "Lemma 1: actual full-word cubic fibre normalization"),
    ("WordFibres", "wordInFibre_iff_columns", "hL hs u", "Lemma 1: full transition columns force cubic degree"),
    ("WordFibres", "expandMono_injective", "L", "Lemma 1: no identifications under actual-word expansion"),
    ("WordFibres", "expandMono_shares_iff", "u v", "Lemma 1: actual-word variable-sharing relation"),
    ("WordFibres", "expanded_vertex_in_fibre", "v", "Lemma 1: every displayed monomial is in the actual fibre"),
    ("Reversal", "count_reverse", "a b w", "Lemma 1: reversal of actual transition counts"),
    ("Reversal", "up_word_fibre_normal_form", "u hu", "Lemma 1: actual fibre in the other orientation"),
    ("Reversal", "upWordInFibre_iff_columns", "hL hs u", "Lemma 1: reversed fibre has no extra degree assumption"),
    ("Reversal", "up_expanded_vertex_in_fibre", "v", "Lemma 1: every reversed displayed monomial is valid"),
    ("Reversal", "reverseExponents_shares_iff", "u v", "Lemma 1: reversal preserves the actual quadratic graph"),
    ("Fibres", "fibre_normal_form", "u hu", "Lemma 1: compressed monomial normalization"),
    ("Fibres", "asMono_injective", "", "Lemma 1: unique monomial encoding"),
    ("Fibres", "quadraticConnected_iff", "u v", "Lemma 1: exactly two quadratic components"),
    ("Pairs", "low_card", "L s hs", "Lemma 1: first component size"),
    ("Pairs", "high_card", "L s hL hs", "Lemma 1: second component size"),
    ("Pairs", "bridge_card", "L s hL hs", "Corollary 3: number of bridges in a fibre"),
    ("Bridges", "connects_iff_nonempty", "L s hL hs S", "Theorem 2: connectivity criterion"),
    ("Bridges", "minimalBridges_iff_card_one", "L s hL hs S", "Theorem 2: minimal graph bridges"),
    ("Bridges", "cubic_index_card", "L", "Theorem 2: number of indexed fibres"),
    ("Bridges", "cubic_part_card_fourth_power", "L hL", "Corollary 3: all independent bridge choices"),
    ("Bridges", "indispensable_count", "L hL", "Corollary 3: forced bridge indices"),
    ("Presentation", "pair_difference_lower", "K o p q", "Equation (1): genuine quadratic invariants"),
    ("Presentation", "slide_reduction", "K o b c", "Equation (1): polynomial replacement identity"),
    ("Presentation", "slide_in_kernel", "K o b", "Section 2: valid cubic invariants"),
    ("Presentation", "selected_ideal_eq", "K L c", "Section 2: restricted presentation equality"),
    ("Presentation", "presented_ideal_le_kernel", "K L", "Section 2: restricted presentation lies in kernel"),
    ("FullWords", "embed_parameterMap", "K L f", "Section 2: commutation with actual word parameterization"),
    ("FullWords", "full_selected_ideal_eq", "K L c", "Section 2: unconditional full-word presentation equality"),
    ("FullWords", "full_path_selected_eq_kernel", "K L c hHT", "Section 2: explicit published spanning input"),
]


def header(module, name):
    text = (ROOT / "PathCubics" / f"{module}.lean").read_text()
    match = re.search(rf"\btheorem {re.escape(name)}\b[\s\S]*? := by", text)
    if not match:
        raise ValueError(f"Missing theorem header: {module}.{name}")
    return match.group(0)[:-len(" := by")]


def shared_definitions():
    text = (ROOT / "PathCubics" / "Defs.lean").read_text()
    base = text.split("namespace PathCubics\n", 1)[1].rsplit("\nend PathCubics", 1)[0]
    words = (ROOT / "PathCubics" / "WordFibres.lean").read_text()
    extra = words.split("-- BEGIN WORD-FIBRE DEFINITIONS\n", 1)[1].split("-- END WORD-FIBRE DEFINITIONS", 1)[0]
    reverse = (ROOT / "PathCubics" / "Reversal.lean").read_text()
    reversal = reverse.split("-- BEGIN REVERSAL DEFINITIONS\n", 1)[1].split("-- END REVERSAL DEFINITIONS", 1)[0]
    return base + "\n\n" + extra + "\n\n" + reversal


def outputs():
    defs = shared_definitions()
    common = "namespace PathCubicsChallenge\n\n-- BEGIN INDEPENDENT DEFINITIONS\n" + defs + "\n-- END INDEPENDENT DEFINITIONS\n\n"
    challenge = "import Mathlib\n\n/- Independent statements; only the named targets are intentional holes. -/\n" + common
    solution = "import PathCubics.Main\n\n/- Does not import the Challenge. Shared definitions are repeated independently. -/\n" + common
    for module, name, args, label in TARGETS:
        h = header(module, name)
        challenge += f"/-- {label}. -/\n{h} := by\n  sorry\n\n"
        solution += f"/-- {label}; source-reviewed, uncompiled proof draft. -/\n{h} := by\n  exact PathCubics.{name}" + (f" {args}" if args else "") + "\n\n"
    challenge += "end PathCubicsChallenge\n"
    solution += "end PathCubicsChallenge\n"
    comparator = {
        "challenge_module": "PathCubics.Challenge",
        "solution_module": "PathCubics.Solution",
        "theorem_names": [f"PathCubicsChallenge.{t[1]}" for t in TARGETS],
        "definition_names": [],
        "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
        "enable_nanoda": True,
    }
    audit = "import PathCubics.Main\n\n-- Prepared only; no axiom audit has been executed.\n"
    audit += "\n".join(f"#print axioms PathCubics.{t[1]}" for t in TARGETS) + "\n"
    return {
        PACKAGE / "Challenge.lean": challenge,
        PACKAGE / "Solution.lean": solution,
        PACKAGE / "comparator.json": json.dumps(comparator, indent=2) + "\n",
        ROOT / "scripts" / "Audit.lean": audit,
    }


def strip_comments(text):
    result, i, depth = [], 0, 0
    while i < len(text):
        if text[i:i+2] == "/-":
            depth += 1
            i += 2
        elif depth and text[i:i+2] == "-/":
            depth -= 1
            i += 2
        elif depth:
            i += 1
        elif text[i:i+2] == "--":
            j = text.find("\n", i)
            i = len(text) if j < 0 else j
        else:
            result.append(text[i])
            i += 1
    if depth:
        raise ValueError("Unclosed Lean comment")
    return "".join(result)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    failures = []
    for path, expected in outputs().items():
        if args.check:
            if not path.exists() or path.read_text() != expected:
                failures.append(str(path.relative_to(ROOT)))
        else:
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(expected)
    for path in [*sorted((ROOT / "PathCubics").glob("*.lean")), PACKAGE / "Solution.lean"]:
        if re.search(r"\b(sorry|admit|axiom|native_decide)\b", strip_comments(path.read_text())):
            failures.append(f"Unexpected proof hole or trust extension: {path.relative_to(ROOT)}")
    if failures:
        raise SystemExit("\n".join(failures))
    print(f"{len(TARGETS)} target headers and independent definitions synchronized; no source proof holes outside Challenge.")


if __name__ == "__main__":
    main()
