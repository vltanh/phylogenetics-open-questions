#!/usr/bin/env python3
"""Generate independent Challenge/Solution, and check source correspondence.

This is a textual audit only. It never invokes Lean, Lake, or a kernel.
"""

from pathlib import Path
import hashlib
import json
import re

BASE = Path(__file__).resolve().parents[1]
MODULES = [
    "Defs", "Graph", "Fibers", "Prior", "Completion",
    "PartitionExtension", "OrderedCompletion", "Contraction",
]
TARGETS = [
    "pattern_feasible_iff", "universal_patterns_iff_forest",
    "corrected_fiber_mass", "corrected_nonnegative", "corrected_normalized",
    "corrected_expectation", "corrected_unique", "uncorrected_fiber_mass",
    "bernoulli_normalized", "bernoulli_marginal", "forest_prior_pattern_law",
    "forest_prior_nonnegative", "forest_prior_positive", "forest_prior_normalized",
    "forest_prior_marginal", "forest_prior_unique", "deterministic_marginals_realizable",
    "forest_iff_universal_marginals", "positive_product_law_iff_forest",
    "history_cardinality", "unrank_completion_bijective", "rank_old_interval",
    "rank_new_interval", "completion_transition_normalized", "sequential_mass_uniform",
    "sequential_mass_normalized", "tree_completion_count",
    "extension_cardinality", "parent_extension_cardinality", "weighted_extension_sum",
    "completed_cardinality", "actual_completion_uniform", "actual_completion_normalized",
    "fiber_count_contraction", "recalibrate_nonnegative", "recalibrate_law_iff",
    "recalibrate_normalized", "recalibrate_unique",
]
DEFINITIONS = [
    "Partition", "pattern", "generated", "omitEdge", "IsForest", "UniversalPatterns",
    "baseMass", "recalibrate", "fiber", "fiberCount", "corrected", "bernoulli", "forestPrior", "equalityMarginal",
    "oldChoices", "History", "completionCount", "completionRankEquiv",
    "rankCompletion", "unrankCompletion", "sequentialMass", "blockSetoid", "blockOf",
    "Extends", "extensionLabel", "extend", "extensionChoice", "extensionEquiv",
    "blockCount", "admissibleExtensionEquiv", "orderedVertices", "orderedEmbedding",
    "rootFlags", "restrictPartition", "properOrder", "completedStepEquiv",
    "actualCompletionMass", "partitionFromSetoid", "contractPartition", "contractionEquiv",
]
COMMAND = re.compile(
    r"(?m)^(?:@\[[^\n]*\]\s*)?(?:(?:noncomputable|private)\s+)*"
    r"(?:def|abbrev|theorem|instance|inductive|structure|namespace|end|universe|variable|"
    r"open|set_option|attribute)\b"
)
THEOREM = re.compile(r"^(?:@\[[^\n]*\]\s*)?(?:private\s+)?theorem\s+(\w+)\b")
DEFINITION = re.compile(
    r"^(?:@\[[^\n]*\]\s*)?(?:(?:noncomputable|private)\s+)*(?:def|abbrev)\s+(\w+)\b"
)


def declaration_spans(text):
    commands = list(COMMAND.finditer(text))
    for i, command in enumerate(commands):
        start = command.start()
        end = commands[i + 1].start() if i + 1 < len(commands) else len(text)
        block = text[start:end]
        match = THEOREM.match(block)
        if match:
            yield match.group(1), start, end, block


def header(block):
    match = re.search(r"\n  \|", block)
    assignment = block.find(":=")
    if match and (assignment < 0 or match.start() < assignment):
        return block[:match.start()].rstrip()
    if assignment >= 0:
        return block[:assignment].rstrip()
    if not match:
        raise ValueError("unrecognized theorem body: " + block[:160])
    return block[:match.start()].rstrip()


def renamed(text):
    return text.replace("namespace ForestPrior\n", "namespace ForestPriorChallenge\nopen Classical\n").replace(
        "end ForestPrior\n", "end ForestPriorChallenge\n"
    )


def strip_comments(text):
    # All source comments in this package are nonnested.
    return re.sub(r"--[^\n]*|/\-[\s\S]*?\-/", "", text)


def definition_blocks(text):
    commands = list(COMMAND.finditer(text))
    answer = {}
    for i, command in enumerate(commands):
        end = commands[i + 1].start() if i + 1 < len(commands) else len(text)
        block = text[command.start():end]
        match = DEFINITION.match(block)
        if match:
            answer[match.group(1)] = strip_comments(block).strip()
    return answer


def main():
    sources = {}
    for module in MODULES:
        path = BASE / "ForestPrior" / f"{module}.lean"
        content = path.read_text()
        assert not re.search(r"\b(sorry|admit|axiom|unsafe)\b", strip_comments(content)), path
        sources[module] = re.sub(r"(?m)^import[^\n]*\n", "", content)
    joined = "import Mathlib\n\n" + "\n".join(
        f"/- Source module: {module}.lean -/\n" + content
        for module, content in sources.items()
    )
    spans = list(declaration_spans(joined))
    by_name = {name: block for name, _, _, block in spans}
    assert len(by_name) == len(spans), "duplicate theorem names"
    assert set(TARGETS).issubset(by_name), set(TARGETS) - set(by_name)
    challenge = joined
    for name, start, end, block in reversed(spans):
        if name in TARGETS:
            challenge = challenge[:start] + header(block) + " := by\n  sorry\n\n" + challenge[end:]
    solution, challenge = renamed(joined), renamed(challenge)
    destination = BASE / "palomar" / "ForestPrior"
    destination.mkdir(parents=True, exist_ok=True)
    (destination / "Solution.lean").write_text(solution)
    (destination / "Challenge.lean").write_text(challenge)
    solution_headers = {n: header(b) for n, _, _, b in declaration_spans(solution)}
    challenge_headers = {n: header(b) for n, _, _, b in declaration_spans(challenge)}
    for name in TARGETS:
        assert solution_headers[name] == challenge_headers[name] == header(by_name[name]), name
    solution_defs = definition_blocks(solution)
    challenge_defs = definition_blocks(challenge)
    for name in DEFINITIONS:
        assert solution_defs[name] == challenge_defs[name], name
    assert len(re.findall(r"\bsorry\b", strip_comments(challenge))) == len(TARGETS)
    assert not re.search(r"\b(sorry|admit|axiom|unsafe)\b", strip_comments(solution))
    comparator = {
        "challenge_module": "ForestPrior.Challenge",
        "solution_module": "ForestPrior.Solution",
        "theorem_names": ["ForestPriorChallenge." + name for name in TARGETS],
        "definition_names": [],
        "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
        "enable_nanoda": True,
    }
    (destination / "comparator.json").write_text(json.dumps(comparator, indent=2) + "\n")
    audit = "import ForestPrior.Main\n\n" + "\n".join(
        "#print axioms ForestPrior." + name for name in TARGETS
    ) + "\n"
    (BASE / "scripts" / "Audit.lean").write_text(audit)
    record = {
        "status": "source checks passed",
        "targets": len(TARGETS),
        "selected_definitions": len(DEFINITIONS),
        "source_signatures_match": True,
        "selected_definitions_match": True,
        "solution_is_full_independent_replay": True,
        "proof_source_admissions": 0,
        "challenge_placeholders": len(TARGETS),
        "executed_lean_or_kernel": False,
        "sources": {
            m: hashlib.sha256((BASE / "ForestPrior" / f"{m}.lean").read_bytes()).hexdigest()
            for m in MODULES
        },
        "targets_by_name": TARGETS,
    }
    (BASE / "SOURCE_CHECK.json").write_text(json.dumps(record, indent=2) + "\n")
    print(f"PASS: {len(TARGETS)} exact headers; standalone full replay; no implementation admissions")
    print("Run Lake, the axiom audit and Comparator separately.")


if __name__ == "__main__":
    main()
