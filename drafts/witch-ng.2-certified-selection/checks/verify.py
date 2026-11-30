#!/usr/bin/env python3
"""Independent path enumeration, exact training, selection and operation checks.

Run from any directory. This does not invoke Lean or a Palomar verifier.
"""
from __future__ import annotations

from fractions import Fraction as F
from itertools import product
from pathlib import Path
import json
import random
import time

from selector import (
    Automaton, DNA, build_index, envelope, exhaustive_top_k, family_rows,
    greedy_seven, profile_from_rows, seven_models, top_k,
)


def enumerate_paths(model: Automaton, word: str) -> F:
    """Independent exhaustive sum; no dynamic programming or envelope code."""
    weights = {(u, v, a): w for u, v, a, w in model.transitions}
    ans = F(0)
    for states in product(range(len(model.start)), repeat=len(word) + 1):
        value = model.start[states[0]] * model.finish[states[-1]]
        for i, a in enumerate(word):
            value *= weights.get((states[i], states[i + 1], a), F(0))
        ans += value
    return ans


def random_model(rng: random.Random, states: int, name: str) -> Automaton:
    return Automaton(
        name, tuple(F(rng.randrange(5), 5) for _ in range(states)),
        tuple(F(rng.randrange(5), 5) for _ in range(states)),
        tuple((u, v, a, F(rng.randrange(5), 5))
              for u in range(states) for v in range(states) for a in "AC"),
    )


def code_profile(bits: str, name: str, low: F = F(1, 10)) -> Automaton:
    length = len(bits)
    transitions = []
    for i, bit in enumerate(bits):
        preferred = "A" if bit == "0" else "C"
        for symbol in DNA:
            transitions.append((i, i + 1, symbol, 1 - 3 * low if symbol == preferred else low))
    return Automaton(name, (F(1),) + (F(0),) * length,
                     (F(0),) * length + (F(1),), tuple(transitions))


def expanded_family(k: int, t: int):
    """Train every node of a binary refinement of the four row groups."""
    blocks = family_rows(t)
    models: list[Automaton] = []
    children: dict[int, tuple[int, int]] = {}
    hidden: list[int] = []

    def subtree(parts: list[list[str]], prefix: str) -> int:
        idx = len(models)
        rows = [row for block in parts for row in block]
        models.append(profile_from_rows(prefix, rows))
        if len(parts) > 1:
            cut = len(parts) // 2
            children[idx] = (subtree(parts[:cut], prefix + "0"),
                             subtree(parts[cut:], prefix + "1"))
        elif prefix.startswith("A1"):
            hidden.append(idx)
        return idx

    root_rows = [row for block in blocks for _ in range(k) for row in block]
    models.append(profile_from_rows("root", root_rows))
    models.append(profile_from_rows("A", (blocks[0] + blocks[1]) * k))
    models.append(profile_from_rows("B", (blocks[2] + blocks[3]) * k))
    children[0] = (1, 2)
    children[1] = (subtree([blocks[0]] * k, "A1"), subtree([blocks[1]] * k, "A2"))
    children[2] = (subtree([blocks[2]] * k, "B1"), subtree([blocks[3]] * k, "B2"))

    def search(stop: bool):
        visited = {0}
        current = 0
        word = "AC" * t
        scores = {0: models[0].score(word)}
        while current in children:
            pair = children[current]
            for i in pair:
                scores[i] = models[i].score(word)
                visited.add(i)
            best = min(visited, key=lambda i: (-scores[i], i))
            if stop and all(scores[i] < scores[best] for i in pair):
                break
            current = min(pair, key=lambda i: (-scores[i], i))
        return visited, max(scores.values())

    return models, hidden, search


def main() -> dict:
    rng = random.Random(20261129)
    counts = {"enumerated_forward_cases": 0, "random_top_k_cases": 0,
              "envelope_domination_checks": 0, "training_formula_checks": 0,
              "seven_node_search_checks": 0, "fixed_k_search_checks": 0,
              "normalization_checks": 0}

    for trial in range(60):
        states = 2 + trial % 2
        n = 2 + trial % 8
        models = [random_model(rng, states, f"h{i}") for i in range(n)]
        word = "".join(rng.choice("AC") for _ in range(trial % 5))
        for model in models[:2]:
            assert model.score(word) == enumerate_paths(model, word)
            counts["enumerated_forward_cases"] += 1
        merged = models[0]
        for model in models[1:]:
            merged = envelope(merged, model)
        bound = merged.score(word)
        for model in models:
            assert model.score(word) <= bound
            counts["envelope_domination_checks"] += 1
        index = build_index(models)
        for k in {1, n, max(1, n // 2)}:
            result = top_k(index, word, k)
            assert result.ranked == exhaustive_top_k(models, word, k)
            assert result.envelope_evaluations <= 2 * n - 1
            counts["random_top_k_cases"] += 1

    # Ties, empty words, zero paths and nontrivial model-ID order.
    tie_models = [code_profile("0101", f"tie{i}") for i in range(17)]
    for word in ("ACAC", "CCCC", "", "G"):
        for k in range(1, 18):
            index = build_index(tie_models, reversed(range(17)))
            assert top_k(index, word, k).ranked == exhaustive_top_k(tie_models, word, k)
            counts["random_top_k_cases"] += 1

    formula_bases = [F(559, 2352), F(425, 1936), F(437, 1936),
                     F(4, 9), F(5, 144), F(5, 24), F(5, 24)]
    sizes = [80, 40, 40, 20, 20, 20, 20]
    examples = []
    for t in range(13):
        models = seven_models(t)
        word = "AC" * t
        scores = [model.score(word) for model in models]
        expected = [n * b ** t for n, b in zip(sizes, formula_bases)]
        assert scores == expected
        counts["training_formula_checks"] += len(models)
        for stop in (False, True):
            chosen, visited = greedy_seven(models, word, stop)
            assert chosen == 0
            if t > 0 and not stop:
                assert visited == [0, 1, 2, 5, 6]
            if stop:
                assert visited == [0, 1, 2]
            counts["seven_node_search_checks"] += 1
        ratio = scores[0] / scores[3]
        assert ratio == 4 * F(1677, 3136) ** t
        if t >= 3:
            assert max(range(7), key=scores.__getitem__) == 3
        if t in (3, 6, 12):
            examples.append({"motifs": t, "length": 2*t,
                             "greedy_to_optimal_ratio": str(ratio),
                             "ratio_approx": float(ratio)})
        # WITCH's selected supports use a_h c_h,e / Z. A common Z preserves
        # every pairwise objective ordering, including nonunit occupancy c.
        z = sum(scores)
        supports = [sum(scores[i] * (i + j + 1) for i in (0, 3, 5))
                    for j in range(4)]
        for x in supports:
            for y in supports:
                assert (x <= y) == (x / z <= y / z)
                counts["normalization_checks"] += 1

    fixed_k = []
    for k in (1, 2, 3, 10, 16):
        t = 6 * k
        models, hidden, run_search = expanded_family(k, t)
        assert len(hidden) == k
        value = 20 * F(4, 9) ** t
        for i in hidden:
            assert models[i].score("AC" * t) == value
        for stop in (False, True):
            visited, best = run_search(stop)
            assert not (set(hidden) & visited)
            assert best <= 80 * k * F(1, 4) ** t < value
            counts["fixed_k_search_checks"] += 1
        fixed_k.append({"k": k, "motifs": t, "query_length": 2*t,
                        "candidate_models": len(models), "hidden_winners_at_least": k})

    # A controlled separated-profile example: index build is excluded from
    # query times, because the index is reusable. This is not biological data.
    models = [code_profile(f"{i:010b}", f"code{i}") for i in range(1024)]
    start = time.perf_counter()
    index = build_index(models)
    build_seconds = time.perf_counter() - start
    operation_examples = []
    for k in (1, 10):
        start = time.perf_counter()
        result = top_k(index, "A" * 10, k)
        selector_seconds = time.perf_counter() - start
        start = time.perf_counter()
        exhaustive = exhaustive_top_k(models, "A" * 10, k)
        exhaustive_seconds = time.perf_counter() - start
        assert result.ranked == exhaustive
        operation_examples.append({
            "case": "separated_positive_profiles", "models": len(models), "k": k,
            "forward_evaluations": result.envelope_evaluations,
            "exact_leaf_evaluations": result.exact_leaf_evaluations,
            "exhaustive_forward_evaluations": len(models),
            "selector_seconds": selector_seconds,
            "exhaustive_seconds": exhaustive_seconds,
        })
    # Every internal envelope can be strictly overoptimistic. Here all internal
    # nodes must be expanded before any leaf is emitted: exactly 2H-1 calls.
    h = 16
    models = [code_profile("0" * i + "1" + "0" * (h-i-1), str(i)) for i in range(h)]
    result = top_k(build_index(models), "A" * h, 1)
    assert result.ranked == exhaustive_top_k(models, "A" * h, 1)
    assert result.envelope_evaluations == 2 * h - 1
    operation_examples.append({"case": "loose_envelope_worst_case", "models": h, "k": 1,
                               "forward_evaluations": result.envelope_evaluations,
                               "exhaustive_forward_evaluations": h})
    return {"status": "all exact checks passed", "seed": 20261129,
            "lean_compiled": False, "counts": counts, "seven_node_examples": examples,
            "fixed_k_examples": fixed_k, "operation_examples": operation_examples,
            "index_build_seconds_for_1024": build_seconds,
            "scope": "Exact rational prototype and synthetic models; no HMMER integration or biological accuracy claim."}


if __name__ == "__main__":
    result = main()
    path = Path(__file__).with_name("results.json")
    path.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps(result, indent=2))
