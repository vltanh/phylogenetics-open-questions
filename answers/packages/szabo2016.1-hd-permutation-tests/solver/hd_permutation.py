#!/usr/bin/env python3
"""Exact conditional HD-prevalence tests under shared column permutations.

Only H, D, and '-' matter to the statistic; every other amino acid is mapped
to X. Gaps are deleted before searching each row for HD. Columns are labelled,
so repeated columns retain their full multiplicity. Optional fixed strata
restrict permutations to columns in the same stratum. No phylogenetic model
or exchangeability assumption is inferred or fitted by this program.

Run: python solver/hd_permutation.py solver/example.json
"""

from __future__ import annotations

import argparse
from collections import Counter, defaultdict
from dataclasses import dataclass
from fractions import Fraction
from itertools import permutations, product
import json
from math import comb, factorial, prod
from pathlib import Path
import random
from typing import Callable, Iterable, Sequence


class StateLimitExceeded(RuntimeError):
    """An exact calculation exceeded its state budget; no p-value is returned."""


def normalize_rows(rows: Sequence[str]) -> tuple[str, ...]:
    if not rows:
        raise ValueError("at least one alignment row is required")
    if any(not isinstance(row, str) for row in rows):
        raise ValueError("alignment rows must be strings")
    if len({len(row) for row in rows}) != 1:
        raise ValueError("alignment rows must have equal lengths")
    normalized = []
    for row in rows:
        converted = []
        for letter in row.upper():
            if letter in "HD-":
                converted.append(letter)
            elif "A" <= letter <= "Z":
                converted.append("X")
            else:
                raise ValueError("use amino-acid letters and '-' for gaps")
        normalized.append("".join(converted))
    return tuple(normalized)


def literal_mask(rows: Sequence[str], order: Sequence[int] | None = None) -> int:
    """Independent definition: reorder, remove gaps, search for the substring HD."""
    rows = normalize_rows(rows)
    width = len(rows[0])
    if order is None:
        order = tuple(range(width))
    if sorted(order) != list(range(width)):
        raise ValueError("order must be a permutation of the column indices")
    result = 0
    for index, row in enumerate(rows):
        word = "".join(row[j] for j in order).replace("-", "")
        if "HD" in word:
            result |= 1 << index
    return result


def advance(seen: int, pending_h: int, h: int, d: int, gap: int) -> tuple[int, int]:
    """The three-state per-row automaton; pending_h never includes a seen row."""
    seen_new = seen | (pending_h & d)
    pending_new = ((pending_h & gap) | h) & ~seen_new
    return seen_new, pending_new


@dataclass(frozen=True)
class Problem:
    rows: tuple[str, ...]
    strata: tuple[int, ...]
    # One triple (H rows, D rows, gap rows) for each distinct (stratum, type).
    signatures: tuple[tuple[int, int, int], ...]
    type_strata: tuple[int, ...]
    multiplicities: tuple[int, ...]
    positions_by_stratum: tuple[tuple[int, ...], ...]
    types_by_stratum: tuple[tuple[int, ...], ...]

    @property
    def width(self) -> int:
        return len(self.rows[0])

    @property
    def denominator(self) -> int:
        return prod(factorial(len(group)) for group in self.positions_by_stratum)


def build_problem(rows: Sequence[str], strata: Sequence[object] | None = None) -> Problem:
    rows = normalize_rows(rows)
    width = len(rows[0])
    if strata is None:
        strata = [0] * width
    if len(strata) != width:
        raise ValueError("strata must have one fixed label per original column position")
    label_ids: dict[object, int] = {}
    stratum_ids = []
    for label in strata:
        try:
            stratum_ids.append(label_ids.setdefault(label, len(label_ids)))
        except TypeError as error:
            raise ValueError("stratum labels must be hashable scalar values") from error
    positions = [[] for _ in label_ids]
    types_by_stratum = [[] for _ in label_ids]
    keys: dict[tuple[int, int, int, int], int] = {}
    signatures: list[tuple[int, int, int]] = []
    type_strata: list[int] = []
    multiplicities: list[int] = []
    for j in range(width):
        s = stratum_ids[j]
        positions[s].append(j)
        h = d = gap = 0
        for i, row in enumerate(rows):
            bit = 1 << i
            if row[j] == "H":
                h |= bit
            elif row[j] == "D":
                d |= bit
            elif row[j] == "-":
                gap |= bit
        key = (s, h, d, gap)
        if key not in keys:
            index = len(keys)
            keys[key] = index
            signatures.append((h, d, gap))
            type_strata.append(s)
            multiplicities.append(0)
            types_by_stratum[s].append(index)
        multiplicities[keys[key]] += 1
    return Problem(rows, tuple(stratum_ids), tuple(signatures), tuple(type_strata),
                   tuple(multiplicities), tuple(map(tuple, positions)),
                   tuple(map(tuple, types_by_stratum)))


@dataclass
class ExactDistribution:
    counts: dict[int, int]
    denominator: int
    type_count: int
    state_bound: int
    visited_states: int
    transitions: int
    largest_layer: int

    def tail_count(self, score: Callable[[int], Fraction], threshold: Fraction) -> int:
        return sum(count for mask, count in self.counts.items() if score(mask) >= threshold)


def exact_distribution(problem: Problem, max_states: int | None = 500_000) -> ExactDistribution:
    """Count every labelled, stratum-preserving permutation using exact integers.

    A state stores mixed-radix remaining multiplicities and two disjoint row
    masks. There are at most 3**r * product(m_j+1) states in all layers, and at
    most d outgoing transitions per state. Integer/mask arithmetic is exact;
    this state count does not assert unit bit-cost for arbitrary precision.
    max_states bounds a retained layer; exceeding it raises, never truncates.
    """
    if max_states is not None and max_states < 1:
        raise ValueError("max_states must be positive or null")
    places = []
    radices = []
    volume = 1
    for multiplicity in problem.multiplicities:
        places.append(volume)
        radices.append(multiplicity + 1)
        volume *= multiplicity + 1
    # All remaining-count digits initially equal their maximum digit.
    layer = {(volume - 1, 0, 0): 1}
    visited_states = largest_layer = 1
    transitions = 0
    for step in range(problem.width):
        next_layer: dict[tuple[int, int, int], int] = defaultdict(int)
        allowed_types = problem.types_by_stratum[problem.strata[step]]
        for (remaining_code, seen, pending), weight in layer.items():
            for type_id in allowed_types:
                remaining = (remaining_code // places[type_id]) % radices[type_id]
                if remaining == 0:
                    continue
                next_seen, next_pending = advance(seen, pending, *problem.signatures[type_id])
                target = (remaining_code - places[type_id], next_seen, next_pending)
                next_layer[target] += remaining * weight
                transitions += 1
                if max_states is not None and len(next_layer) > max_states:
                    raise StateLimitExceeded(f"exact DP exceeded {max_states} states at column {step + 1}")
        layer = next_layer
        visited_states += len(layer)
        largest_layer = max(largest_layer, len(layer))
    counts: dict[int, int] = defaultdict(int)
    for (remaining_code, seen, pending), weight in layer.items():
        if remaining_code != 0 or seen & pending:
            raise AssertionError("internal state invariant failed")
        counts[seen] += weight
    if sum(counts.values()) != problem.denominator:
        raise AssertionError("labelled permutation mass failed")
    return ExactDistribution(dict(counts), problem.denominator, len(places),
                             3 ** len(problem.rows) * volume, visited_states,
                             transitions, largest_layer)


def one_row_probability(row: str) -> Fraction:
    """Unstratified marginal HD probability by labelled-adjacency inclusion-exclusion.

    Removing gaps from a uniform permutation leaves a uniform order of nongaps.
    k specified HD adjacencies are possible only when their H and D occurrences
    are distinct. Contracting them leaves (n-k)! labelled orders.
    """
    row = normalize_rows([row])[0].replace("-", "")
    h, d, n = row.count("H"), row.count("D"), len(row)
    avoiding = sum((-1) ** k * comb(h, k) * comb(d, k) * factorial(k) * factorial(n-k)
                   for k in range(min(h, d) + 1))
    return Fraction(factorial(n) - avoiding, factorial(n))


@dataclass(frozen=True)
class CladeStatistic:
    mode: str
    masks: tuple[int, ...]
    sizes: tuple[int, ...]
    baselines: tuple[Fraction, ...]

    def __call__(self, seen: int) -> Fraction:
        values = []
        for mask, size, baseline in zip(self.masks, self.sizes, self.baselines):
            denominator = 1 if self.mode == "count" else size
            values.append(Fraction((seen & mask).bit_count(), denominator) - baseline)
        return max(values)


def make_statistic(problem: Problem, mode: str = "count",
                   clades: Sequence[Sequence[int]] | None = None,
                   min_clade_size: int = 1,
                   max_states: int | None = 500_000) -> CladeStatistic:
    """Build a fixed count or a full scan over supplied candidate clades.

    'scan' uses prevalence. 'centered_scan' subtracts each clade's exact null
    mean prevalence. Candidate clades and strata must be fixed in advance or
    invariant under the randomization group. Singletons usually make a raw
    prevalence scan uninformative; use a justified minimum size or centering.
    """
    if mode not in {"count", "scan", "centered_scan"}:
        raise ValueError("mode must be count, scan, or centered_scan")
    if min_clade_size < 1:
        raise ValueError("min_clade_size must be positive")
    row_count = len(problem.rows)
    if clades is None:
        clades = [list(range(row_count))]
    masks = []
    for clade in clades:
        if any(not isinstance(i, int) or i < 0 or i >= row_count for i in clade):
            raise ValueError("clades use zero-based row indices")
        if len(set(clade)) != len(clade):
            raise ValueError("a taxon cannot occur twice in one clade")
        if len(clade) >= min_clade_size:
            mask = sum(1 << i for i in clade)
            if mask not in masks:
                masks.append(mask)
    if not masks:
        raise ValueError("no candidate clade survives the size requirement")
    if mode == "count" and len(masks) != 1:
        raise ValueError("count mode requires one fixed clade; use scan for multiple candidates")
    sizes = [mask.bit_count() for mask in masks]
    baselines = [Fraction(0)] * len(masks)
    if mode == "centered_scan":
        marginals: list[Fraction] = []
        cache: dict[str, Fraction] = {}
        for row in problem.rows:
            if row not in cache:
                single = exact_distribution(build_problem([row], problem.strata), max_states)
                cache[row] = Fraction(single.counts.get(1, 0), single.denominator)
            marginals.append(cache[row])
        baselines = [sum((marginals[i] for i in range(row_count) if mask >> i & 1), Fraction(0)) / size
                     for mask, size in zip(masks, sizes)]
    return CladeStatistic(mode, tuple(masks), tuple(sizes), tuple(baselines))


def permitted_orders(problem: Problem) -> Iterable[tuple[int, ...]]:
    """Factorial reference enumerator; intended only for independent small checks."""
    groups = problem.positions_by_stratum
    for choices in product(*(permutations(group) for group in groups)):
        order = list(range(problem.width))
        for group, replacement in zip(groups, choices):
            for position, source in zip(group, replacement):
                order[position] = source
        yield tuple(order)


def exhaustive_distribution(problem: Problem) -> Counter[int]:
    return Counter(literal_mask(problem.rows, order) for order in permitted_orders(problem))


def rational_json(value: Fraction) -> dict[str, int | str]:
    return {"numerator": value.numerator, "denominator": value.denominator,
            "text": str(value)}


def exact_test(problem: Problem, statistic: CladeStatistic,
               max_states: int | None = 500_000,
               threshold: Fraction | None = None) -> dict[str, object]:
    observed = statistic(literal_mask(problem.rows))
    threshold = observed if threshold is None else threshold
    distribution = exact_distribution(problem, max_states)
    favorable = distribution.tail_count(statistic, threshold)
    histogram: dict[Fraction, int] = defaultdict(int)
    for mask, count in distribution.counts.items():
        histogram[statistic(mask)] += count
    return {"method": "exact_multiplicity_dp", "mode": statistic.mode,
            "observed_statistic": rational_json(observed),
            "threshold": rational_json(threshold),
            "tail_probability": rational_json(Fraction(favorable, distribution.denominator)),
            "favorable_labelled_permutations": favorable,
            "labelled_permutations": distribution.denominator,
            "score_histogram": [{"score": rational_json(score), "count": count}
                                for score, count in sorted(histogram.items())],
            "distinct_stratum_column_types": distribution.type_count,
            "state_bound": distribution.state_bound,
            "visited_states": distribution.visited_states,
            "largest_layer": distribution.largest_layer,
            "transitions": distribution.transitions,
            "is_observed_threshold_test": threshold == observed}


def monte_carlo_test(problem: Problem, statistic: CladeStatistic, replicates: int,
                     seed: int = 0) -> dict[str, object]:
    """Fixed-B, shared-column randomization with the conservative plus-one rank.

    The mathematical guarantee uses ideal independent uniform permutations;
    this reproducible prototype uses Python's pseudorandom generator.
    The number of simulations is fixed before their scores are observed.
    """
    if not isinstance(replicates, int) or replicates < 0:
        raise ValueError("replicates must be a nonnegative integer fixed in advance")
    rng = random.Random(seed)
    observed = statistic(literal_mask(problem.rows))
    exceedances = 0
    for _ in range(replicates):
        order = list(range(problem.width))
        for group in problem.positions_by_stratum:
            replacement = list(group)
            rng.shuffle(replacement)
            for position, source in zip(group, replacement):
                order[position] = source
        exceedances += statistic(literal_mask(problem.rows, order)) >= observed
    return {"method": "fixed_B_shared_column_monte_carlo", "mode": statistic.mode,
            "observed_statistic": rational_json(observed),
            "replicates": replicates, "exceedances": exceedances, "seed": seed,
            "p_value": rational_json(Fraction(exceedances + 1, replicates + 1))}


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path, help="JSON alignment, optional strata/root, and test settings")
    args = parser.parse_args()
    config = json.loads(args.input.read_text())
    if "root" in config and "strata" in config:
        raise ValueError("supply root or strata, not both; combine classes explicitly in strata")
    strata = config.get("strata", list(config["root"]) if "root" in config else None)
    problem = build_problem(config["rows"], strata)
    max_states = config.get("max_states", 500_000)
    statistic = make_statistic(problem, config.get("mode", "count"), config.get("clades"),
                               config.get("min_clade_size", 1), max_states)
    method = config.get("method", "exact")
    if method == "exact":
        threshold = Fraction(str(config["threshold"])) if "threshold" in config else None
        result = exact_test(problem, statistic, max_states, threshold)
    elif method == "monte_carlo":
        if "threshold" in config:
            raise ValueError("Monte Carlo p-value uses the observed threshold; omit threshold")
        result = monte_carlo_test(problem, statistic, config.get("replicates", 9999), config.get("seed", 0))
    else:
        raise ValueError("method must be exact or monte_carlo")
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
