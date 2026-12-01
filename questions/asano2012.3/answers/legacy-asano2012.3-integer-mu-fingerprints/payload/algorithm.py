#!/usr/bin/env python3
"""Exact-integer fingerprints for path-multiplicity multiset distances.

No full path-count vector is constructed by estimate(). A result is always a
lower bound. The stated failure bound assumes independent uniform weights;
--seed is provided only to make demonstrations reproducible.
"""
from __future__ import annotations

import argparse
from dataclasses import dataclass
from fractions import Fraction
from functools import lru_cache
import heapq
import json
from math import comb
from pathlib import Path
import random
import secrets
from typing import Callable


@dataclass(frozen=True)
class DAG:
    """Vertices are ordered so every child has a smaller index."""
    names: tuple[str, ...]
    children: tuple[tuple[int, ...], ...]
    marks: tuple[str | None, ...]

    def __post_init__(self) -> None:
        if len(self.names) != len(self.children) or len(self.names) != len(self.marks):
            raise ValueError("Node names, children, and marks must have equal lengths")
        if len(set(self.names)) != len(self.names):
            raise ValueError("Node IDs must be unique")
        for i, children in enumerate(self.children):
            if len(set(children)) != len(children):
                raise ValueError("Parallel edges are not supported")
            if any(not isinstance(c, int) or c < 0 or c >= i for c in children):
                raise ValueError("Every child must precede its parent")

    @property
    def edge_count(self) -> int:
        return sum(map(len, self.children))

    @property
    def target_set(self) -> set[str]:
        return {a for a in self.marks if a is not None}


def parse_network(obj: object, mode: str = "leaf") -> DAG:
    """Validate JSON and compute a sink-first topological ordering."""
    if mode not in ("leaf", "marked"):
        raise ValueError("Mode must be leaf or marked")
    if not isinstance(obj, dict) or not isinstance(obj.get("nodes"), list):
        raise ValueError("A network must contain a nodes array")
    records = obj["nodes"]
    if not records:
        if mode == "marked":
            return DAG((), (), ())
        raise ValueError("A network must have at least one vertex")
    names: list[str] = []
    outgoing: dict[str, tuple[str, ...]] = {}
    marks: dict[str, str | None] = {}
    for record in records:
        if not isinstance(record, dict):
            raise ValueError("Each node must be an object")
        name = record.get("id")
        children = record.get("children", [])
        mark = record.get("mark")
        if not isinstance(name, str) or not name:
            raise ValueError("Node IDs must be nonempty strings")
        if name in outgoing:
            raise ValueError(f"Duplicate node ID: {name}")
        if not isinstance(children, list) or any(not isinstance(c, str) for c in children):
            raise ValueError(f"Children of {name} must be a string array")
        if len(set(children)) != len(children):
            raise ValueError(f"Parallel edges at {name}")
        if mark is not None and not isinstance(mark, str):
            raise ValueError("Marks must be strings or null")
        names.append(name)
        outgoing[name] = tuple(children)
        marks[name] = mark
    parents: dict[str, list[str]] = {v: [] for v in names}
    for v in names:
        for c in outgoing[v]:
            if c not in parents:
                raise ValueError(f"Unknown child {c} of {v}")
            parents[c].append(v)
    remaining = {v: len(outgoing[v]) for v in names}
    queue = [v for v in names if remaining[v] == 0]
    heapq.heapify(queue)
    order: list[str] = []
    while queue:
        v = heapq.heappop(queue)
        order.append(v)
        for p in parents[v]:
            remaining[p] -= 1
            if remaining[p] == 0:
                heapq.heappush(queue, p)
    if len(order) != len(names):
        raise ValueError("The directed graph has a cycle")
    if mode == "leaf":
        roots = [v for v in names if not parents[v]]
        if len(roots) != 1:
            raise ValueError("A leaf-marked phylogenetic input must have one root")
        seen: set[str] = set()
        for v in names:
            if not outgoing[v]:
                if marks[v] is None:
                    raise ValueError(f"Leaf {v} has no taxon mark")
                if marks[v] in seen:
                    raise ValueError(f"Duplicate leaf taxon: {marks[v]}")
                seen.add(marks[v])
            elif marks[v] is not None:
                raise ValueError("Internal marks require --mode marked")
    index = {v: i for i, v in enumerate(order)}
    return DAG(tuple(order), tuple(tuple(index[c] for c in outgoing[v]) for v in order),
               tuple(marks[v] for v in order))


def scalar_sweep(network: DAG, weights: dict[str, int]) -> tuple[list[int], int]:
    """One exact integer addition per directed edge, with stored older values."""
    values: list[int] = []
    additions = 0
    for mark, children in zip(network.marks, network.children):
        total = 0 if mark is None else weights[mark]
        for c in children:
            total += values[c]
            additions += 1
        values.append(total)
    return values, additions


def fingerprints(network: DAG, weights: list[dict[str, int]]) -> tuple[list[tuple[int, ...]], int]:
    columns: list[list[int]] = []
    additions = 0
    for w in weights:
        column, charged = scalar_sweep(network, w)
        columns.append(column)
        additions += charged
    return [tuple(column[i] for column in columns) for i in range(len(network.names))], additions


def distance_from_sketches(first: list[tuple[int, ...]], second: list[tuple[int, ...]]) -> int:
    """Sort and merge multisets; repeated node vectors remain repeated."""
    a, b = sorted(first), sorted(second)
    i = j = common = 0
    while i < len(a) and j < len(b):
        if a[i] < b[j]:
            i += 1
        elif b[j] < a[i]:
            j += 1
        else:
            common += 1
            i += 1
            j += 1
    return len(a) + len(b) - 2 * common


def required_rounds(total_nodes: int, Q: int, tolerance: Fraction) -> int:
    if Q <= 1 or not 0 < tolerance < 1:
        raise ValueError("Q must exceed one and tolerance must lie between zero and one")
    rounds, denominator = 1, Q
    numerator = comb(total_nodes, 2)
    while Fraction(numerator, denominator) > tolerance:
        rounds += 1
        denominator *= Q
    return rounds


def estimate(first: DAG, second: DAG, *, bits: int = 64,
             tolerance: Fraction = Fraction(1, 10**12),
             randbits: Callable[[int], int] = secrets.randbits,
             trajectory: bool = False) -> dict[str, object]:
    if not isinstance(bits, int) or bits < 1:
        raise ValueError("bits must be a positive integer")
    targets = sorted(first.target_set | second.target_set)
    total_nodes = len(first.names) + len(second.names)
    Q = 1 << bits
    rounds = required_rounds(total_nodes, Q, tolerance)
    weights = [{a: randbits(bits) for a in targets} for _ in range(rounds)]
    if any(w[a] < 0 or w[a] >= Q for w in weights for a in targets):
        raise ValueError("The random-bit provider returned an out-of-range value")
    a, ea = fingerprints(first, weights)
    b, eb = fingerprints(second, weights)
    value = distance_from_sketches(a, b)
    mass1, _ = scalar_sweep(first, {a: 1 for a in targets})
    mass2, _ = scalar_sweep(second, {a: 1 for a in targets})
    max_mass = max(mass1 + mass2, default=0)
    bound = min(Fraction(1), Fraction(comb(total_nodes, 2), Q**rounds))
    result: dict[str, object] = {
        "distance_lower_bound": value,
        "normalization": "multiset symmetric difference cardinality",
        "failure_bound_exact": str(bound),
        "failure_bound_decimal": float(bound),
        "rounds": rounds,
        "bits_per_random_weight": bits,
        "vertices": total_nodes,
        "edges": first.edge_count + second.edge_count,
        "targets": len(targets),
        "fingerprint_edge_additions": ea + eb,
        "diagnostic_mass_edge_additions": first.edge_count + second.edge_count,
        "max_total_marked_paths": max_mass,
        "max_fingerprint_bits": max((x.bit_length() for row in a + b for x in row), default=0),
        "certified_bit_upper_bound": bits + max_mass.bit_length(),
    }
    if trajectory:
        result["refinement_trajectory"] = [
            distance_from_sketches([row[:t] for row in a], [row[:t] for row in b])
            for t in range(1, rounds + 1)
        ]
    return result


@lru_cache(maxsize=8)
def small_prime_pool(total_nodes: int) -> tuple[int, ...]:
    """First 4M+3 odd primes, with an elementary proved O(M log M) stop bound.

    Doubling sieves usually stop far before that conservative bound. A pool can
    be cached and reused for comparisons having at most this vertex budget.
    """
    if total_nodes < 0:
        raise ValueError("The vertex budget must be nonnegative")
    count = 4 * total_nodes + 3
    bound = 64 * (total_nodes + 1) * (total_nodes + 1).bit_length()
    limit = min(64, bound)
    while True:
        sieve = bytearray(b"\x01") * (limit + 1)
        sieve[:2] = b"\x00\x00"
        p = 2
        while p * p <= limit:
            if sieve[p]:
                start = p * p
                sieve[start:limit+1:p] = b"\x00" * ((limit-start)//p + 1)
            p += 1
        primes = tuple(p for p in range(3, limit + 1, 2) if sieve[p])
        if len(primes) >= count:
            return primes[:count]
        if limit == bound:
            raise AssertionError("Prime supply contradicts the proved bit-length bound")
        limit = min(2 * limit, bound)


def modular_sweep(network: DAG, prime: int, weights: dict[str, int]) -> tuple[list[int], int]:
    """All stored scalars are below prime; each temporary sum is below 2*prime.

    The single conditional subtraction is exact because both operands are
    already reduced. No integer path count or full vector is constructed.
    """
    values = []
    additions = 0
    for mark, children in zip(network.marks, network.children):
        total = 0 if mark is None else weights[mark]
        for child in children:
            total += values[child]
            if total >= prime:
                total -= prime
            additions += 1
        values.append(total)
    return values, additions


def modular_estimate(first: DAG, second: DAG, *,
                     tolerance: Fraction = Fraction(1, 10**12),
                     randbelow: Callable[[int], int] = secrets.randbelow,
                     trajectory: bool = False) -> dict[str, object]:
    """Uniform prime, then uniform field weights, independently in every round."""
    targets = sorted(first.target_set | second.target_set)
    M = len(first.names) + len(second.names)
    pool = small_prime_pool(M)
    rounds = required_rounds(M, 2, tolerance)
    a_columns, b_columns, selected = [], [], []
    additions = 0
    for _ in range(rounds):
        index = randbelow(len(pool))
        if not isinstance(index, int) or not 0 <= index < len(pool):
            raise ValueError("Random provider returned an invalid prime index")
        prime = pool[index]
        weights = {a: randbelow(prime) for a in targets}
        if any(not isinstance(w, int) or not 0 <= w < prime for w in weights.values()):
            raise ValueError("Random provider returned an invalid field weight")
        a, ac = modular_sweep(first, prime, weights)
        b, bc = modular_sweep(second, prime, weights)
        a_columns.append(a)
        b_columns.append(b)
        selected.append(prime)
        additions += ac + bc
    ah = list(zip(*a_columns))
    bh = list(zip(*b_columns))
    bound = min(Fraction(1), Fraction(comb(M, 2), 2**rounds))
    result = {
        "method": "random-prime modular fingerprints",
        "distance_lower_bound": distance_from_sketches(ah, bh),
        "normalization": "multiset symmetric difference cardinality",
        "failure_bound_exact": str(bound),
        "failure_bound_decimal": float(bound),
        "rounds": rounds,
        "vertices": M,
        "edges": first.edge_count + second.edge_count,
        "targets": len(targets),
        "fingerprint_edge_additions": additions,
        "prime_pool_size": len(pool),
        "largest_pool_prime": max(pool),
        "proved_prime_upper_bound": 64 * (M + 1) * (M + 1).bit_length(),
        "maximum_stored_scalar_bits": (max(pool) - 1).bit_length(),
        "maximum_temporary_scalar_bits": (2 * max(pool) - 2).bit_length(),
        "selected_primes": selected,
    }
    if trajectory:
        result["refinement_trajectory"] = [
            distance_from_sketches([row[:t] for row in ah], [row[:t] for row in bh])
            for t in range(1, rounds + 1)
        ]
    return result


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path, help="JSON object with first and second networks")
    parser.add_argument("--mode", choices=("leaf", "marked"), default="leaf")
    parser.add_argument("--bits", type=int, default=64)
    parser.add_argument("--method", choices=("integer", "modular"), default="integer")
    parser.add_argument("--error", default="1e-12", help="Upper bound on failure probability")
    parser.add_argument("--seed", type=int, help="Reproducible pseudorandom demonstration seed")
    parser.add_argument("--trajectory", action="store_true", help="Also sort every prefix sketch")
    args = parser.parse_args()
    try:
        raw = json.loads(args.input.read_text())
        if not isinstance(raw, dict) or "first" not in raw or "second" not in raw:
            raise ValueError("Input must contain first and second network objects")
        first, second = (parse_network(raw[key], args.mode) for key in ("first", "second"))
        if args.mode == "leaf" and first.target_set != second.target_set:
            raise ValueError("Ordinary μ-distance inputs must share their leaf taxon set")
        if args.method == "modular":
            source = secrets.randbelow if args.seed is None else random.Random(args.seed).randrange
            result = modular_estimate(first, second, tolerance=Fraction(args.error),
                                      randbelow=source, trajectory=args.trajectory)
        else:
            source = secrets.randbits if args.seed is None else random.Random(args.seed).getrandbits
            result = estimate(first, second, bits=args.bits, tolerance=Fraction(args.error),
                              randbits=source, trajectory=args.trajectory)
        result["sampling"] = "independent random bits" if args.seed is None else "seeded demonstration"
        print(json.dumps(result, indent=2, sort_keys=True))
    except (ValueError, KeyError, TypeError, OSError) as error:
        parser.error(str(error))


if __name__ == "__main__":
    main()
