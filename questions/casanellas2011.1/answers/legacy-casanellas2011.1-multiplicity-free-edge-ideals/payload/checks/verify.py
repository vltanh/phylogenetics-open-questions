#!/usr/bin/env python3
"""Independent exhaustive fibre graphs and replay checks for CompatibleEdges.

The graph checker enumerates all tables of a stated degree and all single
two-row edge exchanges, then compares connected components to local margins.
It does not call the constructive alignment algorithm to decide connectivity.
"""
from __future__ import annotations

import itertools
import json
from collections import defaultdict
from pathlib import Path

from certify import freeze, legal, make_certificate, shape_data, signature, verify_certificate


def group(moduli):
    elements = tuple(itertools.product(*(range(m) for m in moduli)))
    zero = (0,) * len(moduli)
    def add(a, b):
        return tuple((x + y) % m for x, y, m in zip(a, b, moduli))
    def total(xs):
        result = zero
        for x in xs:
            result = add(result, x)
        return result
    return elements, zero, total


def flow_configurations(parents, pendant_counts, moduli, allowed=lambda v, c: True):
    children, _ = shape_data(parents)
    elements, zero, total = group(moduli)
    n = sum(pendant_counts)
    configurations = []
    for prefix in itertools.product(elements, repeat=max(0, n - 1)):
        final = tuple((-x) % m for x, m in zip(total(prefix), moduli))
        word = prefix + (final,)
        blocks = []
        k = 0
        for p in pendant_counts:
            blocks.append(word[k:k+p]); k += p
        cells = [None] * len(parents)
        for v in reversed(range(len(parents))):
            outgoing = tuple(cells[c][0] for c in children[v])
            cells[v] = (total(blocks[v] + outgoing), outgoing, blocks[v])
        config = tuple(cells)
        assert config[0][0] == zero and legal(parents, config)
        if all(allowed(v, c) for v, c in enumerate(config)):
            configurations.append(config)
    return tuple(configurations)


def synthetic_configurations():
    """Non-group colour grammar, with two distinct fusion basis indices."""
    parents = [-1, 0, 0]
    domain0 = [(0, (a, b), (j,)) for a, b in itertools.product(range(2), repeat=2)
               for j in range(2) if a == b or j == 0]
    domain1 = [(c, (), (j,)) for c in range(2) for j in range(2)]
    configurations = tuple(tuple(x) for x in itertools.product(domain0, domain1, domain1)
                           if legal(parents, x))
    return parents, configurations


def fusion_configurations(parents, pendant_counts, sizes, irreps, state_character):
    """Tree-adapted bases from exact character inner products.

    All displayed S4 and D8 irreducibles are self-dual. The routine retains only
    edge colours occurring in the multiplicity-free state representation. Local
    basis multiplicities may exceed one and are separate payload indices.
    """
    order = sum(sizes)
    for i, chi in enumerate(irreps):
        for j, psi in enumerate(irreps):
            assert sum(s*a*b for s, a, b in zip(sizes, chi, psi)) == order * (i == j)
    state_multiplicities = [sum(s*a*b for s, a, b in zip(sizes, chi, state_character)) // order
                            for chi in irreps]
    assert all(m in (0, 1) for m in state_multiplicities)
    colours = tuple(i for i, m in enumerate(state_multiplicities) if m)
    children, _ = shape_data(parents)
    domains = []
    for v, child in enumerate(children):
        domain = []
        incoming = (0,) if v == 0 else colours
        for ci in incoming:
            for co in itertools.product(colours, repeat=len(child)):
                numerator = 0
                for k, size in enumerate(sizes):
                    factor = size * irreps[ci][k] * state_character[k] ** pendant_counts[v]
                    for c in co:
                        factor *= irreps[c][k]
                    numerator += factor
                assert numerator >= 0 and numerator % order == 0
                multiplicity = numerator // order
                domain.extend((ci, tuple(co), (j,)) for j in range(multiplicity))
        domains.append(domain)
    return tuple(tuple(row) for row in itertools.product(*domains) if legal(parents, row))


class UnionFind:
    def __init__(self, n):
        self.parent = list(range(n))
    def find(self, x):
        while self.parent[x] != x:
            self.parent[x] = self.parent[self.parent[x]]
            x = self.parent[x]
        return x
    def union(self, a, b):
        a, b = self.find(a), self.find(b)
        if a != b:
            self.parent[b] = a


def audit_case(name, parents, configurations, degree):
    configurations = tuple(sorted(set(map(freeze, configurations))))
    ids = {x: i for i, x in enumerate(configurations)}
    tables = tuple(itertools.combinations_with_replacement(range(len(ids)), degree))
    index = {x: i for i, x in enumerate(tables)}
    uf = UnionFind(len(tables))
    _, desc = shape_data(parents)
    signatures = []
    edges = 0
    for ti, table in enumerate(tables):
        rows = tuple(configurations[i] for i in table)
        sig = signature(rows)
        signatures.append(sig)
        for v in range(1, len(parents)):
            for i in range(degree):
                for j in range(i + 1, degree):
                    if rows[i][v][0] != rows[j][v][0]:
                        continue
                    left, right = list(rows[i]), list(rows[j])
                    for w in desc[v]:
                        left[w], right[w] = right[w], left[w]
                    left, right = tuple(left), tuple(right)
                    assert left in ids and right in ids
                    out = list(table)
                    out[i], out[j] = ids[left], ids[right]
                    out = tuple(sorted(out))
                    assert signature(tuple(configurations[z] for z in out)) == sig
                    uf.union(ti, index[out]); edges += 1
    by_signature = defaultdict(list)
    by_component = defaultdict(set)
    for i, sig in enumerate(signatures):
        by_signature[sig].append(i)
        by_component[uf.find(i)].add(sig)
    assert all(len(x) == 1 for x in by_component.values())
    assert len(by_signature) == len(by_component)
    certificates = 0
    maximum_moves = 0
    nonzero = 0
    for members in by_signature.values():
        target = tuple(configurations[i] for i in tables[members[0]])
        for i in members:
            source = tuple(configurations[z] for z in tables[i])
            cert = make_certificate(parents, source, target)
            assert cert is not None and verify_certificate(parents, source, target, cert)
            maximum_moves = max(maximum_moves, len(cert["moves"]))
            nonzero += bool(cert["moves"])
            certificates += 1
    return {"name": name, "degree": degree, "variables": len(ids),
            "tables": len(tables), "edge_checks": edges,
            "fibres": len(by_signature), "certificates": certificates,
            "nontrivial_certificates": nonzero, "maximum_moves": maximum_moves,
            "move_bound": max(0, degree-1) * (len(parents)-1)}


def main():
    rows = []
    cases = [
        ("CFN quartet", [-1, 0], [2, 2], (2,), range(5)),
        ("Z3 quartet", [-1, 0], [2, 2], (3,), [2, 3]),
        ("Z4 quartet", [-1, 0], [2, 2], (4,), [2]),
        ("K3P quartet", [-1, 0], [2, 2], (2, 2), [2]),
        ("CFN five-leaf caterpillar", [-1, 0, 1], [2, 1, 2], (2,), [2, 3]),
        ("Z3 five-leaf caterpillar", [-1, 0, 1], [2, 1, 2], (3,), [2]),
        ("CFN ternary interior root", [-1, 0, 0, 0], [0, 2, 2, 2], (2,), [2, 3]),
        ("CFN contracted split system", [-1, 0], [3, 2], (2,), [2, 3]),
    ]
    for name, parents, counts, moduli, degrees in cases:
        configs = flow_configurations(parents, counts, moduli)
        for d in degrees:
            rows.append(audit_case(name, parents, configs, d))
    parents, configs = synthetic_configurations()
    for d in [2, 3]:
        rows.append(audit_case("Fusion-index grammar", parents, configs, d))
    # Restrict the allowed local cells: swaps still preserve the support exactly.
    parents = [-1, 0, 1]
    configs = flow_configurations(parents, [2, 1, 2], (3,),
                                 allowed=lambda v, c: v != 1 or c[2] != ((2,),))
    rows.append(audit_case("Z3 with structural zeros", parents, configs, 2))
    s4_sizes = [1, 6, 3, 8, 6]
    s4_irreps = [(1, 1, 1, 1, 1), (1, -1, 1, 1, -1), (2, 0, 2, -1, 0),
                 (3, 1, -1, 0, -1), (3, -1, -1, 0, 1)]
    for parents, counts, degrees in [([-1, 0], [2, 2], [2, 3]),
                                      ([-1, 0, 1], [2, 1, 2], [2])]:
        configs = fusion_configurations(parents, counts, s4_sizes, s4_irreps, (4, 2, 0, 1, 0))
        for d in degrees:
            rows.append(audit_case("JC69 S4 fusion basis", parents, configs, d))
    d8_sizes = [1, 1, 2, 2, 2]
    d8_irreps = [(1, 1, 1, 1, 1), (1, 1, 1, -1, -1), (1, 1, -1, 1, -1),
                 (1, 1, -1, -1, 1), (2, -2, 0, 0, 0)]
    configs = fusion_configurations([-1, 0], [2, 2], d8_sizes, d8_irreps, (4, 0, 0, 2, 0))
    rows.append(audit_case("K2P D8 fusion basis", [-1, 0], configs, 2))
    # A failed margin check and a corrupted certificate must both be rejected.
    configs = flow_configurations([-1, 0], [2, 2], (2,))
    assert make_certificate([-1, 0], [configs[0]], [configs[-1]]) is None
    cert = make_certificate([-1, 0], [configs[0], configs[0]], [configs[0], configs[0]])
    cert["moves"].append([1, 0, 0])
    assert not verify_certificate([-1, 0], [configs[0], configs[0]], [configs[0], configs[0]], cert)
    report = {"status": "passed", "arithmetic": "exact finite groups and integer tables",
              "scope": "finite checks; no claim of Lean elaboration or universal proof by testing",
              "cases": rows,
              "totals": {k: sum(r[k] for r in rows) for k in
                         ["tables", "edge_checks", "fibres", "certificates", "nontrivial_certificates"]}}
    output = Path(__file__).resolve().parent / "verification.json"
    output.write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps(report["totals"], sort_keys=True))


if __name__ == "__main__":
    main()
