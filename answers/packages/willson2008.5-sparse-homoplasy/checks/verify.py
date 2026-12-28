"""Source-model examples and exhaustive budget checks."""

from itertools import combinations, product

from collections import Counter
from pathlib import Path
import json
import subprocess
import sys

from solve import (certify, decode_genomes, high_multiplicity_core, peel,
                   peel_clean_core, reconstruct)


def verify_certificates():
    count = 0
    for gains, losses, children, carrier in product(range(4), range(4), range(2, 11),
                                                    (0, 1)):
        for bits in product((0, 1), repeat=children):
            ones = sum(bits)
            if (not carrier and ones > gains + 1) or (carrier and children - ones > losses):
                continue
            answer = certify(ones, children - ones, gains, losses)
            assert answer is None or answer == carrier
            if children >= gains + losses + 2:
                assert answer == carrier
            count += 1
    return count


def verify_sharp():
    for gains, losses in product(range(4), repeat=2):
        if gains == losses == 0:
            continue
        children = gains + losses + 1
        offered = {2 + i: {"ambiguous"} if i <= gains else set() for i in range(children)}
        offered[0] = set()
        arcs = {(0, 1)} | {(1, x) for x in range(2, children + 2)}
        assumed = [dict(offered), dict(offered)]
        for state in (0, 1):
            assumed[state][1] = {"ambiguous"} if state else set()
            gains_needed = sum("ambiguous" not in assumed[state][u] and
                               "ambiguous" in assumed[state][v] for u, v in arcs)
            losses_needed = sum("ambiguous" in assumed[state][u] and
                                "ambiguous" not in assumed[state][v] for u, v in arcs)
            assert (gains_needed, losses_needed) == ((gains + 1, 0) if state == 0
                                                     else (1, losses))
        assert decode_genomes(arcs, offered, {"ambiguous"}, gains, losses)[1] == {
            1: {"ambiguous"}}


def verify_sharp_core():
    core_leaves = set("abcd")
    all_leaves = core_leaves | {"e"}
    for bound in range(1, 5):
        small = {f"small-{j}" for j in range(bound)}
        large = {f"large-{j}" for j in range(bound)}
        samples = {v: {f"private-{v}-{j}" for j in range(bound + 1)} | large
                   for v in all_leaves}
        samples["r"] = set()
        for v in core_leaves:
            samples[v].update(small)
        outputs = []
        for omitted, root_degree in [(large, 2), (small, 1)]:
            arcs, labels = peel_clean_core({a: c - omitted for a, c in samples.items()}, "r")
            r = next(v for v, name in labels.items() if name == "r")
            assert sum(u == r for u, v in arcs) == root_degree
            observed = {v: samples[name] for v, name in labels.items()}
            calls, unresolved = decode_genomes(arcs, observed, small | large, 1, 1)
            assert not unresolved
            hidden, = calls.keys() - labels.keys()
            assert calls[hidden] == small | large
            outputs.append(arcs)
        assert outputs[0] != outputs[1]


def verify_reticulate():
    r, s, t, p, q, h = range(6)
    left, right = set(range(6, 10)), set(range(10, 14))
    across = {h, *right}
    true_arcs = {(r, s), (r, t), (s, p), (t, q), (p, h), (q, h)}
    true_arcs |= {(p, u) for u in left} | {(q, u) for u in right}
    observed = {r, s, t, h, *left, *right}
    vertices = observed | {p, q}
    columns = [
        {s, p, *left}, {t, q, *right}, {p, h, *left}, {q, *across}, {h},
        *({u} for u in sorted(left | right)),
    ]
    for positive_hybrid in (True, False):
        for exceptions in (0, 2):
            genomes = {v: set() for v in vertices}
            for i, carriers in enumerate(columns):
                if not positive_hybrid and carriers == {h}:
                    continue
                for v in carriers:
                    genomes[v].update(f"core-{i}-{j}" for j in range(exceptions + 1))
            if exceptions:
                first, second = sorted(left)[:2]
                # One recurrent gain at a second normal leaf, and one separate reversal.
                genomes[first].add("gain")
                genomes[second].add("gain")
                for v in {p, h, *left} - {first}:
                    genomes[v].add("loss")
            input_samples = {str(v): genomes[v] for v in observed}
            arcs, labels, calls, unknown = reconstruct(input_samples, str(r), exceptions, 1, 1)
            assert not unknown
            for c in combinations(calls.keys() - labels.keys(), 2):
                for u, v in (c, tuple(reversed(c))):
                    iso = {i: int(name) for i, name in labels.items()} | {u: p, v: q}
                    if {(iso[a], iso[b]) for a, b in arcs} == true_arcs:
                        assert all(calls[a] == genomes[b] for a, b in iso.items())
                        break
                else:
                    continue
                break
            else:
                raise AssertionError("wrong topology")


def samples_for_tree(children):
    """Encode one independent origin per nonroot vertex in a labelled tree."""
    vertices = {v for arc in children for v in arc} | {0}
    descendant = {v: {v} for v in vertices}
    out = {v: 0 for v in vertices}
    for u, v in sorted(children, reverse=True):
        descendant[u].update(descendant[v])
        out[u] += 1
    samples = {v for v in vertices if out[v] <= 1} | {0}
    return {str(v): {str(u) for u in vertices - {0} if v in descendant[u]}
            for v in samples}


def verify_tree_core():
    total = 0
    for n in range(1, 8):
        for parents in product(*(range(v) for v in range(1, n))):
            truth = set(zip(parents, range(1, n)))
            arcs, labels = peel_clean_core(samples_for_tree(truth), "0")
            found = {i: int(label) for i, label in labels.items()}
            observed = set(found.values())
            source_samples = samples_for_tree(truth)
            got = {v: {int(label) for i, label in labels.items() if i == v}
                   for v in range(n)}
            want = {v: {v} if v in observed else set() for v in range(n)}
            for u, v in sorted(truth, reverse=True):
                want[u].update(want[v])
            pending = set(range(n))
            while pending:
                leaves = {v for v in pending if not any(u == v and w in pending
                                                        for u, w in arcs)}
                assert leaves
                for u, v in arcs:
                    if v in leaves:
                        got[u].update(got[v])
                pending.difference_update(leaves)
            def signature(v, descendants, labels):
                # Unary ambiguity is resolved by the sampled vertex's own label.
                return frozenset(descendants[v]), labels.get(v)
            expected = {(signature(u, want, {x: x for x in observed}),
                         signature(v, want, {x: x for x in observed})) for u, v in truth}
            actual = {(signature(u, got, found), signature(v, got, found)) for u, v in arcs}
            assert actual == expected and len(labels) == len(source_samples)
            total += 1
    return total


def validate(arcs, samples, times, sites, e, sparse, *, cycle=False):
    """Check a full witness history independently of the decoder."""
    vertices = set(times)
    parents = {v: {u for u, w in arcs if w == v} for v in vertices}
    children = {v: {w for u, w in arcs if u == v} for v in vertices}
    normal = {v for v in vertices if len(parents[v]) == 1}
    hybrid = vertices - normal - {0}
    assert not parents[0] and 0 in samples
    assert samples <= vertices and all(times[p] < times[x] for p, x in arcs)
    for v in vertices - samples:
        assert len(children[v] & normal) >= (2 if cycle else 4)
    origins, losses = Counter(), Counter()
    for h in hybrid:
        assert len(parents[h]) == 2
        for p in parents[h]:
            assert p in normal and children[p] & hybrid == {h}
            assert times[p] + 1 == times[h]
            a, = parents[p]
            if cycle:
                assert any(b in normal and b in samples and children[b] & normal
                           for b in children[a] - {p})
            elif a not in samples:
                assert len(children[a] & normal) >= 3
    assert len(sparse) <= e
    for i, (o, carriers) in sites.items():
        assert 0 not in carriers and carriers <= vertices
        if o is not None:
            assert o in carriers
        changes = {(p, x) for p, x in arcs if x in normal and (p in carriers) != (x in carriers)}
        gains = {(p, x) for p, x in changes if x in carriers}
        reversals = changes - gains
        if o in normal:
            assert any(x == o for _, x in gains)
        if i in sparse:
            assert len([x for _, x in gains if x != o]) <= 1 and len(reversals) <= 1
        else:
            origins[o] += 1
            assert not reversals and all(x == o for _, x in gains)
        for h in hybrid:
            if h in carriers and h != o:
                assert parents[h] & carriers
            if o in parents[h]:
                assert h in carriers
            if i not in sparse:
                for p in parents[h]:
                    if p in carriers and h not in carriers:
                        losses[p, h] += 1
    assert all(origins[v] > e for v in normal)
    assert all(losses[p, h] > e for h in hybrid for p in parents[h])
    return {v: {i for i, (_, c) in sites.items() if v in c} for v in vertices}


def check_iso(truth, samples, arcs, labels):
    """Match vertex sets by their reachable observed labels and compare arcs."""
    def signatures(edges, names):
        vertices = set(names) | {v for a in edges for v in a}
        seen = {v: {names[v]} if v in names else set() for v in vertices}
        pending = set(vertices)
        while pending:
            leaves = pending - {p for p, v in edges if v in pending}
            assert leaves
            for p, v in edges:
                if v in leaves:
                    seen[p] |= seen[v]
            pending -= leaves
        index = {(frozenset(row), names.get(v)): v for v, row in seen.items()}
        assert len(index) == len(vertices)
        return index

    expected = signatures(truth, {v: v for v in samples})
    actual = signatures(arcs, labels)
    assert expected.keys() == actual.keys()
    iso = {v: expected[sig] for sig, v in actual.items()}
    assert {(iso[p], iso[x]) for p, x in arcs} == truth
    return iso


def verify_cycle():
    rows = []
    for shift in [0, 1]:
        h, k = 1 + shift, 4 + shift
        pair = ((2, 3), (5, 6)) if not shift else ((3, 4), (6, 1))
        arcs = {(0, 13), (0, 14)} | {(x, x + 6) for x in range(1, 7)}
        arcs |= {(13 + j, p) for j in range(2) for p in pair[j]}
        arcs |= {(p, x) for x in [h, k] for p in [1 + (x - 2) % 6, 1 + x % 6]}
        t = {0: 0, 13: 1, 14: 1, **{i: 3 if i in (h, k) else 2 for i in range(1, 7)},
             **{i: 4 for i in range(7, 13)}}
        origins = [2, 13, 3, 5, 14, 6] if not shift else [1, 3, 13, 4, 6, 14]
        sites = {i: (i + 1, {i + 1}) for i in range(6, 12)}
        for i, o in enumerate(origins):
            carriers = {x for x in range(1, 13) if i in ((x - 1) % 6, (x - 2) % 6)}
            sites[i] = (o, carriers | {o})
        genomes = validate(arcs, set(range(13)), t, sites, 0, set(), cycle=True)
        assert ((2, 1) in arcs) == (not shift)
        rows.append([genomes[v] for v in range(13)])
    assert rows[0] == rows[1]


def example(depth, e, private, *, weak=True, expanded=True, sampled=False):
    """Chain separated hybrid events with ordinary side branches."""
    arcs, times, observed = set(), {0: 0}, {0}
    hybrids = []
    u = 0

    def child(p, sample):
        x = len(times)
        times[x] = times[p] + 1
        arcs.add((p, x))
        if sample:
            observed.add(x)
        return x

    for _ in range(depth):
        a, b = child(u, True), child(0, True)
        times[b] = times[a]
        c, d = child(a, not expanded), child(b, not expanded)
        p, q = child(c, not expanded), child(d, not expanded)
        h = child(p, not expanded or sampled)
        arcs.add((q, h))
        hybrids.append(h)
        if expanded:
            for parent in (c, d, p, q, h):
                for _ in range(4):
                    child(parent, True)
        u = h
    parents = {x: {p for p, v in arcs if v == x} for x in times}
    sites = {}
    for v in times.keys() - {0}:
        for j in range(private if v in hybrids else e + 1):
            carriers = {v}
            for x in sorted(times, key=times.get):
                if len(parents[x]) == 1 and parents[x] & carriers:
                    carriers.add(x)
                if x in hybrids and (v in parents[x] or (weak and v == 1 and j == 0
                                                         and parents[x] & carriers)):
                    carriers.add(x)
            sites[len(sites)] = (v, carriers)
    sites[len(sites)] = (None, set())
    return arcs, times, observed, sites


def verify_nested():
    for depth, e, weak, sampled in product([1, 2, 3], [1, 2], [False, True], [True, False]):
        for private in [0, e, e + 1]:
            arcs, t, obs, sites = example(depth, e, private, weak=weak, sampled=sampled)
            leaves = sorted(obs - {u for u, v in arcs})
            a, b = leaves[0], leaves[-1]
            bad = set()
            bad.add(len(sites))
            sites[len(sites)] = (a, {a, b})
            if e > 1:
                p, = {v for v, x in arcs if x == a}
                site = next(c for o, c in sites.values() if o == p)
                bad.add(len(sites))
                sites[len(sites)] = (p, site - {a})
            genomes = validate(arcs, obs, t, sites, e, bad)
            samples = {v: genomes[v] for v in obs}
            if weak:
                core = high_multiplicity_core(samples, e)
                assert core[1] == core[0]
            for method in (["direct"] if weak else ["direct", "frequent"]):
                edges, labels, called, unknown = reconstruct(samples, 0, e, 1, 1, sites, method)
                iso = check_iso(arcs, obs, edges, labels)
                assert not unknown and {iso[v]: row for v, row in called.items()} == genomes


def verify_corruption():
    """Check every possible bad sample column on a labelled hybrid graph."""
    for private in range(3):
        arcs, t, obs, sites = example(1, 1, private, expanded=False)
        clean = validate(arcs, obs, t, sites, 1, set())
        for bits in product([0, 1], repeat=len(obs)):
            rows = {}
            for x, bit in zip(sorted(obs), bits):
                rows[x] = clean[x] | ({len(sites)} if bit else set())
            check_iso(arcs, obs, *peel(rows, 0, 1))


def verify_cli():
    data = {"samples": {"r": [], "a": [0, 2], "b": [1, 2]}, "root": "r",
            "exceptional_sites": 0, "extra_gains": 0, "losses": 0, "sites": [0, 1, 2, 3]}
    result = json.loads(subprocess.check_output(
        [sys.executable, "-B", str(Path(__file__).with_name("solve.py"))],
        input=json.dumps(data), text=True))
    assert not result["unresolved"]
    v, = result["genomes"].keys() - result["labels"].keys()
    assert result["genomes"][v] == [2]
    assert peel({"r": set()}, "r", 0) == (set(), {0: "r"})
    for extra in [{"method": "unknown"}, {"sites": []}, {"root": "a"},
                  {"tolerance": -1}, {"losses": 0.5}]:
        try:
            reconstruct(**dict({"samples": {"r": set(), "a": {1}}, "root": "r",
                                "tolerance": 0, "extra_gains": 0, "losses": 0}, **extra))
        except ValueError:
            continue
        raise AssertionError("expected an invalid input")


if __name__ == "__main__":
    verify_sharp()
    verify_sharp_core()
    verify_reticulate()
    verify_tree_core()
    verify_certificates()
    verify_cycle()
    verify_nested()
    verify_corruption()
    verify_cli()
    print("Validated tree and hybrid recovery, noisy supports, bounds and ambiguity examples.")
