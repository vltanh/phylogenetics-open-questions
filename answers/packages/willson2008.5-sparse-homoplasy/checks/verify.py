"""Source-model examples and exhaustive budget checks."""

from itertools import combinations, product

from solve import certify, decode_genomes, peel_clean_core, reconstruct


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


if __name__ == "__main__":
    verify_sharp()
    verify_sharp_core()
    verify_reticulate()
    print(f"Checked {verify_tree_core()} simple core trees and four reticulate cases.")
    print(f"Checked {verify_certificates()} normal-branch budget cases.")
