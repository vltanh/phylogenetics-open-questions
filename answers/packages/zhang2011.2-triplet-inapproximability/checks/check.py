"""Compare direct LCA paths and both sides of the finite reduction."""

from itertools import combinations
from random import Random

from triplets import canonical, inconsistent, induced_dc, leaves, restrict, total_costs
from mdc_kernel import clusters
from verify import lca_cost, trees


def t(x, y, z):
    return canonical(canonical(x, y), z)


def subsets(items):
    items = tuple(items)
    for size in range(len(items) + 1):
        yield from map(set, combinations(items, size))


def hitting(edges, chosen):
    return all(edge & chosen for edge in edges)


def ranked_padding(edges):
    padded = []
    replacement = {}
    for i, edge in enumerate(edges):
        assert edge
        dummy = {f"dummy.{i}.{j}" for j in range(max(0, 3 - len(edge)))}
        padded.append(edge | dummy)
        replacement.update((x, min(edge)) for x in dummy)
    return padded, replacement


def ladder(parts):
    parts = iter(p for p in parts if p is not None)
    result = next(parts, None)
    for p in parts:
        result = canonical(result, p)
    return result


def chain(edge, index, v):
    left = [f"c.{v}", *(f"d.{index}.{v}.{j}" for j in range(1, len(edge) - 1)), "root"]
    outgroup = sorted(edge - {v})
    return list(zip(left, left[1:], outgroup))


def weighted_instance(edges):
    vertices = set.union(*edges)
    light = {v: t(f"b.{v}", f"c.{v}", "root") for v in vertices}
    heavy = {
        t(a, b, f"b.{u}") for i, edge in enumerate(edges)
        for v in edge for a, b, u in chain(edge, i, v)
    }
    weight = len(vertices) + 1
    return light, heavy, weight


def hitting_witness(edges, chosen):
    vertices = sorted(set.union(*edges))
    first, second = [], []
    for v in vertices:
        low, high = ([], [f"c.{v}"]) if v in chosen else ([f"b.{v}", f"c.{v}"], [])
        for i, edge in enumerate(edges):
            if v not in edge:
                continue
            steps = chain(edge, i, v)
            split = 0 if v in chosen else next(j for j, (_, _, u) in enumerate(steps) if u in chosen)
            for j, (_, label, _) in enumerate(steps[:-1]):
                (low if j < split else high).append(label)
        first.append(ladder(low))
        second.append(ladder(high))
    return ladder([ladder([ladder(first), ladder(["root", *second])]),
                   ladder(f"b.{v}" for v in sorted(chosen))])


def expanded_triplets(weighted):
    copies = {}
    unit = set()
    for i, (gene, weight) in enumerate(weighted):
        if isinstance(gene[0], str):
            inner, z = gene[1], gene[0]
        else:
            inner, z = gene
        x, y = sorted(inner)
        for j in range(weight):
            new = f"copy.{i}.{j}"
            copies.setdefault(x, []).append(new)
            unit.update([t(x, new, z), t(y, new, z)])
    return unit, copies


def graft(host, copies):
    if isinstance(host, str):
        return ladder([host, *copies.get(host, [])])
    return canonical(*(graft(child, copies) for child in host))


def arbitrary_tree(taxa, rng):
    parts = sorted(taxa)
    while len(parts) > 1:
        a = parts.pop(rng.randrange(len(parts)))
        b = parts.pop(rng.randrange(len(parts)))
        parts.append(canonical(a, b))
    return parts[0]


def main():
    for n in (3, 4, 5):
        taxa = tuple("abcde"[:n])
        genes = [g for triple in combinations(taxa, 3) for g in trees(triple)]
        for species in trees(taxa):
            expected = 0
            for gene in genes:
                keep = leaves(gene)
                reduced = restrict(species, keep)
                lca_value = lca_cost(gene, reduced)
                assert induced_dc(gene, species) == lca_value == inconsistent(gene, species)
                expected += lca_value
            assert total_costs(genes, species) == (expected, expected)
        host = trees(taxa)[0]
        consistent = [restrict(host, triple) for triple in combinations(taxa, 3)]
        assert total_costs(consistent, host) == (0, 0)

    original = [{"a"}, {"a", "b"}, {"b", "c", "d"}]
    padded, replacement = ranked_padding(original)
    ground = set.union(*original)
    expanded = set.union(*padded)
    assert min(len(s) for s in subsets(ground) if hitting(original, s)) == min(
        len(s) for s in subsets(expanded) if hitting(padded, s)
    )
    for s in subsets(expanded):
        if hitting(padded, s):
            recover = {replacement.get(x, x) for x in s}
            assert hitting(original, recover) and len(recover) <= len(s)

    rng = Random(794)
    for edges in (padded, [{"a", "b", "c", "d"}, {"b", "c", "d"}]):
        light, heavy, weight = weighted_instance(edges)
        n = len(light)
        assert weight == n + 1
        assert len(heavy) == sum(len(e) * (len(e) - 1) for e in edges)
        for s in subsets(light):
            if hitting(edges, s):
                w = hitting_witness(edges, s)
                assert all(not inconsistent(g, w) for g in heavy)
                assert {v for v, g in light.items() if inconsistent(g, w)} == s
        ref = hitting_witness(edges, set(light))
        for host in [ref, *(arbitrary_tree(leaves(ref), rng) for _ in range(20))]:
            broken = {v for v, g in light.items() if inconsistent(g, host)}
            expensive = sum(inconsistent(g, host) for g in heavy)
            recovered = set(light) if expensive else broken
            assert hitting(edges, recovered)
            assert len(recovered) <= weight * expensive + len(broken)

    weighted = [(t("a", "b", "c"), 2), (t("b", "d", "a"), 1)]
    unweighted, copies = expanded_triplets(weighted)
    assert len(unweighted) == 2 * sum(w for _, w in weighted)
    taxa = tuple("abcd")
    for host in trees(taxa):
        assert total_costs(unweighted, graft(host, copies))[0] == sum(
            weight * inconsistent(g, host) for g, weight in weighted
        )
    labels = taxa + tuple(label for group in copies.values() for label in group)
    for host in trees(labels):
        lower = sum(weight * inconsistent(g, restrict(host, taxa)) for g, weight in weighted)
        assert lower <= total_costs(unweighted, host)[0]

    # The unsuppressed path count can charge two extra lineages to one conflict.
    full = canonical(canonical(canonical("a", "b"), "d"), "c")
    discordant = t("a", "c", "b")
    assert induced_dc(discordant, full) == 1
    wanted = leaves(discordant)
    occupied = sum(bool(wanted & clade) and bool(wanted - clade) for clade in clusters(full))
    full_path_length = lca_cost(discordant, full) + 2 * len(leaves(full)) - 2
    assert full_path_length - occupied == 2
    print("Induced-triplet cost, padding and both MinRTI reductions pass exact finite checks.")


if __name__ == "__main__":
    main()
