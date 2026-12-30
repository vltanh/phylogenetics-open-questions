"""Exact contemporaneous replacement on a rooted binary species tree.

A tree is a taxon string or a pair of trees. A word runs backwards, with
each entry giving a recipient edge followed by a donor edge. Edges are
named by their descendant tip sets, including any unsampled tips.
"""

import argparse
from itertools import combinations, permutations
import json
from pathlib import Path


def tree(value):
    if isinstance(value, str) and value:
        return value
    if not isinstance(value, (tuple, list)) or len(value) != 2:
        raise ValueError("Expected nonempty taxon names and binary forks.")
    return tree(value[0]), tree(value[1])


def clusters(t):
    """Postorder including leaves. The root is last."""
    out = []

    def descend(v):
        if isinstance(v, str):
            s = frozenset([v])
        else:
            a, b = map(descend, v)
            if a & b:
                raise ValueError("Duplicate taxon.")
            s = a | b
        out.append(s)
        return s

    descend(t)
    return tuple(out)


def graft(t, tip):
    """Insert a new pendant edge above any node, including the root."""
    yield t, tip
    if isinstance(t, tuple):
        a, b = t
        for child in graft(a, tip):
            yield child, b
        for child in graft(b, tip):
            yield a, child


def extensions(t, names):
    if not names:
        yield t
        return
    for expanded in graft(t, names[0]):
        yield from extensions(expanded, names[1:])


def certificate(species, samples, word):
    """Construct the earliest gaps and trace every original label."""
    vertices = clusters(tree(species))
    if not samples or not set(samples) <= vertices[-1]:
        raise ValueError("Need sampled leaves of the species tree.")
    used = set()
    gap = {x: 0 for x in vertices}
    for j, (r, d) in enumerate(word, 1):
        if r not in vertices[:-1] or d not in vertices[:-1] or r <= d or d <= r:
            raise ValueError("Endpoints must be distinct, incomparable proper edges.")
        if any(r < x or d < x for x in used):
            raise ValueError("An older step lies below a younger endpoint.")
        used.update((r, d))
        for x in vertices:
            if r < x or d < x:
                gap[x] = j

    pos = {t: frozenset([t]) for t in samples}
    family = set()
    for j in range(len(word) + 1):
        for x in vertices:
            if gap[x] == j:
                family.add(frozenset(t for t, v in pos.items() if v <= x))
        if j < len(word):
            r, d = word[j]
            family.add(frozenset(t for t, v in pos.items() if v <= r or v <= d))
            pos = {t: d if v <= r else v for t, v in pos.items()}
    family.discard(frozenset())
    return family, gap


def witnesses(vertices, target, samples):
    """Disjoint recipient path sets from incompatible rooted triples."""
    taken = set()
    out = []
    for tips in combinations(sorted(samples), 3):
        z = frozenset(tips)
        y = next(a for a in vertices if len(a & z) >= 2)
        pair = y & z
        if any(a & z == pair for a in target):
            continue
        x = next(a for a in vertices if z <= a)
        edges = frozenset(a for a in vertices if a < x and a & z)
        if edges.isdisjoint(taken):
            taken.update(edges)
            out.append(edges)
    return tuple(out)


def find(species, target, samples, budget):
    """Search a fixed species tree with unsampled tips allowed."""
    vertices = clusters(species)
    edges = vertices[:-1]
    paths = witnesses(vertices, target, samples)
    if len(paths) > budget:
        return None
    pairs = tuple((r, d) for r, d in permutations(edges, 2) if r.isdisjoint(d))
    lower = {v: frozenset(x for x in vertices if x < v) for v in edges}
    initial = {t: frozenset([t]) for t in samples}

    def visit(word, pos, frozen, banned, formed, unmet):
        left = budget - len(word)
        if len(unmet) > left:
            return None
        groups = {x: frozenset(t for t, v in pos.items() if v <= x)
                  for x in vertices if x not in frozen or x not in banned}
        if left == 0:
            final = formed | {g for x, g in groups.items() if x not in frozen and g}
            return word if final == target else None
        for r, d in pairs:
            if r in banned or d in banned or not groups[r]:
                continue
            remaining = tuple(s for s in unmet if r not in s)
            if len(remaining) >= left:
                continue
            joined = groups[r] | groups[d]
            if joined not in target:
                continue
            blocked = banned | lower[r] | lower[d]
            closed = blocked | {r, d} | frozen
            extra = {groups[x] for x in closed - frozen if groups[x]}
            if not extra <= target:
                continue
            shifted = {t: d if v <= r else v for t, v in pos.items()}
            answer = visit(word + ((r, d),), shifted, closed, blocked,
                           formed | extra | {joined}, remaining)
            if answer is not None:
                return answer
        return None

    return visit((), initial, set(), set(), set(), paths)


def minimum(species, gene, *, ghosts=False, bound=None):
    """Return a certificate at the minimum, or None above an explicit bound."""
    species, gene = tree(species), tree(gene)
    samples = clusters(species)[-1]
    gene_vertices = clusters(gene)
    if gene_vertices[-1] != samples:
        raise ValueError("Input trees must have identical leaf sets.")
    if bound is not None and (type(bound) is not int or bound < 0):
        raise ValueError("The bound must be a nonnegative integer.")
    if type(ghosts) is not bool:
        raise ValueError("The ghosts switch must be boolean.")
    target = set(gene_vertices)
    ceiling = max(0, len(samples) - 2)
    cap = ceiling if bound is None else min(bound, ceiling)
    prefix = "ghost"
    while any(label.startswith(prefix) for label in samples):
        prefix += "_"
    names = tuple(prefix + str(j) for j in range(1, cap + 1))
    for b in range(cap + 1):
        for h in range((b if ghosts else 0) + 1):
            for full in extensions(species, names[:h]):
                word = find(full, target, samples, b)
                if word is None:
                    continue
                family, gaps = certificate(full, samples, word)
                if family != target:
                    raise ArithmeticError("Trace differs from the desired clades.")
                return {"minimum": b, "species": full, "unsampled": names[:h],
                        "backwards": [{"recipient": sorted(r), "donor": sorted(d)}
                                      for r, d in word],
                        "gaps": [{"vertex": sorted(x), "after": gaps[x]} for x in gaps]}
    if cap == ceiling:
        raise ArithmeticError("No history at the constructive bound.")
    return None


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path)
    parser.add_argument("--ghosts", action="store_true")
    parser.add_argument("--bound", type=int)
    args = parser.parse_args()
    try:
        data = json.loads(args.input.read_text())
        result = minimum(data["species"], data["gene"], ghosts=args.ghosts, bound=args.bound)
        print(json.dumps(result if result is not None else {"above": args.bound}, indent=2))
    except (ValueError, TypeError, KeyError, OSError) as error:
        parser.error(str(error))


if __name__ == "__main__":
    main()
