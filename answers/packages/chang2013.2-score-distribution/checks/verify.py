#!/usr/bin/env python3
"""Independent LCA reconciliation and insertion enumeration checks."""
import json
import random
from collections import Counter
from pathlib import Path
from solve import Distribution


def key(t):
    return json.dumps(t, separators=(',', ':'))


def canonical(t):
    if isinstance(t, str):
        return t
    a, b = canonical(t[0]), canonical(t[1])
    def low(x):
        return x if isinstance(x, str) else min(low(x[0]), low(x[1]))
    return (a, b) if low(a) < low(b) else (b, a)


def insert(t, x):
    yield canonical((t, x))
    if not isinstance(t, str):
        for a in insert(t[0], x):
            yield canonical((a, t[1]))
        for b in insert(t[1], x):
            yield canonical((t[0], b))


def all_trees(species):
    out = {species[0]}
    for x in species[1:]:
        out = {u for t in out for u in insert(t, x)}
    return sorted(out, key=key)


def path_map(t, path=()):
    if isinstance(t, str):
        return {t: path}
    return path_map(t[0], path+(0,)) | path_map(t[1], path+(1,))


def lca(a, b):
    i = 0
    while i < min(len(a), len(b)) and a[i] == b[i]:
        i += 1
    return a[:i]


def direct_gene(g, paths):
    if isinstance(g, str):
        return paths[g], 0, 0
    a, da, la = direct_gene(g[0], paths)
    b, db, lb = direct_gene(g[1], paths)
    p = lca(a, b)
    dup = p == a or p == b
    loss = len(a) + len(b) - 2*len(p) - (0 if dup else 2)
    assert loss >= 0
    return p, da+db+dup, la+lb+loss


def direct_score(genes, s):
    paths = path_map(s)
    d = ell = 0
    for g in genes:
        _, dg, lg = direct_gene(g, paths)
        d += dg
        ell += lg
    return d, ell


def random_gene(species, rng):
    pool = [rng.choice(species) for _ in range(rng.randint(1, 2*len(species)+1))]
    while len(pool) > 1:
        a = pool.pop(rng.randrange(len(pool)))
        b = pool.pop(rng.randrange(len(pool)))
        pool.append([a, b])
    return pool[0]


def main():
    rng = random.Random(20261129)
    instances = species_evals = unranked = cells = 0
    cases = []
    for n in range(1, 7):
        species = list('abcdef'[:n])
        trees = all_trees(species)
        count = 1
        for i in range(1, n):
            count *= 2*i-1
        assert len(trees) == count
        samples = [[], [species[0]], [[species[0], species[0]]]]
        samples.extend([[random_gene(species, rng) for _ in range(rng.randint(1, 4))]
                        for _ in range(12)])
        for genes in samples:
            dist = Distribution(species, genes)
            observed = Counter(direct_score(genes, s) for s in trees)
            assert dist.histogram() == observed, (species, genes, observed, dist.histogram())
            assert sum(observed.values()) == count
            pairs = len(dist.pairs)
            assert all(0 <= d <= pairs and 0 <= ell <= 2*pairs*max(n-1, 0)
                       for d, ell in observed)
            # Complete, deterministic conditional sampling checks on every score.
            seen = set()
            for score, multiplicity in observed.items():
                for rank in range(multiplicity):
                    tree = dist.unrank(score, rank)
                    assert direct_score(genes, tree) == score
                    frozen = key(tree)
                    assert frozen not in seen
                    seen.add(frozen)
                    unranked += 1
            assert seen == {key(s) for s in trees}
            species_evals += len(trees)
            instances += 1
            cells += len(observed)
        cases.append({'taxa': n, 'trees': len(trees), 'forests': len(samples)})
    example = json.loads((Path(__file__).parent/'example.json').read_text())
    dist = Distribution(example['species'], example['genes'])
    observed = Counter(direct_score(example['genes'], s) for s in all_trees(example['species']))
    assert dist.histogram() == observed
    assert Distribution(['a','b','c'], [[['a','b'],'c']]).histogram() == {(0,0):1, (1,3):2}
    receipt = {'status':'passed', 'method':'independent insertion enumeration and path-LCA scoring',
               'instances': instances+1, 'species_tree_scores':species_evals+945,
               'unranking_outputs':unranked, 'score_cells':cells+len(observed),
               'cases':cases, 'lean_compiled':False, 'random_seed':20261129}
    (Path(__file__).parent/'verification.json').write_text(json.dumps(receipt, indent=2)+'\n')
    print(json.dumps(receipt, indent=2))

if __name__ == '__main__':
    main()
