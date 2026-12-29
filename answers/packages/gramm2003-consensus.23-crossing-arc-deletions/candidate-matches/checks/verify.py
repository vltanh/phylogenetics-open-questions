from itertools import combinations, product
from random import Random
from solver import instance, blocks, formula, solve


def induced(a, arcs, positions):
    return (tuple(a[i] for i in positions),
            tuple((i,j) for i,j in combinations(range(len(positions)),2)
                  if (positions[i],positions[j]) in arcs))


def oracle(a,b,x,y,length):
    left = {induced(a,x,ids) for ids in combinations(range(len(a)), length)}
    return any(induced(b,y,ids) in left for ids in combinations(range(len(b)),length))


def true_formula(clauses, limit, n):
    for bits in range(1 << n):
        bad = sum(not any(bool(bits & (1 << (abs(v)-1))) == (v>0) for v in c) for c in clauses)
        if bad <= limit:
            return True
    return False


def test(a,b,x,y,ka,kb,cnf=False):
    length = max(0,len(a)-ka,len(b)-kb)
    expected = oracle(a,b,x,y,length)
    value = instance(a,b,x,y,ka,kb)
    witness = solve(a,b,x,y,ka,kb)
    assert (witness is not None) == expected
    if witness is not None:
        assert len(witness)==length
        assert induced(a,x,[p for p,q in witness]) == induced(b,y,[q for p,q in witness])
        assert all(j<v for (_,j),(_,v) in zip(witness,witness[1:]))
    if value is None:
        return 0
    pairs,edges,length = value
    groups = blocks(pairs)
    assert sorted(v for g in groups for v in g) == list(range(len(pairs)))
    assert all(len(g)==1 or g[1] in edges[g[0]] for g in groups)
    if cnf and len(pairs)<=9:
        f,k = formula(pairs,edges,length)
        assert true_formula(f,k,len(pairs)) == expected
        return 1
    return 0


def main():
    alph = list(product(range(2),repeat=3))
    edges = list(combinations(range(3),2))
    graphs = [{e for k,e in enumerate(edges) if mask & 1<<k} for mask in range(8)]
    count = audit = 0
    for a,b in product(alph,repeat=2):
        for x,y in product(graphs, repeat=2):
            for k in range(3):
                audit += test(a,b,x,y,k,k,cnf=k<2)
                count += 1
    rng=Random(1276)
    for _ in range(450):
        n,m = rng.randrange(3,8),rng.randrange(3,8)
        word=lambda k: tuple(rng.randrange(3) for _ in range(k))
        graph=lambda k: {e for e in combinations(range(k),2) if rng.random()<0.25}
        audit += test(word(n),word(m),graph(n),graph(m),rng.randrange(4),rng.randrange(4),True)
        count += 1
    # Three symbols, pairwise crossing annotations and large equal deletion budgets.
    a,b='a'*8+'g'*24,'c'*8+'g'*24
    x={(8+i,20+i) for i in range(12)}
    pairs,edges,length=instance(a,b,x,x,8,8)
    assert len(pairs)==length==24 and len(blocks(pairs))==24
    assert solve(a,b,x,x,8,8)==pairs
    print(count,'alignment comparisons;',audit,'CNF optima compared; large crossing family passed')


if __name__=='__main__':
    main()
