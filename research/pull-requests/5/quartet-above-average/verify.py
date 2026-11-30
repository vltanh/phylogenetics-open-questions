"""Independent small-tree optimization and exact certification checks."""
from itertools import combinations, product
from random import Random
import quartet as q

def insert(tree, v):
    yield (tree, v)
    if isinstance(tree, tuple):
        a, b = tree
        for s in insert(a, v):
            yield (s, b)
        for s in insert(b, v):
            yield (a, s)

def all_trees(n):
    trees = [(1, 2)]
    for v in range(3, n):
        trees = [out for tree in trees for out in insert(tree, v)]
    return [(0, t) for t in trees]

def signature(tree, four):
    """Infer quartet by scanning edge-induced splits, independently of distances."""
    positions = {v: i for i, v in enumerate(four)}
    clades = set()
    def visit(t):
        if isinstance(t, tuple):
            mask = visit(t[0]) | visit(t[1])
        else:
            mask = (1 << positions[t]) if t in positions else 0
        clades.add(mask)
        return mask
    visit(tree)
    return next(i for i, (a,b) in enumerate(((3,12),(5,10),(9,6))) if a in clades or b in clades)

def value(poly, bits):
    return sum(-c if (bits & m).bit_count()%2 else c for m,c in poly.items())

def scaled_color(data, colors):
    s = 0
    for four, w in data.items():
        events = [any(colors[four[i]] == colors[four[j]] for i,j in pairs) for pairs in q.MATCH]
        if sum(events) == 1:
            s += 16*(3*w[events.index(True)]-sum(w))
    return s

def rows_for(data, labels):
    rows = []
    for four, w in data.items():
        for pairs, weight in zip(q.MATCH, w):
            rows.append([labels[four[i]] for pair in pairs for i in pair] + [weight])
    return rows

def main():
    rng = Random(7331)
    for n in (4,5,6,7):
        trees = all_trees(n)
        assert len(trees) == {4:3,5:15,6:105,7:945}[n]
        fours = list(combinations(range(n), 4))
        sigs = [[signature(t, f) for f in fours] for t in trees]
        samples = ([tuple(int(i == win) for i in range(3)) for win in combo]
                   for combo in product(range(3),repeat=len(fours))) if n<=5 else (
                   [tuple(rng.randrange(6) for _ in range(3)) for f in fours] for _ in range(12))
        for weights in samples:
            data = dict(zip(fours,weights))
            opt = max(sum(w[j] for w,j in zip(weights, sig)) for sig in sigs)
            answer, witness = q.exact_tree(n,data)
            assert answer == opt == sum(w[signature(witness,f)] for f,w in data.items())
        data = {f:tuple(rng.randrange(7) for _ in range(3)) for f in fours}
        coeff, energy = q.polynomial(data)
        assert max(m.bit_count() for m in coeff) <= 6
        basis, _ = q.basis_of(coeff)
        assert len(basis) == 2*(n-1)
        coloring = q.rank_coloring(coeff)
        assert value(coeff,coloring) >= (len(basis)+5)//6
        keep, projected = q.project_roles(coeff,n)
        assert 8*sum(a*a for a in projected.values()) >= energy
        for bits in (range(256) if n == 4 else [rng.randrange(4**n) for _ in range(20)]):
            colors = [(bits >> (2*i)) & 3 for i in range(n)]
            assert value(coeff,bits) == scaled_color(data,colors)
            tree = q.lift_coloring(colors,data)
            achieved = sum(w[signature(tree,f)] for f,w in data.items())
            assert 48*achieved-16*sum(map(sum,data.values())) >= value(coeff,bits)
    labels = list('abcde')
    rows = [['a','b','c','d',9],['c','d','b','a',2],['a','c','b','d',5],['a','d','b','c',5]]
    for k in range(7):
        res = q.solve(labels,rows,k)
        assert res['yes'] == (k<=4)
    constant = q.solve(labels,rows_for({(0,1,2,3):(5,5,5)}, labels),1)
    assert constant['score']==5 and not constant['yes']
    for n, weight, method in [(192,1,'rank'),(8,100000,'energy'),(8,1,'exact')]:
        labels = [str(i) for i in range(n)]
        data = {tuple(range(i,i+4)):(weight,0,0) for i in range(0,n,4)}
        result = q.solve(labels, rows_for(data,labels),1)
        assert result['method']==method and result['yes']
        score = sum(w[signature(result['tree'],tuple(labels[v] for v in f))] for f,w in data.items())
        assert score == result['score'] and 3*score>=sum(map(sum,data.values()))+3
    signed = q.solve(list("abcd"), [["a","b","c","d",-12]], 4)
    assert signed["yes"] and signed["score"] == 0
    # A large signed contrast with overlap and ties exercises the moment witness.
    data = {f: tuple(100000*rng.randrange(4) for _ in range(3)) for f in combinations(range(7),4)}
    coeff, _ = q.polynomial(data)
    assert value(coeff,q.energy_coloring(coeff,7,48)) > 48
    print('Passed 246 complete systems on 4–5 taxa, 24 weighted systems on 6–7 taxa,')
    print('all 256 four-taxon colorings, 60 larger colorings, and all decision branches.')

if __name__ == '__main__':
    main()
