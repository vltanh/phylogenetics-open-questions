"""Independent literal path oracle and exhaustive finite exact-division checks."""
from collections import Counter
from itertools import combinations, product

from experiment import MODES, encode, factors, host, isomorphic, nx, quotient, reconstruct


def literal_checks():
    panel = [(f,k) for f, sizes in {
        "tree":range(3,9),"single-theta":range(3,10),"reduced-chain":range(1,5),
        "diamond-chain":range(1,6),"mixed":range(1,6)}.items() for k in sizes]
    pairs = 0
    for f,k in panel:
        g,n = host(f,k)
        obs = factors(g,n)
        actual = {(x,y):tuple(sorted(len(p)-1 for p in nx.all_simple_paths(g,x,y)))
                  for x,y in combinations(range(n),2)}
        pairs += len(actual)
        for mode in MODES:
            low,high,cells = data = encode(obs,n,mode)
            for (x,y), entry in actual.items():
                assert (low[x][y],high[x][y]) == (min(entry),max(entry))
                if mode=="occurrences":
                    assert cells[x,y] == entry
                elif mode=="histogram":
                    assert dict(cells[x,y]) == Counter(entry)
            got,_ = reconstruct(data,mode)
            assert isomorphic(g,got,n)
    return len(panel), pairs


def exact_quotient_checks():
    ledger = [dict((i,c) for i,c in enumerate(v) if c) for v in product(range(3), repeat=3) if any(v)]
    for a,r in product(ledger,repeat=2):
        old = Counter()
        for i,ai in a.items():
            for j,rj in r.items():
                old[i+j] += ai*rj
        divisor = tuple(sorted(a.items()))
        assert dict(quotient(tuple(sorted(old.items())),divisor,"histogram")) == r
        expanded = tuple(old.elements())
        assert Counter(quotient(tuple(sorted(expanded)),divisor,"occurrences")) == r
    return len(ledger)**2


if __name__=="__main__":
    families, pairs = literal_checks()
    print(f"{families} literal graphs, {pairs} taxon pairs, all three encoders and outputs; "
          f"{exact_quotient_checks()} exact divisions in both full representations")
