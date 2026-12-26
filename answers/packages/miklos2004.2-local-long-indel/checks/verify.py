"""Independent enumeration of endpoints and every core matching."""

from fractions import Fraction as F
from itertools import combinations
from random import Random

from local import align_local, best_local, convolution, conditioned_bayes_factor, total_variation_certificate, zeros


def matchings(left, right):
    for h in range(min(len(left),len(right))+1):
        for rows in combinations(left,h):
            for cols in combinations(right,h):
                yield tuple(zip(rows, cols, strict=True))


def exhaustive(match, tables, gamma, prefixes, suffixes):
    m,n = len(prefixes[0])-1,len(prefixes[1])-1
    left, middle, right, sterile = tables
    total = matched = best = F(0)
    homology, start, end = [zeros(m+1, n+1) for _ in range(3)]
    maximizers = set()
    for i in range(m+1):
        for j in range(n+1):
            for a in range(i,m+1):
                for b in range(j,n+1):
                    size = a-i
                    common = ((1-gamma)*gamma**size*prefixes[0][i]*prefixes[1][j]*
                              suffixes[0][m-a]*suffixes[1][n-b])
                    for chain in matchings(range(i+1,a+1),range(j+1,b+1)):
                        if not chain:
                            mass = sterile.get((size,b-j),0)
                        else:
                            k,l = chain[0]
                            mass = left.get((k-i-1,l-j-1),0)*match[k-1][l-1]
                            for w,z in chain[1:]:
                                mass *= middle.get((w-k-1,z-l-1),0)*match[w-1][z-1]
                                k,l = w,z
                            mass *= right.get((a-k,b-l),0)
                        mass *= common
                        key = ((i,j),chain,(a,b))
                        if mass > best:
                            best, maximizers = mass, {key}
                        if mass == best and mass:
                            maximizers.add(key)
                        total += mass
                        start[i][j] += mass
                        end[a][b] += mass
                        if chain:
                            matched += mass
                        for k,l in chain:
                            homology[k][l] += mass
    posterior = [[[p/total for p in row] for row in table] if total else table
                 for table in (homology,start,end)]
    return (total,matched,*posterior),best,maximizers


def convolution_check(rng):
    for _ in range(240):
        a,b,c,d = (rng.randrange(1,8) for _ in range(4))
        h,w = rng.randrange(1,12),rng.randrange(1,12)
        x = [[F(rng.randrange(12),rng.randrange(1,10)) for _ in range(b)] for _ in range(a)]
        y = [[F(rng.randrange(12),rng.randrange(1,10)) for _ in range(d)] for _ in range(c)]
        expected = zeros(h,w)
        for i in range(a):
            for j in range(b):
                for k in range(c):
                    for l in range(d):
                        if i+k < h and j+l < w:
                            expected[i+k][j+l] += x[i][j]*y[k][l]
        assert expected == convolution(x,y,h,w)


def contract_check():
    tables = ({(0, 0): "3/4"}, {}, {(0, 0): 1}, {(1, 1): "1/16"})
    flanks = ((1, 0), (1, 0))
    args = (((F(3, 2),),), tables, "2/3", flanks, flanks)
    model = align_local(*args)
    assert model.total == F(19, 72) and model.matched == F(1, 4)
    assert model.homology[1][1] == F(18, 19)
    assert model.start[0][0] == model.end[1][1] == 1
    assert best_local(*args) == (F(1, 4), ((0, 0), ((1, 1),), (1, 1)))
    assert total_variation_certificate(1, 3) == F(2, 3)
    assert convolution([], [[1]], 2, 2) == zeros(2, 2)
    assert convolution([["1/3"]], [[2]], 1, 1) == [[F(2, 3)]]
    for scorer in (align_local, best_local):
        for params in ((((-1,),), *args[1:]), (*args[:2], 2, *args[3:])):
            try:
                scorer(*params)
            except ValueError:
                pass
            else:
                raise AssertionError("invalid local model was accepted")


def main():
    rng = Random(4195)
    convolution_check(rng)
    contract_check()
    count = 0
    for m in range(6):
        for n in range(6):
            for _ in range(6):
                tables = [{(i,j): F(rng.randrange(6),rng.randrange(1,12))
                           for i in range(m+1) for j in range(n+1)
                           if rng.randrange(3)}
                           for _ in range(4)]
                prefixes = [[F(rng.randrange(6),rng.randrange(1,12)) for _ in range(length+1)]
                            for length in (m,n)]
                suffixes = [[F(rng.randrange(6),rng.randrange(1,12)) for _ in range(length+1)]
                            for length in (m,n)]
                ratios = [[F(rng.randrange(8),rng.randrange(1,7)) for _ in range(n)]
                          for _ in range(m)]
                gamma = F(rng.randrange(1,7),8)
                expected, maximum, maximizers = exhaustive(ratios,tables,gamma,prefixes,suffixes)
                actual = align_local(ratios,tables,gamma,prefixes,suffixes)
                assert expected == actual
                best, trace = best_local(ratios,tables,gamma,prefixes,suffixes)
                assert best == maximum and (trace in maximizers if maximum else trace is None)
                if actual.total:
                    assert sum(map(sum,actual.start)) == sum(map(sum,actual.end)) == 1
                ones = [[F(1)]*n for _ in range(m)]
                lengths = align_local(ones,tables,gamma,prefixes,suffixes)
                if lengths.matched:
                    assert conditioned_bayes_factor(lengths,lengths) == 1
                matched_tables = tables[:3] + [{}]
                conditioned, condmax, condpaths = exhaustive(ratios,matched_tables,gamma,prefixes,suffixes)
                assert conditioned == align_local(ratios,tables,gamma,prefixes,suffixes,require_match=True)
                weight, path = best_local(ratios,tables,gamma,prefixes,suffixes,require_match=True)
                assert weight == condmax and (path in condpaths if condmax else path is None)
                count += 2
    print(f"240 exact polynomial products and {count} exhaustive local alignments, marginals and maximum traceback checks.")


if __name__ == "__main__":
    main()
