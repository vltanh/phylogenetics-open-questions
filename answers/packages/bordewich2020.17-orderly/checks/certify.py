"""Generate the necessary conditions, find a refutation and replay it with DRAT-trim."""
import argparse
import itertools as it
import subprocess
from pathlib import Path
from pysat.formula import CNF
from pysat.solvers import Solver


def cardinality(splits, k):
    """Truncated unary totalizer. Index j-1 denotes a count of at least j."""
    rows = []
    next_var = max(splits)+1
    level = [[v] for v in splits]
    cap = k+1
    while len(level) > 1:
        new = []
        for h in range(0,len(level),2):
            if h+1 == len(level):
                new.append(level[h])
                continue
            left,right = level[h:h+2]
            count = min(cap,len(left)+len(right))
            parent = list(range(next_var,next_var+count))
            next_var += count
            for i in range(len(left)+1):
                for j in range(len(right)+1):
                    if 0 < i+j <= count:
                        clause = [-left[i-1]] if i else []
                        if j: clause.append(-right[j-1])
                        rows.append(clause+[parent[i+j-1]])
                    if i+j < count:
                        clause = [left[i]] if i < len(left) else []
                        if j < len(right): clause.append(right[j])
                        rows.append(clause+[-parent[i+j]])
            new.append(parent)
        level = new
    root = level[0]
    rows.append([root[k-1]])
    if k < len(root):
        rows.append([-root[k]])
    return rows


def candidates(n):
    """Variable s is the integer mask of the side omitting taxon n-1."""
    full = (1 << n) - 1
    splits = range(1,1 << (n-1))

    def canonical(a):
        return min(a,full ^ a)

    for a,b in it.combinations(splits,2):
        cells = [a & b, a & (full ^ b), (full ^ a) & b, (full ^ a) & (full ^ b)]
        if 0 in cells:
            continue
        p,q,r,s = [v.bit_count() for v in cells]
        diff = p*s - q*r
        heavy = {0,3} if diff > 0 else {1,2} if diff < 0 else set()
        diagonal = canonical(cells[0] | cells[3])
        corners = list(map(canonical,cells))
        for j,corner in enumerate(corners):
            yield [-a,-b,corner] if j in heavy else [-a,-b,corner,diagonal]
        yield [-v for v in [a,b,diagonal,*corners]]
    for quartet in it.combinations(range(n),4):
        classes = {i:[] for i in range(8)}
        for s in splits:
            side = sum((s >> x & 1) << j for j,x in enumerate(quartet))
            classes[min(side,15 ^ side)].append(s)
        for a,b in it.combinations(range(1,8),2):
            yield classes[a]+classes[b]
        if quartet == (0,1,2,3):
            for i in range(1,8):
                yield classes[i]
    yield from cardinality(splits,n*(n-1)//2)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('n',type=int)
    parser.add_argument('--work',type=Path,required=True)
    parser.add_argument('--checker',type=Path,required=True)
    args = parser.parse_args()
    args.work.mkdir(parents=True,exist_ok=True)
    prefix = args.work/f'orderly-{args.n}'
    cnf = CNF(from_clauses=candidates(args.n))
    cnf_file = prefix.with_suffix('.cnf')
    drat_file = prefix.with_suffix('.drat')
    cnf.to_file(cnf_file)
    with Solver(name='g4', bootstrap_with=cnf.clauses, with_proof=True) as solver:
        if solver.solve():
            raise SystemExit('Necessary conditions admit a model; this instance has no refutation.')
        with drat_file.open('w') as output:
            for step in solver.get_proof():
                print(step,file=output)
    proc = subprocess.run([str(args.checker.absolute()),str(cnf_file),str(drat_file),'-U'],
                          check=True,stdout=subprocess.PIPE,text=True)
    assert 's VERIFIED' in proc.stdout
    print(args.n,cnf.nv,len(cnf.clauses),'independently verified',flush=True)


if __name__ == '__main__':
    main()
