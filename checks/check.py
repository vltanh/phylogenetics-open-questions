from itertools import combinations, permutations, product
from random import Random
from opsm import solve, kernel, row_budget_instance, column_budget_instance


def brute(M, a, b):
    n, m = len(M), len(M[0])
    for seq in permutations(range(m), m-b):
        if sum(all(r[i] < r[j] for i, j in zip(seq, seq[1:])) for r in M) >= n-a:
            return True
    return False


def check(M, a, b):
    expect = brute(M, a, b)
    witness = solve(M, a, b)
    assert (witness is not None) == expect
    if witness is not None:
        rows, cols = witness
        assert len(rows) >= len(M)-a and len(cols) >= len(M[0])-b
        assert all(M[r][i] < M[r][j] for r in rows for i,j in zip(cols,cols[1:]))
    rows,cols,ak,bk = kernel(M,a,b)
    assert brute([tuple(M[i][j] for j in cols) for i in rows],ak,bk) == expect


def fixed_order_opt(M, deleted_cols):
    """On the second reduction, enumerate deleted sets. Anchor rows force the base order."""
    m = len(M[0])
    best = 0
    for lost in combinations(range(m), deleted_cols):
        cols = [i for i in range(m) if i not in lost]
        count = sum(all(row[i] < row[j] for i,j in zip(cols,cols[1:])) for row in M)
        best = max(best, count)
    return best


def common_chain(rows):
    m = len(rows[0])
    best = [1]*m
    for i in sorted(range(m),key=rows[0].__getitem__):
        best[i]=1+max((best[j] for j in range(m) if all(r[j]<r[i] for r in rows)),default=0)
    return max(best)


def graphs(n):
    pairs=list(combinations(range(n),2))
    for mask in range(2**len(pairs)):
        yield [e for i,e in enumerate(pairs) if mask>>i&1]


if __name__=='__main__':
    count=0
    for digits in product(range(2),repeat=9):
        M=[digits[i:i+3] for i in range(0,9,3)]
        for a,b in product(range(3),repeat=2):
            check(M,a,b);count+=1
    rng=Random(81393)
    for _ in range(90):
        M=[[rng.randrange(5) for _ in range(6)] for _ in range(7)]
        a,b=rng.randrange(7),rng.randrange(6)
        check(M,a,b);count+=1
    copies=0
    for n in (3,4):
        for edges in graphs(n):
            for k in range(2,n+1):
                if len(edges)<k*(k-1)//2:continue
                maxe=max(sum(set(e)<=set(s) for e in edges) for s in combinations(range(n),k))
                X,a,b=row_budget_instance(n,edges,k)
                row_opt=max(common_chain([r for i,r in enumerate(X) if i not in lost])
                            for lost in combinations(range(len(X)),a))
                assert row_opt==len(edges)+maxe
                Y,a,b=column_budget_instance(n,edges,k)
                assert fixed_order_opt(Y,b)==len(edges)+1+maxe
                copies+=2
    print(f'{count} original and kernel budget decisions matched enumeration.')
    print(f'{copies} extremal values for the two graph reductions matched induced-edge counts.')
