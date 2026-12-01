from itertools import combinations, product
from random import Random
from thresholds import propagate


def candidates(n,h):
    pairs = list(combinations(range(n),2))
    for vals in product(range(h+1),repeat=len(pairs)):
        m = [[h+1]*n for _ in range(n)]
        for (i,j),v in zip(pairs,vals):
            m[i][j] = m[j][i] = v
        if all(m[i][k] >= min(m[i][j],m[j][k]) for i,j,k in product(range(n),repeat=3)):
            yield m


def check(n,h,models,rs,fs,bs):
    ans = propagate(n,h,rs,fs,bs)
    possible = [m for m in models if
                all(m[a][b] > m[a][c] == m[b][c] for a,b,c in rs) and
                all(m[a][b] == m[a][c] == m[b][c] for a,b,c in fs) and
                all(lo<=m[a][b]<=hi for a,b,lo,hi in bs)]
    if not possible:
        assert ans is None
    else:
        assert ans in possible
        assert all(ans[i][j] <= m[i][j] for m in possible for i,j in combinations(range(n),2))


def main():
    rng = Random(199603)
    for n,h in [(3,0),(3,1),(3,2),(4,1),(4,2),(4,3),(5,2)]:
        models = list(candidates(n,h))
        cases=0
        supports=list(combinations(range(n),3))
        for entries in product(range(5),repeat=len(supports)) if n <= 4 else []:
            rs,fs=[],[]
            for (a,b,c),x in zip(supports, entries):
                if x == 4: fs.append((a,b,c))
                elif x: rs.append([(a,b,c),(a,c,b),(b,c,a)][x-1])
            check(n,h,models,rs,fs,[]); cases+=1
        for _ in range(80):
            rs=[tuple(rng.sample(range(n),3)) for _ in range(rng.randrange(5))]
            fs=[rng.choice(supports) for _ in range(rng.randrange(4))]
            bs=[]
            for _ in range(rng.randrange(6)):
                a,b=rng.sample(range(n),2)
                lo,hi=sorted(rng.choices(range(h+1),k=2))
                bs.append((a,b,lo,hi))
            check(n,h,models,rs,fs,bs); cases+=1
        print(f"n={n}, H={h}: {len(models)} matrices, {cases} profiles")


if __name__ == "__main__":
    main()
