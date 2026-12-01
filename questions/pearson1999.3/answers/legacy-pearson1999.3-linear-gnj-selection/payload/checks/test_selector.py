"""Independent split sets and full sorts, including exhaustive quota policies."""
from itertools import combinations, product
from random import Random
from selector import ParentIndex, Reference, join, quotas, select


def explicit_splits(forest, n):
    universe = frozenset(range(n))
    result = set()
    def visit(node):
        if isinstance(node, int):
            return frozenset({node})
        left, right = node
        side = visit(left) | visit(right)
        if 2 <= len(side) <= n-2:
            result.add(universe-side if 0 in side else side)
        return side
    for node in forest:
        visit(node)
    return result


def sorted_selector(records, splits, quality, diversity, fill):
    ranked = sorted(records)
    if not ranked:
        return set()
    chosen = ranked[:quality]
    bins = {}
    anchor = splits[ranked[0][1:]]
    for x in ranked[quality:]:
        tier = len(anchor-splits[x[1:]])
        bins.setdefault(tier, []).append(x)
    if not bins:
        return set(chosen)
    if fill:
        # Lexicographically prioritize rank within tier, then greatest tier.
        deck = sorted((t, -g, x) for g,lst in bins.items() for t,x in enumerate(lst))
        return set(chosen + [x for _,_,x in deck[:diversity]])
    share, extra = divmod(diversity, len(bins))
    for k,g in enumerate(sorted(bins, reverse=True)):
        chosen += bins[g][:share+(k<extra)]
    return set(chosen)


def check():
    rng = Random(1999)
    tiers = selections = quota_tests = 0
    for count in product(range(4), repeat=4):
        for d in range(15):
            seats = sorted((t,-g) for g,m in enumerate(count) for t in range(m))[:d]
            amount = [sum(-z == g for _,z in seats) for g in range(len(count))]
            assert quotas(count,d,True) == amount
            quota_tests += 1
    for n in range(4,15):
        table = bytearray(n*n)
        for r in range(4,n+1):
            for rep in range(4):
                parents = []
                for p in range(3):
                    leaves = list(range(n))
                    rng.shuffle(leaves)
                    while len(leaves) > r:
                        i,j = sorted(rng.sample(range(len(leaves)),2))
                        leaves = join(leaves,i,j)
                    parents.append(leaves)
                if rep % 2:
                    parents.append(parents[0])
                score = {}
                splits = {}
                for p,parent in enumerate(parents):
                    for i,j in combinations(range(r),2):
                        record = p,i,j
                        score[record] = rng.randrange(4) if rep else 0
                        splits[record] = explicit_splits(join(parent,i,j),n)
                records = [(c,)+record for record,c in score.items()]
                _,p,i,j = min(records)
                ref = Reference(join(parents[p],i,j),n,table)
                anchor = splits[p,i,j]
                for p,parent in enumerate(parents):
                    idx = ParentIndex(parent,ref)
                    for i,j in combinations(range(r),2):
                        assert idx.tier(i,j) == len(anchor-splits[p,i,j])
                        tiers += 1
                ref.release()
                m = len(records)
                for q,d in [(0,0),(1,0),(0,5),(2,7),(m+2,3),(5,m),(m//4,m//3)]:
                    for fill in [True,False]:
                        answer = select(parents,n,lambda p,i,j:score[p,i,j],q,d,
                                        fill=fill,table=table)
                        assert answer == sorted(answer,key=lambda row:row[1:])
                        assert len(answer) == len(set(answer))
                        assert set(answer) == sorted_selector(records,splits,q,d,fill)
                        assert not any(table)
                        selections += 1
    assert select([],4,lambda *_:0,2,3) == []
    print(f"{tiers} candidate RF tiers, {selections} selected beams, {quota_tests} quota vectors agree.")

if __name__ == "__main__":
    check()
