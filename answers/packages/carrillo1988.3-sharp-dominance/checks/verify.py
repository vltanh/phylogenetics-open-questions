"""Compare both filters with full rescoring after deleting double gaps."""
from itertools import combinations, product
from random import Random
from dominance import first_blocks, profile_bound, prune_cell, timing, unrestricted


def score(columns, edges, extension=(2, 3)):
    value = 0
    for i, j, a, b in edges:
        prev = 0
        for mask in columns:
            x, y = mask >> i & 1, mask >> j & 1
            if x or y:
                sign = x - y
                if sign:
                    value += extension[0] if sign > 0 else extension[1]
                    if sign != prev:
                        value += a if sign > 0 else b
                prev = sign
    return value


def unrestricted_paths(counts):
    if any(counts):
        for mask in range(1, 1 << len(counts)):
            nxt = tuple(c - (mask >> i & 1) for i, c in enumerate(counts))
            if min(nxt) >= 0:
                for rest in unrestricted_paths(nxt):
                    yield (mask,) + rest
    else:
        yield ()


def merges(left, right):
    if not left or not right:
        yield left + right
        return
    for head, a, b in ((left[0],left[1:],right), (right[0],left,right[1:]),
                       (left[0] | right[0],left[1:],right[1:])):
        for rest in merges(a, b):
            yield (head,) + rest


def main():
    free = profile = strict = 0
    rng = Random(198803)
    for k in range(1, 4):
        edges = [(i,j,1+i+j,(i+j)%3) for i,j in combinations(range(k),2)]
        for used in product(range(2), repeat=k):
            paths = list(unrestricted_paths(used))
            for remaining in product(range(2), repeat=k):
                tails = list(unrestricted_paths(remaining))
                for p, q in product(paths, repeat=2):
                    vals = [score(p+tail,edges)-score(q+tail,edges) for tail in tails]
                    u = unrestricted(timing(k,p),timing(k,q),remaining,edges)
                    assert max(vals) == score(p,edges)-score(q,edges)+u
                    free += 1
    for _ in range(500):
        left = tuple(rng.randrange(1,4) for _ in range(rng.randrange(1,4)))
        right = tuple(rng.randrange(1,4)<<2 for _ in range(rng.randrange(1,4)))
        lp = tuple(rng.randrange(1,4) for _ in range(rng.randrange(4)))
        rp = tuple(rng.randrange(1,4)<<2 for _ in range(rng.randrange(4)))
        edges = [(i,j,rng.randrange(5),rng.randrange(5)) for i in (0,1) for j in (2,3)]
        ps = list(merges(lp,rp))
        tails = list(merges(left,right))
        lb,rb = first_blocks(left,3),first_blocks(right,12)
        live = [any((mask >> i) & 1 for mask in left+right) for i in range(4)]
        for p,q in [(rng.choice(ps),rng.choice(ps)) for _ in range(4)]:
            s,t = timing(4,p),timing(4,q)
            value = profile_bound(s,t,lb,rb,edges)
            brute = max(score(p+x,edges)-score(q+x,edges) for x in tails)
            assert value == brute-score(p,edges)+score(q,edges)
            u = unrestricted(s,t,live,edges)
            assert value <= u
            strict += int(value < u)
            profile += 1
    cell_tests = empty = 0
    for used in product(range(2), repeat=3):
        edges = [(0,1,2,1), (0,2,1,3), (1,2,2,3)]
        prefixes = list(unrestricted_paths(used))
        for rem in product(range(2), repeat=3):
            tails = list(unrestricted_paths(rem))
            records = []
            for p in prefixes:
                lower = sum(min(score(p+r,[e])-score(p,[e]) for r in tails) for e in edges)
                records.append((score(p,edges),timing(3,p),lower))
            opt = min(score(p+r,edges) for p in prefixes for r in tails)
            for budget in (opt-1,opt,opt+1):
                keep = prune_cell(records, budget, lambda s,t: unrestricted(s,t,rem,edges))
                vals = [score(p+r,edges) for p,rec in zip(prefixes,records)
                        for r in tails if rec in keep and score(p+r,edges)<=budget]
                assert min(vals,default=None) == (opt if opt<=budget else None)
                cell_tests += 1
                empty += int(not keep)
    print(f'{cell_tests} cell thresholds checked, {empty} lists emptied.')
    # Both profile suffixes consist of one column. Each base row has m copies.
    for m in range(1, 9):
        groups = [sum(1 << (4*h+i) for h in range(m)) for i in range(4)]
        a,b,c,d = groups
        p,q = (a,c,d,b), (c,a,b,d)
        edges = [(i,j,1,1) for i in range(4*m) if i%4 < 2
                 for j in range(4*m) if j%4 >= 2]
        s,t = timing(4*m,p),timing(4*m,q)
        assert score(p,edges,(0,0)) == score(q,edges,(0,0)) == 8*m*m
        assert unrestricted(s,t,[True]*(4*m),edges) == 2*m*m
        assert profile_bound(s,t,[a|b],[c|d],edges) == 0
        assert all(score(p+x,edges,(0,0)) == score(q+x,edges,(0,0))
                   for x in merges((a|b,), (c|d,)))
    print('8 replicated strict pruning examples checked.')
    print(f'{free} unrestricted comparisons, {profile} profile comparisons, '
          f'{strict} profile bounds strictly below unrestricted bounds.')
if __name__ == '__main__':
    main()
