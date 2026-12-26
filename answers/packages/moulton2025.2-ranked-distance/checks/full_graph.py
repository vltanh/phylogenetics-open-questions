from itertools import combinations
from functools import cache
from collections import deque
from sys import argv


def join_size(p, q):
    """Count blocks after closing two partitions under common membership."""
    blocks = list(p)
    for b in q:
        merged = b
        keep = []
        for a in blocks:
            if a & b:
                merged |= a
            else:
                keep.append(a)
        blocks = keep + [merged]
    return len(blocks)


def heights(x, y):
    """Column heights of the join rank increments, including the singleton row."""
    result = [0] * (len(y) - 1)
    for p in x:
        sizes = [join_size(p, q) for q in y]
        for j, (before, after) in enumerate(zip(sizes, sizes[1:])):
            assert before - after in (0, 1)
            result[j] += before - after
    return result


def tree_distance(x, y):
    """Distance in either discrete graph for tree chains on the same labels."""
    h = heights(x, y)
    return sum(a > b for j, a in enumerate(h) for b in h[j + 1:])


def tree_path(x, y):
    """Construct a shortest path from x to y by moving a prescribed merger down."""
    path = [x]
    while x != y:
        j = next(i for i, (p, q) in enumerate(zip(x, y)) if p != q)
        a, b = set(y[j - 1]) - set(y[j])
        r = next(i for i in range(j + 1, len(x))
                 if any(c & a and c & b for c in x[i]))
        base = x[r - 2]
        u, v = [c for c in base if c & (a | b)]
        merged = tuple(sorted((set(base) - {u, v}) | {u | v}))
        x = x[:r - 1] + (merged,) + x[r:]
        path.append(x)
    return path


def transitions(state):
    for i,j in combinations(range(len(state)),2):
        a,b = state[i],state[j]
        orig = [c for k,c in enumerate(state) if k not in (i,j)]
        yield tuple(sorted(orig+[a|b]))
    for i,j,k in combinations(range(len(state)),3):
        orig = [c for l,c in enumerate(state) if l not in (i,j,k)]
        a,b,c = state[i],state[j],state[k]
        for x,y,z in [(a,b,c),(b,a,c),(a,c,b)]:
            yield tuple(sorted(orig+[x|y,y|z]))


def search(n):
    @cache
    def moves(state):
        return list(transitions(state))
    enc={}
    cover=[]
    def code(state):
        if state not in enc:
            enc[state]=len(cover)
            cover.append(state)
        return enc[state]
    def chains(path,states):
        if len(states)==2:
            yield path
            return
        for new in moves(states):
            yield from chains(path+(code(new),),new)
    routes=list(chains((),tuple(1<<i for i in range(n))))
    tree_states={i for i,state in enumerate(cover) if sum(x.bit_count() for x in state)==n}
    trees={i for i,c in enumerate(routes) if set(c)<=tree_states}
    cells={}
    members=[]
    neighbor=[]
    for i,c in enumerate(routes):
        row=[]
        for rank in range(len(c)):
            key=(rank,c[:rank]+c[rank+1:])
            if key not in cells:
                cells[key]=len(members)
                members.append([])
            k=cells[key]
            members[k].append(i)
            row.append(k)
        neighbor.append(row)
    print(n,len(routes),len(trees),len(members),flush=True)
    def bfs(start, only_trees):
        dist = {start: 0}
        crossed = set()
        queue = deque([start])
        while queue:
            i = queue.popleft()
            if i in trees:
                assert i not in crossed, "a shortest path leaves and returns to trees"
            for cell in neighbor[i]:
                for j in members[cell]:
                    if only_trees and j not in trees:
                        continue
                    if j not in dist:
                        dist[j] = dist[i] + 1
                        queue.append(j)
                    if dist[j] == dist[i] + 1 and (i in crossed or j not in trees):
                        crossed.add(j)
        return dist
    def ranked_shape(c):
        sub={1<<i:'x' for i in range(n)}
        before=set(sub)
        for r,state in enumerate([cover[k] for k in c]+[(2**n-1,)]):
            after=set(state)
            a,b=before-after
            u,=after-before
            sub[u]=str(r)+'('+','.join(sorted((sub[a],sub[b])))+')'
            before=after
        return sub[2**n-1]
    sources={}
    for i in trees:
        sources.setdefault(ranked_shape(routes[i]),i)
    def chain(i):
        return (tuple(1 << k for k in range(n)),) + tuple(
            cover[k] for k in routes[i]) + ((2**n - 1,),)

    for start in sources.values():
        ordinary = bfs(start, True)
        ambient = bfs(start, False)
        assert len(ambient) == len(routes) and len(ordinary) == len(trees)
        x = chain(start)
        for end in trees:
            y = chain(end)
            assert tree_distance(x, y) == ordinary[end] == ambient[end]
            path = tree_path(x, y)
            assert path[0] == x and path[-1] == y
            assert len(path) == ordinary[end] + 1
            for a, b in zip(path, path[1:]):
                assert sum(c != d for c, d in zip(a, b)) == 1
                assert all(c in moves(d) for d, c in zip(b, b[1:]))
                assert all(sum(k.bit_count() for k in p) == n for p in b)
    print("convexity, lengths and paths agree", n, len(sources), flush=True)


if __name__ == "__main__":
    n = int(argv[1]) if len(argv) > 1 else 5
    if n < 2:
        raise SystemExit("supply at least two labels")
    search(n)
