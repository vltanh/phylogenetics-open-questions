"""Independent taxon-triple enumeration, all small hierarchies, and parametric examples."""
from functools import cache
from itertools import combinations, permutations
from math import prod
from random import Random
import json
from triplets import Tree, profile, crossing_moments


def partitions(labels):
    if not labels:
        yield ()
        return
    a = labels[0]
    for rest in partitions(labels[1:]):
        yield ((a,),) + rest
        for i, block in enumerate(rest):
            yield rest[:i]+((a,)+block,)+rest[i+1:]


@cache
def hierarchies(labels):
    if len(labels) == 1:
        return labels
    from itertools import product
    return tuple(t for p in partitions(labels) if len(p)>1
                 for t in product(*(hierarchies(block) for block in p)))


def make(shape,n):
    children = [[] for _ in range(n)]
    def node(branch):
        if isinstance(branch,int):
            return branch
        sons = [node(c) for c in branch]
        children.append(sons)
        return len(children)-1
    node(shape)
    return Tree(children,n)


def clusters(tree):
    sets = [frozenset([i]) for i in range(tree.n)]
    for children in tree.children[tree.n:]:
        sets.append(frozenset.union(*(sets[a] for a in children)))
    return sets


def oracle(sets, triple):
    for c in sets:
        meet = c.intersection(triple)
        if len(meet)==2:
            return tuple(sorted(meet))
    return None


def check(a,b,weights,check_rows=True):
    first, second = clusters(a), clusters(b)
    expected = [0]*5
    for triple in combinations(range(a.n),3):
        x,y = oracle(first,triple),oracle(second,triple)
        if x is not None and y is not None:
            i = int(x != y)
        elif x is not None:
            i = 2
        elif y is not None:
            i = 3
        else:
            i = 4
        expected[i] += prod(weights[x] for x in triple)
    actual,k = profile(a,b,weights)
    assert tuple(expected)==actual,(expected,actual)
    if check_rows:
        rows = crossing_moments(a,b,a.covers_in(b),b.covers_in(a),a.moments(weights))
        dense = {(i,j):(sum(weights[t] for t in u&v),sum(weights[t]**2 for t in u&v))
                 for i,u in enumerate(first) for j,v in enumerate(second)
                 if u&v and u-v and v-u}
        assert k == len(dense)
        assert dense=={(i,j):(w,s) for i,row in enumerate(rows) for j,w,s in row}


def random_tree(n,rng):
    parts = list(range(n))
    while len(parts)>1:
        rng.shuffle(parts)
        degree = rng.randint(2,min(5,len(parts)))
        parts = [tuple(parts[:degree])]+parts[degree:]
    return make(parts[0],n)


def caterpillar(labels):
    tree = labels[-1]
    for a in reversed(labels[:-1]):
        tree = (a,tree)
    return make(tree,len(labels))


if __name__=='__main__':
    rng = Random(317)
    counts = dict(small_hierarchy_pairs=0,random_weighted_pairs=0,
                  caterpillar_permutations=0,central_rearrangements=0)
    for n in range(1,6):
        trees = [make(shape,n) for shape in hierarchies(tuple(range(n)))]
        for i,a in enumerate(trees):
            for j,b in enumerate(trees):
                weights = [((i+2)*(x+1)+j)%7 for x in range(n)]
                check(a,b,weights)
                counts['small_hierarchy_pairs']+=1
    for _ in range(450):
        n = rng.randrange(6,21)
        check(random_tree(n,rng),random_tree(n,rng),[rng.randrange(12) for _ in range(n)])
        counts['random_weighted_pairs']+=1
    for n in range(2,8):
        a = caterpillar(tuple(range(n)))
        padded = caterpillar(tuple(range(n+1)))
        for pi in permutations(range(n)):
            b = caterpillar(pi)
            h = caterpillar(pi+(n,))
            d = profile(a,b)[0][1]
            e = profile(padded,h)[0][1]
            assert e-d == sum(i>j for i,j in combinations(pi,2))
            counts['caterpillar_permutations']+=1
    for s in range(1,42):
        def block(offset):
            group = tuple(range(offset,offset+s))
            return group[0] if s == 1 else group
        x,y,z = (block(i*s) for i in range(3))
        a,b = make(((x,y),z),3*s),make((x,(y,z)),3*s)
        quantities,k = profile(a,b)
        assert k == 1 and quantities[1]==s**3 and quantities[2:4]==(0,0)
        counts['central_rearrangements']+=1
    print(json.dumps(counts,sort_keys=True,indent=2))
