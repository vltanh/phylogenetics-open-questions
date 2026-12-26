"""Independent enumeration of full split systems for up to six leaves."""
from functools import lru_cache
from itertools import combinations
from random import Random

from parents import Parents, profile


@lru_cache(None)
def all_trees(taxa):
    root = taxa[0]
    other = set(taxa) - {root}
    sides = [frozenset(group) for k in range(2,len(taxa)-1)
             for group in combinations(sorted(other),k)]
    result = [frozenset()]
    for side in sides:
        # In the orientation away from root, compatibility is laminarity.
        result += [tree | {side} for tree in result
                   if all(not s & side or s <= side or side <= s for s in tree)]
    return result


def exhaustive(trees):
    taxa, P=profile(trees)
    full = set(taxa)
    def displays(system):
        for a,b in P:
            if not any((set(a)<=z and set(b)<=full-z) or (set(b)<=z and set(a)<=full-z)
                       for z in system):
                return False
        return True
    return {system for system in all_trees(tuple(taxa))
            if displays(system) and all(not displays(system-{z}) for z in system)}


def check(trees):
    expected=exhaustive(trees)
    p=Parents(trees)
    answers={frozenset(frozenset(z) for z in p.unrank(i)) for i in range(p.count)}
    assert answers==expected and len(answers)==p.count,(trees,p.count,len(expected))
    return p.count


if __name__=="__main__":
    labels=list("abcdef")
    quartets=[]
    for group in combinations(labels,4):
        a,*rest=group
        for j,b in enumerate(rest):
            quartets.append([a,b,rest[:j]+rest[j+1:]])
    assert len(all_trees(tuple(labels)))==236
    assert check(["x"])==check([["x","y"]])==check([labels])==1
    for q in quartets:
        check([labels,q])
    for q,r in combinations(quartets,2):
        check([labels,q,r])
    rng=Random(2026)
    for _ in range(60):
        check([labels,*rng.sample(quartets,3)])
    assert check([["a","b",["c",["d","e"]]], ["a","b",["d","e"]]])==1
    assert check([["1","2",["4","5"]],["3","4",["1","6"]],["5","6",["2","3"]]])==2
    # In one partial-split data all free taxa independently choose an endpoint.
    leaves=["a","b","c","d"]+[f"free{i}" for i in range(1000)]
    z=Parents([leaves,["a","b",["c","d"]]])
    assert z.count==2**1000 and z.unrank(0)!=z.unrank(z.count-1)
    print("Checked 236 candidate trees on six taxa, 45 single, 990 pair and 60 triple quartet profiles,")
    print("three degenerate/star cases, one multiply witnessed split, the original two-parent example,")
    print("and exact count and extreme ranks for 2^1000 minimal parents on 1004 taxa.")
