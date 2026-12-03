"""Verify 16 pairwise request-disjoint five-taxon lower bounds against the original table."""
import sys
from itertools import combinations, permutations
from pathlib import Path

def feasible(labels, obs):
    for order in permutations(labels):
        loc = {x:i for i,x in enumerate(order)}
        if all((loc[a]<loc[c]) == (loc[b]<loc[c]) for a,b,c in obs):
            return True
    return False

if __name__=='__main__':
    data = {tuple(map(int,line.split())) for line in Path(sys.argv[1]).read_text().splitlines() if line.strip()}
    taken = set()
    cert = Path(__file__).with_name('disjoint-obstructions.txt').read_text().splitlines()
    for line in cert:
        obs = {tuple(map(int,t.split(','))) for t in line.split()}
        labels = set.union(*(set(t) for t in obs))
        assert len(labels)==5 and obs <= data and taken.isdisjoint(obs)
        assert not feasible(labels,obs)
        taken.update(obs)
    all_labels = set.union(*(set(t) for t in data))
    by_triple = {frozenset(t):t for t in data}
    quartets = 0
    for group in combinations(all_labels,4):
        rows = [by_triple[frozenset(t)] for t in combinations(group,3)]
        assert feasible(group,rows)
        quartets += 1
    print(f"{len(cert)} disjoint obstructions; every one of {quartets} four-taxon restrictions is feasible")
