#!/usr/bin/env python3
"""Regression for graph construction and Newick output beyond recursion depth."""
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from decoder import Decoded, TreeQueries

n = 2000
comb = 0
for i in range(1, n-2):
    comb = (comb, i)
components = (comb, n-2, n-1)
query = TreeQueries(components, n)
assert query.displays((0, 1, n-2, n-1))
assert query.displays((0, 1, 2, 3))
assert not query.displays((0, n-2, 1, n-1))
answer = Decoded(components, [], 0, 0, True, 'deep output regression')
newick = answer.newick()
assert newick.endswith(';')
assert newick.count('(') == newick.count(')') == n-2
assert newick.count(',') == n-1
print('Deep caterpillar graph queries and Newick output passed: 2000 taxa')
