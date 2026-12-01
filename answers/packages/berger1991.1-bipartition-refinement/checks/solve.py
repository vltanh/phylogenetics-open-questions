#!/usr/bin/env python3
"""Exact four-singleton refinement diagnostic; Python standard library only."""
from itertools import product, combinations
from fractions import Fraction
import argparse, json

ROWS = tuple(range(4))
PAIRS = tuple(combinations(ROWS, 2))
START = (0, 0, 1, 1)
REVERSED = (1, 1, 0, 0)
TARGET = (0, 1, 0, 1)
CROSSED = (0, 1, 1, 0)
BRIDGE = (1, 0, 1, 2)
BASIN = frozenset((START, REVERSED))
COMPETITORS = (
 (0,1,2,3), (0,0,1,2), (1,0,1,2), (1,0,2,1),
 (0,1,1,2), (0,1,2,1), (0,1,2,2), (0,0,0,1),
 (0,0,1,0), (1,0,1,1), (0,1,1,1), (0,0,0,0))

def packed(a):
    return set(a) == set(range(max(a) + 1))

ALIGNMENTS = tuple(a for a in product(ROWS, repeat=4) if packed(a))
SPLITS = tuple(frozenset(i for i in ROWS if mask >> i & 1) for mask in range(1,8))

def profile(a, s):
    """Literal ordered columns after restriction and deletion of all-gap columns."""
    return tuple(tuple(i for i in ROWS if i in s and a[i] == j)
                 for j in range(4) if any(i in s and a[i] == j for i in ROWS))

def split_move(a, b, s):
    t = frozenset(ROWS) - s
    return profile(a, s) == profile(b, s) and profile(a, t) == profile(b, t)

def move(a, b):
    return any(split_move(a, b, s) for s in SPLITS)

def pattern(a):
    return tuple(a[i] == a[j] for i,j in PAIRS)

def score(a, w):
    return sum(v for v, match in zip(w, pattern(a)) if match)

def conventional_score(a, s, gap):
    return sum(v if match else -2*gap for v,match in zip(s,pattern(a)))

def columns(a):
    return '|'.join(''.join('abcd'[i] for i in ROWS if a[i] == j)
                    for j in range(max(a)+1))

def report(w, gap=Fraction(0)):
    local = score(START, w)
    scores = {a:score(a,w) for a in ALIGNMENTS}
    optimal = max(scores.values())
    neighbors = [a for a in ALIGNMENTS if move(START,a)]
    margins = [local-score(a,w) for a in COMPETITORS]
    shifts = tuple(x - 2*gap for x in w)
    assert all(conventional_score(a,shifts,gap) == score(a,w)-12*gap for a in ALIGNMENTS)
    return {
      'row_pair_order':['ab','ac','ad','bc','bd','cd'],
      'effective_rewards':list(map(str,w)), 'gap_penalty':str(gap),
      'substitution_scores':list(map(str,shifts)),
      'valid_alignments':len(ALIGNMENTS), 'start_neighbors':len(neighbors),
      'start_score':str(local), 'global_optimum':str(optimal),
      'optimal_alignments':[columns(a) for a in ALIGNMENTS if scores[a] == optimal],
      'strict_trap':all(x>0 for x in margins),
      'twelve_margins':list(map(str,margins)),
      'best_exit_score':str(max(scores[a] for a in neighbors if a not in BASIN)),
      'best_neighbors':[columns(a) for a in neighbors if scores[a] == max(scores[b] for b in neighbors)],
      'raw_start_score':str(local-12*gap), 'raw_global_optimum':str(optimal-12*gap),
      'ratio_warning':'Reward ratios refer to effective zero-gap rewards; a score offset changes ratios.'}

if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--weights',nargs=6,default=['2','3','-5','-5','3','2'])
    p.add_argument('--gap',default='0')
    args=p.parse_args()
    print(json.dumps(report(tuple(map(Fraction,args.weights)),Fraction(args.gap)),indent=2))
