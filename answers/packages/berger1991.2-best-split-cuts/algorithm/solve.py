#!/usr/bin/env python3
"""Exact best bipartition for singleton rows initially sharing one column.

Python standard library only. Costs are rational. The exhaustive method is
exponential; the binary fixed-cost method is quadratic in the number of rows.
"""
from fractions import Fraction as Q
from itertools import combinations, product
import argparse
import json

PATHS = ("D", "HV", "VH")
GUARD_PATHS = ("DD", "HDV", "VDH")


def rational(x):
    if isinstance(x, float):
        raise ValueError("Use rational strings or integers, not floating-point input")
    return Q(x)


class Instance:
    def __init__(self, labels, alphabet, substitution, gap, weights=None):
        self.labels = tuple(labels)
        self.alphabet = tuple(alphabet)
        self.n = len(self.labels)
        assert self.n >= 2 and len(set(self.alphabet)) == len(self.alphabet)
        self.codes = tuple(self.alphabet.index(a) for a in self.labels)
        self.cost = tuple(tuple(rational(v) for v in r) for r in substitution)
        q = len(self.alphabet)
        assert len(self.cost) == q and all(len(r) == q for r in self.cost)
        assert all(self.cost[a][b] == self.cost[b][a] for a in range(q) for b in range(q))
        self.gap = rational(gap)
        assert self.gap >= 0
        self.pairs = tuple(combinations(range(self.n), 2))
        self.weights = tuple(map(rational, weights)) if weights is not None else (Q(1),)*len(self.pairs)
        assert len(self.weights) == len(self.pairs) and all(w >= 0 for w in self.weights)

    def baseline(self):
        return sum((w*self.cost[self.codes[i]][self.codes[j]]
                    for (i, j), w in zip(self.pairs, self.weights)), Q(0))

    def gain(self, side):
        return sum((w*(self.cost[self.codes[i]][self.codes[j]]-2*self.gap)
                    for (i, j), w in zip(self.pairs, self.weights) if side[i] != side[j]), Q(0))

    def literal(self, side, path):
        """Score actual output columns; no cut identity is used here."""
        assert len(side) == self.n and path in PATHS
        columns = []
        for move in path:
            columns.append(tuple(True if move == 'D' else (s if move == 'H' else not s)
                                 for s in side))
        total = Q(0)
        for (i, j), w in zip(self.pairs, self.weights):
            for col in columns:
                if col[i] and col[j]:
                    total += w*self.cost[self.codes[i]][self.codes[j]]
                elif col[i] or col[j]:
                    total += w*self.gap
        return total

    def splits(self):
        """Fix row0 on the false side to quotient complementary splits."""
        for bits in range(1, 1 << (self.n-1)):
            yield (False,)+tuple(bool(bits >> i & 1) for i in range(self.n-1))

    def exhaustive(self):
        best, winners = None, []
        for side in self.splits():
            costs = [self.literal(side, p) for p in PATHS]
            value = min(costs)
            assert value == self.baseline()-max(0, self.gain(side))
            paths = [p for p, c in zip(PATHS, costs) if c == value]
            if best is None or value < best:
                best, winners = value, [(side, paths)]
            elif value == best:
                winners.append((side, paths))
        return best, winners

    def binary_fixed_cost(self):
        assert len(set(self.labels)) <= 2 and self.gap == 1
        assert all(self.cost[a][b] == (0 if a == b else 3)
                   for a in range(len(self.alphabet)) for b in range(len(self.alphabet)))
        side = tuple(a != self.labels[0] for a in self.labels)
        if not any(side):
            side = (False,)+(True,)*(self.n-1)
        costs = [self.literal(side, p) for p in PATHS]
        best = min(costs)
        return best, side, [p for p, c in zip(PATHS, costs) if c == best]

    def count_vectors(self):
        """Find an optimal proper split by enumerating residue counts."""
        assert all(w == 1 for w in self.weights), 'Count vectors require unweighted SP'
        q = len(self.alphabet)
        counts = [self.codes.count(a) for a in range(q)]
        best_gain, best_x, visited = None, None, 0
        for x in product(*(range(n+1) for n in counts)):
            if sum(x) in (0, self.n):
                continue
            gain = sum((self.cost[a][a]-2*self.gap)*x[a]*(counts[a]-x[a]) for a in range(q))
            gain += sum((self.cost[a][b]-2*self.gap)*
                        (x[a]*(counts[b]-x[b])+(counts[a]-x[a])*x[b])
                        for a,b in combinations(range(q),2))
            visited += 1
            if best_gain is None or gain > best_gain:
                best_gain,best_x=gain,x
        seen=[0]*q
        side=[]
        for a in self.codes:
            side.append(seen[a] < best_x[a]); seen[a] += 1
        side=tuple(side)
        assert self.gain(side) == best_gain
        costs=[self.literal(side,p) for p in PATHS]
        best=min(costs)
        return best,side,[p for p,c in zip(PATHS,costs) if c==best],visited


def lift_graph(n, edges):
    """Three-colour subdivision, with exactly one SP weight on each path edge."""
    edges = tuple(edges)
    labels = ['A']*n+sum((['B', 'C'] for _ in edges), [])
    lifted = []
    for e, (u, v) in enumerate(edges):
        b, c = n+2*e, n+2*e+1
        lifted += [(u, b), (b, c), (c, v)]
    pairs = {tuple(sorted(p)) for p in lifted}
    assert len(pairs) == len(lifted) and all(a != b for a, b in pairs)
    weights = [int((i, j) in pairs) for i, j in combinations(range(len(labels)), 2)]
    return Instance(labels, 'ABC', [[0,3,3],[3,0,3],[3,3,0]], 1, weights), lifted


def guarded_literal(inst, side, path):
    """Actual row strings (data letter, guard), no adjacent opposite gaps."""
    assert len(side) == inst.n and len(inst.alphabet) <= 3 and path in GUARD_PATHS
    i=j=0
    columns=[]
    for move in path:
        col=[]
        for a,s in zip(inst.codes,side):
            consumed=(move in ('H','D')) if s else (move in ('V','D'))
            position=i if s else j
            col.append((a if position==0 else 3) if consumed else None)
        columns.append(col)
        i+=move in ('H','D');j+=move in ('V','D')
    assert (i,j)==(2,2)
    total=Q(0)
    for (a,b),w in zip(inst.pairs,inst.weights):
        for col in columns:
            x,y=col[a],col[b]
            if x is None and y is None:
                cost=0
            elif x is None or y is None:
                cost=1
            else:
                cost=0 if x==y else (3 if 3 in (x,y) else 6)
            total+=w*cost
    return total


def guarded_exhaustive(inst):
    best,winners=None,[]
    for side in inst.splits():
        costs=[guarded_literal(inst,side,p) for p in GUARD_PATHS]
        value=min(costs)
        paths=[p for p,c in zip(GUARD_PATHS,costs) if c==value]
        if best is None or value<best:
            best,winners=value,[(side,paths)]
        elif value==best:
            winners.append((side,paths))
    return best,winners


def unweighted_guarded_literal(inst,side,path):
    """Growing data alphabet plus a distinct common guard; true gap cost is1."""
    assert len(side) == inst.n and all(w==1 for w in inst.weights) and path in GUARD_PATHS
    i=j=0;columns=[]
    for move in path:
        col=[]
        for a,s in zip(inst.codes,side):
            consumed=(move in ('H','D')) if s else (move in ('V','D'))
            position=i if s else j
            col.append((('d',a) if position==0 else ('g',0)) if consumed else None)
        columns.append(col)
        i+=move in ('H','D');j+=move in ('V','D')
    assert (i,j)==(2,2)
    total=Q(0)
    for a,b in inst.pairs:
        for col in columns:
            x,y=col[a],col[b]
            if x is None and y is None: cost=0
            elif x is None or y is None: cost=1
            elif x[0]==y[0]=='g': cost=0
            elif x[0]=='g' or y[0]=='g': cost=3
            else: cost=inst.cost[x[1]][y[1]]
            total+=cost
    return total


def unweighted_guarded_exhaustive(inst):
    best,winners=None,[]
    for side in inst.splits():
        costs=[unweighted_guarded_literal(inst,side,p) for p in GUARD_PATHS]
        val=min(costs);paths=[p for p,c in zip(GUARD_PATHS,costs) if c==val]
        if best is None or val<best: best,winners=val,[(side,paths)]
        elif val==best: winners.append((side,paths))
    return best,winners


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('input', nargs='?', help='JSON instance, or default triangle reduction')
    method = parser.add_mutually_exclusive_group()
    method.add_argument('--binary', action='store_true', help='Use the proved fixed-cost binary algorithm')
    method.add_argument('--counts', action='store_true', help='Enumerate residue counts for unweighted SP')
    method.add_argument('--guarded', action='store_true', help='Append common guard; use fixed4-letter costs and forbid HV/VH adjacency')
    method.add_argument('--unweighted-guard', action='store_true', help='Growing data alphabet/input matrix; append guard at distance3, gap1')
    args = parser.parse_args()
    if not args.input and (args.binary or args.counts):
        parser.error('--binary and --counts require a JSON input instance')
    if args.input:
        with open(args.input, encoding='utf-8') as source:
            data = json.load(source)
        inst = Instance(data['labels'], data['alphabet'], data['substitution'], data['gap'], data.get('pair_weights'))
    elif args.unweighted_guard:
        inst=Instance(range(3),range(3),[[0,6,6],[6,0,6],[6,6,0]],1)
    else:
        inst, _ = lift_graph(3, [(0,1),(1,2),(0,2)])
    initial=inst.baseline()
    if args.unweighted_guard:
        value,winners=unweighted_guarded_exhaustive(inst)
        initial=unweighted_guarded_literal(inst,winners[0][0],'DD')
        out={'method':'unweighted guarded search','best_cost':str(value),
             'best_split_count':len(winners),'representative_split':winners[0][0],
             'representative_optimal_profile_paths':winners[0][1]}
    elif args.guarded:
        value,winners=guarded_exhaustive(inst)
        initial=guarded_literal(inst,winners[0][0],'DD')
        out={'method':'guarded profile split search','best_cost':str(value),
             'best_split_count':len(winners),'representative_split':winners[0][0],
             'representative_optimal_profile_paths':winners[0][1]}
    elif args.counts:
        value,side,paths,visited=inst.count_vectors()
        out={'method':'unweighted count-vector search','best_cost':str(value),'split':side,
             'optimal_profile_paths':paths,'proper_count_vectors':visited}
    elif args.binary:
        value, side, paths = inst.binary_fixed_cost()
        out = {'method':'binary symbol split','best_cost':str(value),'split':side,'optimal_profile_paths':paths}
    else:
        value, winners = inst.exhaustive()
        out = {'method':'exhaustive split search','best_cost':str(value),
               'best_split_count':len(winners),'representative_split':winners[0][0],
               'representative_optimal_profile_paths':winners[0][1]}
    out.update({'rows':inst.n,'initial_cost':str(initial),'improvement':str(initial-value)})
    print(json.dumps(out, indent=2))


if __name__ == '__main__':
    main()
