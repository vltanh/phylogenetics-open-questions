"""Count, unrank, list and sample contraction-minimal unrooted soft-display parents."""
import argparse
import json
import sys
from bisect import bisect_right
from itertools import combinations, permutations, product
from secrets import randbelow


def profile(trees):
    """Extract taxa and canonically ordered distinct nontrivial partial splits."""
    taxa, splits = set(), set()
    for tree in trees:
        seen, edges = set(), []

        def visit(node, top=False):
            if isinstance(node, str):
                if node in seen:
                    raise ValueError("duplicate taxon in one source")
                seen.add(node)
                return {node}
            if not isinstance(node, list) or len(node) < 2:
                raise ValueError("an internal node needs at least two branches")
            parts = [visit(child) for child in node]
            if top and len(parts) == 2 and len(seen) > 2:
                raise ValueError("outer vertex must have degree three or more")
            edges.extend(parts)
            return set.union(*parts)

        scope = visit(tree, True)
        taxa |= scope
        for left in edges:
            right = scope - left
            if min(len(left), len(right)) >= 2:
                pair = sorted([tuple(sorted(left)), tuple(sorted(right))])
                splits.add(tuple(pair))
    if not taxa:
        raise ValueError("empty taxon union")
    return sorted(taxa), sorted(splits)


def skeletons(s):
    """Label a non-root vertex by its incoming edge's least private split."""
    for k in range(1, s+1):
        for J in combinations(range(1, s+1), k):
            V = (0, *J)
            for choices in product(*[tuple(v for v in V if v != j) for j in J]):
                pred = dict(zip(J, choices))
                for j in J:
                    v = j
                    for _ in range(k):
                        if v == 0:
                            break
                        v = pred[v]
                    if v != 0:
                        break
                else:
                    yield V, pred


def first_steps(V, pred):
    """First vertex after u on the path to v; diagonal entries are u."""
    neighbors = {v: [] for v in V}
    for v, w in pred.items():
        neighbors[v].append(w)
        neighbors[w].append(v)
    direction = {}
    for u in V:
        direction[u, u] = u
        for w in neighbors[u]:
            stack = [(w, u)]
            while stack:
                t, prev = stack.pop()
                direction[u,t] = w
                stack.extend((z,t) for z in neighbors[t] if z != prev)
    return direction


def ends_for(j, V, pred):
    if j in pred:
        return [(j, pred[j]), (pred[j], j)]
    alternatives = []
    for u,v in permutations(V, 2):
        owner = u if pred.get(u) == v else v if pred.get(v) == u else None
        if owner is None or owner < j:
            alternatives.append((u,v))
    return alternatives


EMPTY, DONE = -1, -2


def augment(state, effects):
    ans = list(state)
    for side, direction in effects:
        old = ans[side]
        if old == EMPTY:
            ans[side] = direction
        elif old != direction:
            ans[side] = DONE
    return tuple(ans)


class Frame:
    """Store completion counts in a layered deterministic assignment graph."""
    def __init__(self, taxa, splits, V, pred, direction, ends):
        self.taxa, self.pred = taxa, pred
        self.initial = (EMPTY,) * (2 * len(splits))
        terminal = (DONE,) * len(self.initial)
        self.options = []
        self.count = 0
        for i, taxon in enumerate(taxa):
            row = []
            for loc in ((0,) if i == 0 else V):
                effects = []
                allowed = True
                for j, ((left,right),(u,v)) in enumerate(zip(splits,ends)):
                    if taxon in left:
                        side, tip, far = 2*j, u, v
                    elif taxon in right:
                        side, tip, far = 2*j+1, v, u
                    else:
                        continue
                    d = direction[tip,loc]
                    if d == direction[tip,far]:
                        allowed = False
                        break
                    effects.append((side, DONE if loc == tip else d))
                if allowed:
                    row.append((loc, effects))
            self.options.append(row)
            if not row:
                return
        reached = [{self.initial}]
        for row in self.options:
            reached.append({augment(state,effects)
                            for state in reached[-1] for _,effects in row})
        if terminal not in reached[-1]:
            return
        self.suffix = [{} for _ in reached]
        self.suffix[-1][terminal] = 1
        for i in reversed(range(len(taxa))):
            nxt = self.suffix[i+1]
            for state in reached[i]:
                number = sum(nxt.get(augment(state,e),0) for _,e in self.options[i])
                if number:
                    self.suffix[i][state] = number
        self.count = self.suffix[0][self.initial]

    def unrank(self, rank):
        state, attached = self.initial, {}
        for i, row in enumerate(self.options):
            for loc,effects in row:
                nxt = augment(state,effects)
                count = self.suffix[i+1].get(nxt,0)
                if rank < count:
                    attached[self.taxa[i]] = loc
                    state = nxt
                    break
                rank -= count
        sides = []
        for child in self.pred:
            side = []
            for taxon, loc in attached.items():
                while loc and loc != child:
                    loc = self.pred[loc]
                if loc == child:
                    side.append(taxon)
            sides.append(side)
        return sorted(sides)


class Parents:
    """Output uses split sides away from the first taxon; trivial splits are implicit."""
    def __init__(self, trees):
        self.taxa, split_tuples = profile(trees)
        splits = [(set(a),set(b)) for a,b in split_tuples]
        self.frames, self.prefix, self.count = [], [], 0
        if not splits:
            self.count = 1
            return
        s = len(splits)
        for V,pred in skeletons(s):
            dirs = first_steps(V,pred)
            for ends in product(*(ends_for(j,V,pred) for j in range(1,s+1))):
                group = Frame(self.taxa,splits,V,pred,dirs,ends)
                if group.count:
                    self.count += group.count
                    self.prefix.append(self.count)
                    self.frames.append(group)

    def unrank(self, rank):
        if not 0 <= rank < self.count:
            raise IndexError("rank out of range")
        if not self.frames:
            return []
        i = bisect_right(self.prefix,rank)
        return self.frames[i].unrank(rank - (self.prefix[i-1] if i else 0))


if __name__ == "__main__":
    if hasattr(sys, "set_int_max_str_digits"):
        sys.set_int_max_str_digits(0)  # Exact counts can have many decimal digits.
    parser=argparse.ArgumentParser(description=__doc__)
    modes=parser.add_mutually_exclusive_group()
    modes.add_argument("--rank",type=int)
    modes.add_argument("--sample",action="store_true")
    modes.add_argument("--list",action="store_true")
    args=parser.parse_args()
    trees = json.load(sys.stdin)
    if not isinstance(trees, list):
        parser.error("expected an array of source trees")
    parents = Parents(trees)
    print(json.dumps({"taxa":parents.taxa,"count":parents.count}))
    if args.list:
        for i in range(parents.count):
            print(json.dumps(parents.unrank(i)))
    elif args.rank is not None:
        print(json.dumps(parents.unrank(args.rank)))
    elif args.sample:
        if not parents.count:
            parser.error("no compatible parent to sample")
        print(json.dumps(parents.unrank(randbelow(parents.count))))
