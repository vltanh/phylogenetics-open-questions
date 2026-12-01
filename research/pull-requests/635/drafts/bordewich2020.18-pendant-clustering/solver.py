"""Pendant global/local clustering for two rooted binary integer-labelled Newick trees."""
import argparse
import itertools
import json
import re
from pathlib import Path


def parse(line):
    """Read the unweighted PACE Newick dialect, checking binary arity and labels."""
    line = ''.join(line.split())
    tokens = re.findall(r'[0-9]+|[(),;]', line)
    if ''.join(tokens) != line or not tokens or tokens[-1] != ';':
        raise ValueError('expected unweighted integer-labelled Newick ending in a semicolon')
    frames = [[]]
    need_child = True
    for token in tokens[:-1]:
        if token == '(' and need_child:
            frames.append([])
        elif token.isdigit() and need_child:
            if int(token) < 1:
                raise ValueError('leaf labels must be positive')
            frames[-1].append(int(token))
            need_child = False
        elif token == ',' and not need_child and len(frames) > 1 and len(frames[-1]) == 1:
            need_child = True
        elif token == ')' and not need_child and len(frames) > 1 and len(frames[-1]) == 2:
            node = tuple(frames.pop())
            frames[-1].append(node)
        else:
            raise ValueError('malformed rooted binary Newick')
    if len(frames) != 1 or len(frames[0]) != 1 or need_child:
        raise ValueError('incomplete Newick')
    return frames[0][0]


class Tree:
    """Postorder vertex indices, subtree sizes, XOR signatures, and binary-lifting LCAs."""
    def __init__(self, expr):
        self.expr = expr
        self.exprs = []
        self.child, self.label, self.size, self.xor = [], [], [], []
        self.leaf = {}
        stack, built = [(expr, False)], []
        while stack:
            x, ready = stack.pop()
            if isinstance(x, int):
                if x in self.leaf:
                    raise ValueError('duplicate taxon')
                self.leaf[x] = len(self.child)
                self.child.append(None)
                self.label.append(x)
                self.size.append(1)
                self.xor.append(x)
            elif ready:
                right, left = built.pop(), built.pop()
                self.child.append((left, right))
                self.label.append(None)
                self.size.append(self.size[left] + self.size[right])
                self.xor.append(self.xor[left] ^ self.xor[right])
            else:
                stack.extend([(x, True), (x[1], False), (x[0], False)])
                continue
            self.exprs.append(x)
            built.append(len(self.child)-1)
        self.root, = built
        parent = list(range(len(self.child)))
        self.depth = [0] * len(parent)
        for i in reversed(range(len(parent))):
            for v in self.child[i] or ():
                parent[v] = i
                self.depth[v] = self.depth[i]+1
        self.up = [parent]
        while 1 << len(self.up) <= max(self.depth):
            last = self.up[-1]
            self.up.append([last[v] for v in last])

    def lca(self, a, b):
        if self.depth[a] < self.depth[b]:
            a, b = b, a
        delta = self.depth[a] - self.depth[b]
        while delta:
            i = delta.bit_length()-1
            a = self.up[i][a]
            delta ^= 1 << i
        if a == b:
            return a
        for row in reversed(self.up):
            if row[a] != row[b]:
                a, b = row[a], row[b]
        return self.up[0][a]

    def restricted(self, deleted):
        out = []
        for i, pair in enumerate(self.child):
            if pair is None:
                result = None if self.label[i] in deleted else self.label[i]
            else:
                a, b = (out[v] for v in pair)
                result = (a,b) if a is not None and b is not None else a if b is None else b
            out.append(result)
        return out[-1]


def projected(first, second):
    """Least containing second-tree clade for each first-tree clade."""
    out = []
    for v, pair in enumerate(first.child):
        out.append(second.leaf[first.label[v]] if pair is None
                   else second.lca(out[pair[0]], out[pair[1]]))
    return out


def sensitivity(first, second):
    """Count all nontrivial common clades before and after each single deletion."""
    maps = [projected(first,second),projected(second,first)]
    shared = [[a.size[i] == b.size[v] for i,v in enumerate(mapping)]
              for a,b,mapping in [(first,second,maps[0]),(second,first,maps[1])]]
    initial = sum(same and first.size[i] >= 2 for i,same in enumerate(shared[0]))
    counts = dict.fromkeys(first.leaf,initial)
    for i,same in enumerate(shared[0]):
        if not same or first.size[i] < 2:
            continue
        if first.size[i] == 2:
            for v in first.child[i]:
                counts[first.label[v]] -= 1
        parent = first.up[0][i]
        if shared[0][parent] and first.size[parent] == first.size[i]+1:
            counts[first.xor[parent] ^ first.xor[i]] -= 1
    for side,(a,b) in enumerate([(first,second),(second,first)]):
        for i,v in enumerate(maps[side]):
            if (a.size[i] >= 2 and not shared[side][i] and not shared[1-side][v]
                    and b.size[v] == a.size[i]+1):
                counts[a.xor[i] ^ b.xor[v]] += 1
    return initial, counts


def pack(first, second, stop_first=False):
    """Maximum number of conflicting triple hulls vertex-disjoint in first."""
    state, triples, selected = [], [], []
    for i, pair in enumerate(first.child):
        if pair is None:
            x = first.label[i]
            state.append((second.leaf[x], x, x))
            continue
        a,b = (state[v] for v in pair)
        if a is None or b is None:
            state.append(a if b is None else b)
            continue
        ancestor = second.lca(a[0], b[0])
        if ancestor not in (a[0],b[0]):
            state.append((ancestor, a[1], b[1]))
            continue
        if ancestor == b[0]:
            a,b = b,a
        triples.append((a[1], a[2], b[1]))
        selected.append(i)
        if stop_first:
            break
        state.append(None)
    return triples, selected


def quotients(first, second):
    destinations = projected(first,second)
    common = {i:v for i,v in enumerate(destinations)
              if first.child[i] is not None and first.size[i] == second.size[v]}
    if not common:
        return []
    def split(tree, ids):
        pieces, exposed = {}, []
        for i,pair in enumerate(tree.child):
            if pair is None:
                expr = tree.label[i]
            else:
                expr = tuple(exposed[v] for v in pair)
            if i in ids:
                pieces[ids[i]] = expr
                expr = -(1+ids[i])
            exposed.append(expr)
        return pieces
    left = split(first, {i:i for i in common})
    right = split(second,{v:i for i,v in common.items()})
    return [(i,left[i],right[i]) for i in common]


def weighted_mast(first, second, budget):
    """Keep all protected leaves, maximize retained ordinary leaves, and trace a witness."""
    reward = len(first.leaf)+1
    rows, moves = [], []
    for u, left in enumerate(first.child):
        row, trace = [], bytearray()
        for v, right in enumerate(second.child):
            options = [(0,0)]
            if left:
                a,b = left
                options.extend([(rows[a][v],1),(rows[b][v],2)])
            if right:
                c,d = right
                options.extend([(row[c],3),(row[d],4)])
            if left and right:
                options.extend([(rows[a][c]+rows[b][d],5),(rows[a][d]+rows[b][c],6)])
            if not left and not right and first.label[u] == second.label[v]:
                options.append((reward if first.label[u] < 0 else 1,7))
            value,move = max(options)
            row.append(value)
            trace.append(move)
        rows.append(row)
        moves.append(trace)
    markers = sum(x < 0 for x in first.leaf)
    if rows[-1][-1] < markers*reward + max(0,len(first.leaf)-markers-budget):
        return None
    retained = set()
    pending = [(first.root,second.root)]
    while pending:
        u,v = pending.pop()
        move = moves[u][v]
        if move == 7:
            retained.add(first.label[u])
        elif move in (1,2):
            pending.append((first.child[u][move-1],v))
        elif move in (3,4):
            pending.append((u,second.child[v][move-3]))
        elif move in (5,6):
            a,b = first.child[u]
            c,d = second.child[v]
            pending.extend([(a,c),(b,d)] if move == 5 else [(a,d),(b,c)])
    return tuple(sorted(first.leaf.keys()-retained))


def local_min(first, second, budget):
    bad, _ = pack(first,second,stop_first=True)
    if not bad:
        return ()
    if budget >= 3:
        return weighted_mast(first,second,budget)
    if budget == 0:
        return None
    best = None
    for x in bad[0]:
        if x < 0:
            continue
        left = Tree(first.restricted({x}))
        right = Tree(second.restricted({x}))
        answer = local_min(left,right,budget-1)
        if answer is not None:
            candidate = tuple(sorted((x,*answer)))
            if best is None or (len(candidate),candidate) < (len(best),best):
                best = candidate
                if len(best) == 1:
                    break
    return best


def solve(first, second, g=1, local=1, exact=False, pool=None):
    if first.leaf.keys() != second.leaf.keys():
        raise ValueError('trees have different taxon sets')
    if g < 0 or local < 0:
        raise ValueError('budgets must be nonnegative')
    bounds = [pack(first,second)[0],pack(second,first)[0]]
    side = int(len(bounds[1]) > len(bounds[0]))
    bound = len(bounds[side])
    initial, scores = sensitivity(first,second)
    available = set(first.leaf if pool is None else pool)
    if not available <= first.leaf.keys():
        raise ValueError('candidate pool has unknown leaves')
    candidates = sorted(available,key=lambda x:(-scores[x],x))
    result = dict(lower_bound=bound, packing_tree=side+1, triples=bounds[side],
                  tested=0, capacity_exclusions=0, witness=None, unrestricted_optimal=False)
    for count in range(g if exact else 0, min(g,len(candidates),len(first.leaf)-1)+1):
        for chosen in itertools.combinations(candidates,count):
            result['tested'] += 1
            pieces_after = initial if count == 0 else scores[chosen[0]] if count == 1 else None
            if pieces_after is not None and bound > count + local*pieces_after:
                result['capacity_exclusions'] += 1
                continue
            deleted = set(chosen)
            a,b = (Tree(tree.restricted(deleted)) if deleted else tree for tree in (first,second))
            by_cluster, total = [], count
            for index,left,right in quotients(a,b):
                cuts = local_min(Tree(left),Tree(right),local)
                if cuts is None:
                    break
                total += len(cuts)
                if cuts:
                    by_cluster.append(dict(cluster=index, cuts=cuts))
            else:
                previous = result['witness']
                if previous is None or total < previous['cuts']:
                    result['witness'] = dict(global_cuts=chosen, local_cuts=by_cluster, cuts=total)
                if total == bound:
                    result['unrestricted_optimal'] = True
                    return result
    return result


def matched_capacities(first,second):
    """Number of nontrivial common clades left across both pieces for each matched edge."""
    pairs=quotients(first,second)
    initial=len(pairs)
    counts={}
    for _,a,b in pairs:
        _,after=sensitivity(Tree(a),Tree(b))
        for label,value in after.items():
            vertex=first.leaf[label] if label>0 else -label-1
            counts[vertex]=initial-1+value
    return initial,counts


def solve_edge(first,second,local=1,exact=False):
    """Try every singly matched global edge, including shared internal clades."""
    if first.leaf.keys()!=second.leaf.keys() or local<0:
        raise ValueError('expected equal taxon sets and a nonnegative local budget')
    packed=[pack(first,second)[0],pack(second,first)[0]]
    side=int(len(packed[1])>len(packed[0]))
    bound=len(packed[side])
    initial,counts=matched_capacities(first,second)
    mapping=projected(first,second)
    choices=sorted(counts,key=lambda v:(-counts[v],v))
    if not exact:
        choices.insert(0,None)
    result=dict(lower_bound=bound,packing_tree=side+1,triples=packed[side],tested=0,
                capacity_exclusions=0,witness=None,unrestricted_optimal=False)
    for v in choices:
        result['tested']+=1
        count=int(v is not None)
        if bound>count+local*(initial if v is None else counts[v]):
            result['capacity_exclusions']+=1
            continue
        clade=()
        components=[('outside',first,second)]
        if v is not None:
            a,b=Tree(first.exprs[v]),Tree(second.exprs[mapping[v]])
            clade=tuple(sorted(a.leaf))
            removed=set(clade)
            components=[('outside',Tree(first.restricted(removed)),Tree(second.restricted(removed)))]
            if len(clade)>1:
                components.append(('inside',a,b))
        local_cuts=[]
        total=count
        for region,a,b in components:
            for index,left,right in quotients(a,b):
                cuts=local_min(Tree(left),Tree(right),local)
                if cuts is None:
                    break
                total+=len(cuts)
                if cuts:
                    local_cuts.append(dict(component=region,cluster=index,cuts=cuts))
            else:
                continue
            break
        else:
            old=result['witness']
            if old is None or total<old['cuts']:
                result['witness']=dict(global_clade=clade,local_cuts=local_cuts,cuts=total)
            if total==bound:
                result['unrestricted_optimal']=True
                return result
    return result


def read_instance(lines):
    expressions = [parse(line.strip()) for line in lines if line.strip() and not line.lstrip().startswith('#')]
    if len(expressions) != 2:
        raise ValueError('expected exactly two trees')
    return tuple(map(Tree,expressions))


if __name__ == '__main__':
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('file',type=Path)
    cli.add_argument('-g',type=int,default=1,help='maximum number of global pendant cuts')
    cli.add_argument('-l',type=int,default=1,help='maximum number of local pendant cuts per quotient')
    cli.add_argument('--exact-g',action='store_true')
    cli.add_argument('--pool',type=int,nargs='*',help='candidate global taxa (default all)')
    cli.add_argument('--shared-edge',action='store_true',help='try every singly matched edge, including internal edges (-g 1)')
    opt = cli.parse_args()
    with opt.file.open() as source:
        trees = read_instance(source)
    if opt.shared_edge and (opt.g != 1 or opt.pool is not None):
        cli.error('--shared-edge requires -g 1 and the full candidate set')
    answer = solve_edge(*trees,opt.l,opt.exact_g) if opt.shared_edge else solve(*trees,opt.g,opt.l,opt.exact_g,opt.pool)
    print(json.dumps(answer,separators=(',',':')))
