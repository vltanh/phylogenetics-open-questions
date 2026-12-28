"""Construct an exact maximum-score reduced network with a given level cap.

optimize(taxa, level, observations) returns (score, (root, arcs)).
Taxa have ids in sorted input-label order. Observations are (a,b,c,w), denoting ab|c.
"""
from functools import cache
from itertools import combinations
from generators import generators
from graphs import materialize
from weights import Weights


def subsets(mask):
    while_mask = mask
    while while_mask:
        yield while_mask
        while_mask = (while_mask-1) & mask


def sequence(link):
    result = []
    while link is not None:
        child,link = link
        result.append(child)
    return tuple(result)


def optimize(taxa, level, observations):
    weights = Weights(taxa,observations)
    if not isinstance(level,int) or level < 0:
        raise ValueError("expected a nonnegative integer cap")
    rect,pair = weights.rectangle,weights.pair
    names = weights.names
    reduced_generators = [g for r in range(2,level+1) for g in generators(r)]
    gall = generators(1)[0] if level else None

    @cache
    def gall_side(bottom,visible,at_least_two=False):
        if not visible:
            return (0,None) if not at_least_two else None
        best = None
        for group in subsets(visible):
            tail = visible^group
            if at_least_two and not tail:
                continue
            child,encoding = network(group)
            rest,link = gall_side(bottom,tail)
            score = (child + rest + rect(group,group,tail|bottom) + rect(tail,tail,group)
                     + pair(group,tail,bottom) + pair(tail,bottom,group))
            if best is None or score>best[0]:
                best = (score,(encoding,link))
        return best

    def root_galls(s):
        for bottom in subsets(s):
            other = s^bottom
            if not other:
                continue
            low = other & -other
            bot,child = network(bottom)
            for left in subsets(other):
                if not (left & low):
                    continue
                right = other^left
                first = gall_side(bottom,left,not right)
                if first is None:
                    continue
                second = gall_side(bottom,right)
                score = (bot + first[0] + second[0] + rect(bottom,bottom,other)
                         + rect(left,left,right) + rect(right,right,left)
                         + pair(bottom,left,right) + pair(bottom,right,left))
                yield score,("gall",gall,(first[1],second[1],(child,None)))

    @cache
    def local_masks(g,ports):
        if len(set(ports))==3:
            return (g.outgroups(tuple((t,0) for t in ports)),)
        odd = next(i for i,t in enumerate(ports) if ports.count(t)==1)
        repeated = ports[(odd+1)%3]
        modes = {frozenset((odd,))}
        if repeated<len(g.arcs):
            for later in ((odd+1)%3,(odd+2)%3):
                modes.add(g.outgroups(tuple((t,int(i==later)) for i,t in enumerate(ports))))
        return tuple(modes)

    @cache
    def regret(g,triple,ports):
        if ports[0]==ports[1]==ports[2]:
            return 0
        vals = [weights.cells.get((*sorted((triple[(i+1)%3],triple[(i+2)%3])),x),0)
                for i,x in enumerate(triple)]
        free = sum(x for x in vals if x>0) or max(vals)
        return free - max(sum(vals[i] for i in mode) for mode in local_masks(g,ports))

    def root_blobs(s,g,cutoff):
        """Each arc side has an ordered sequence. Every sink side has one child."""
        groups = [0]*g.ports
        placed = []
        def allocation(remaining,loss):
            if weights.upper[s]-loss<=cutoff():
                return
            if not remaining:
                yield tuple(groups)
                return
            if sum(x==0 for x in groups[len(g.arcs):])>remaining.bit_count():
                return
            b = remaining & -remaining
            z = b.bit_length()-1
            for i in range(g.ports):
                extra = sum(regret(g,(x,y,z),(tx,ty,i))
                            for (x,tx),(y,ty) in combinations(placed,2))
                placed.append((z,i))
                groups[i] ^= b
                yield from allocation(remaining^b,loss+extra)
                groups[i] ^= b
                placed.pop()
        for part in allocation(s,0):
            arcs = len(g.arcs)
            if any(not x for x in part[arcs:]) or any(sum(not part[t] for t in e)>1 for e in g.parallel):
                continue
            used = [t for t,x in enumerate(part) if x]
            if len(used)<2:
                continue
            if any(tuple(part[action[t]] for t in range(g.ports))<part for action in g.actions):
                continue
            distinct = 0
            for ids in combinations(used,3):
                for i in g.outgroups(tuple((t,0) for t in ids)):
                    o,a,b = (part[ids[(i+j)%3]] for j in range(3))
                    distinct += pair(a,b,o)

            # Key the maximum by the number of exits, capped at three.
            total = {0:(distinct,())}
            for t,visible in enumerate(part):
                if not visible:
                    total = {c:(v,paths+(None,)) for c,(v,paths) in total.items()}
                    continue
                if t>=arcs:
                    value,encoding = network(visible)
                    possibilities = {1:(value,(encoding,None))}
                else:
                    outside = s^visible
                    permit = [0,0,0]
                    for u in used:
                        if u!=t:
                            for i in g.outgroups(((t,0),(t,1),(u,0))):
                                permit[i] |= part[u]
                    @cache
                    def side(v):
                        if not v:
                            return {0:(0,None)}
                        result = {}
                        for group in subsets(v):
                            tail = v^group
                            child,encoding = network(group)
                            score = (child + rect(group,group,tail|outside) + rect(tail,tail,group)
                                     + pair(tail,permit[0],group) + pair(group,permit[1],tail)
                                     + pair(group,tail,permit[2]))
                            for count,(rest,link) in side(tail).items():
                                c = min(3,count+1)
                                if c not in result or score+rest > result[c][0]:
                                    result[c] = (score+rest,(encoding,link))
                        return result
                    possibilities = side(visible)
                    side.cache_clear()
                # A sink has a single pendant subproblem. Two leaves in it and an
                # outside leaf always resolve toward the two in the pendant child.
                sink_cross = rect(visible,visible,s^visible) if t>=arcs else 0
                combined = {}
                for c,(base,paths) in total.items():
                    for e,(value,path) in possibilities.items():
                        exits = min(3,c+e)
                        score = base+value+sink_cross
                        if exits not in combined or score>combined[exits][0]:
                            combined[exits] = (score,paths+(path,))
                total = combined
            if 3 in total:
                score,paths = total[3]
                yield score,("blob",g,paths)

    @cache
    def network(s):
        if s & (s-1) == 0:
            return 0,("leaf",names[s.bit_length()-1])
        best = None
        for left in subsets(s):
            right = s^left
            if not right or not left & (s & -s):
                continue
            a,first = network(left)
            b,second = network(right)
            score = a+b+rect(left,left,right)+rect(right,right,left)
            if best is None or score>best[0]:
                best = (score,("fork",first,second))
                if score == weights.upper[s]:
                    return best
        if level and s.bit_count()>=3:
            for score,candidate in root_galls(s):
                if score>best[0]:
                    best = (score,candidate)
                    if score == weights.upper[s]:
                        return best
            for g in reduced_generators:
                for score,candidate in root_blobs(s,g,lambda: best[0]):
                    if score>best[0]:
                        best = (score,candidate)
                        if score == weights.upper[s]:
                            return best
        return best

    def expand(encoding):
        if encoding[0]=="leaf":
            return encoding
        if encoding[0]=="fork":
            return ("fork",expand(encoding[1]),expand(encoding[2]))
        _,g,paths = encoding
        return ("blob",g,tuple(tuple(expand(child) for child in sequence(path)) for path in paths))

    value,best = network((1<<len(names))-1)
    return value,materialize(expand(best),names)
