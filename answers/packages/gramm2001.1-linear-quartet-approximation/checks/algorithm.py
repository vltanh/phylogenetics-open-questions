"""Finite polynomial algorithm from the proof. The default exponent is very large."""
from collections import Counter
from itertools import combinations, product
from trees import MARK, comb, edges, expand, loss, outgroup, projected_problem, quartet, trees
from mincut import mincut_tree


def rooted_approx(labels, data, backbone_size=64, repair_limit=None):
    labels = set(labels)
    m = len(labels)
    b = backbone_size
    if b < 2:
        raise ValueError('at least two backbone leaves are required')
    if repair_limit is None:
        repair_limit = 12 * b * b
    weights = Counter({(tuple(sorted(t)),w):1 for t,w in data.items()})
    best = comb(labels)
    best_loss = loss(best,weights)
    if m < 2*b:
        return min(trees(labels), key=lambda t: loss(t,weights))
    for anchor_tuple in combinations(sorted(labels), b):
        anchors = set(anchor_tuple)
        extra = sorted(labels - anchors)
        for backbone in trees(anchors):
            locations = list(edges(backbone))
            placement = {}
            for x in extra:
                preds = {t:data[t] for a,c in combinations(anchor_tuple,2)
                         for t in [tuple(sorted([x,a,c]))]}
                def matches(e):
                    trial = expand(backbone,{e:(MARK,x)})
                    return all(outgroup(trial,t)==v for t,v in preds.items())
                placement[x] = next((e for e in locations if matches(e)),locations[0])
            for r in range(min(len(extra),repair_limit)+1):
                for corrected in combinations(extra,r):
                    alternatives = [tuple(e for e in locations if e!=placement[x]) for x in corrected]
                    for replacement in product(*alternatives):
                        placed = placement | dict(zip(corrected,replacement))
                        counts = Counter(placed.values())
                        if any(k > 4*((m+b-1)//b) for k in counts.values()):
                            continue
                        fixed, localized = projected_problem(backbone,placed,weights)
                        if fixed >= best_loss:
                            continue
                        local = {e:mincut_tree({MARK}|{x for x,l in placed.items() if l==e},w)
                                 for e,w in localized.items()}
                        trial = expand(backbone,local)
                        value = loss(trial,weights)
                        if value < best_loss:
                            best,best_loss=trial,value
    return best


def quartet_approx(labels, data, backbone_size=64, repair_limit=None):
    """Input maps each sorted 4-tuple to either of its two displayed pairs."""
    labels = set(labels)
    if len(labels) < 4:
        return comb(labels)
    def score(tree):
        return sum(set(quartet(tree,t)) not in (set(p),set(t)-set(p)) for t,p in data.items())
    if len(labels)<7:
        a=min(labels)
        return min(((a,t) for t in trees(labels-{a})),key=score)
    best, cost = None, None
    for a in sorted(labels):
        rooted = {}
        for tri in combinations(sorted(labels-{a}),3):
            four = tuple(sorted((*tri,a)))
            side = set(data[four])
            pair = side if a not in side else set(four)-side
            rooted[tri], = set(tri)-pair
        sub = rooted_approx(labels-{a},rooted,backbone_size,repair_limit)
        trial = (a,sub)
        value = score(trial)
        if cost is None or value < cost:
            best,cost=trial,value
    return best
