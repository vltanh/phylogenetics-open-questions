"""Exact small-instance evaluation of the minimum-information local network rule."""
from itertools import combinations,product
from compatibility import pair,pair_ok,forbidden
from reconstruct import reconstruct
from local import parse
import argparse
import json


def enumerate_systems(n):
    X=range(n)
    base=frozenset([pair(X),*(pair([x]) for x in X)])
    features=[]
    for slots in product(range(3),repeat=n):
        a=pair([x for x,t in enumerate(slots) if t==1],[x for x,t in enumerate(slots) if t==2])
        if a[0] and a not in base:
            features.append(a)
    # Put companions before all dependent features; each closed system is now generated once.
    features.sort(key=lambda a:(len(a[1]),tuple(sorted(a[0])),tuple(sorted(a[1]))))
    def generate(chosen,allowed):
        yield base|chosen
        for i,p in enumerate(allowed):
            if p[1] and pair(p[1]) not in base|chosen:
                continue
            rest=[q for q in allowed[i+1:] if pair_ok(p,q) and
                  not any(forbidden(a,p,q) or forbidden(a,q,p) or forbidden(p,q,a) for a in chosen)]
            yield from generate(chosen|{p},rest)
    return generate(frozenset(),features)


def make(system,n):
    def bits(s):
        return ''.join('1' if x in s else '0' for x in range(n))
    net=reconstruct([(bits(s),bits(h)) for s,h in system])
    return parse(net.__dict__)



def cells(net,keys):
    return tuple(None if (t:=net.restrict(k)).is_star() else t.signature() for k in keys)


def reticulations(net):
    parents,_=net.maps()
    return sum(len(p)==2 for p in parents.values())


def index(candidates,keys):
    return [(net,reticulations(net),cells(net,keys)) for net in candidates]


def minimize(profile,indexed,keys,hard_stars=False):
    """Yield every optimal representative in an exhaustive candidate index."""
    inputs=[cells(net,keys) for net in profile]
    cap=min(map(reticulations,profile))
    same={i:v for i,v in enumerate(inputs[0]) if all(row[i]==v for row in inputs)}
    required={i:v for i,v in same.items() if hard_stars or v is not None}
    best=None
    answers=[]
    for net,rank,sig in indexed:
        if rank>cap or any(sig[i]!=v for i,v in required.items()):
            continue
        loss=sum(v is not None and i not in same for i,v in enumerate(sig))
        loss+=sum(sig[i] is not None for i,v in same.items() if v is None)
        if best is None or loss<best:
            best=loss
            answers=[]
        if loss==best:
            answers.append(net)
    if best is None:
        raise ValueError('candidate index omits all feasible inputs')
    return best,answers


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('file',help='JSON list of compressed networks on at least three taxa')
    p.add_argument('--hard-stars',action='store_true')
    args=p.parse_args()
    with open(args.file) as stream:
        profile=list(map(parse,json.load(stream)))
    n=len(profile[0].leaves)
    if n<3:
        raise ValueError('use the explicit one- and two-taxon rule in local.py')
    keys=list(combinations(range(n),3))
    candidates=(make(s,n) for s in enumerate_systems(n))
    best,out=minimize(profile,index(candidates,keys),keys,args.hard_stars)
    print(json.dumps({'extra':best,'networks':[t.compress().data() for t in out]}))
