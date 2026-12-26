"""Classify rational degree weights on a finite arity set and build a witness."""
from fractions import Fraction
from math import gcd
import argparse
import json


def classify(weights):
    """Map permitted outdegrees >=2 to f(k). A failure gives two pure combs."""
    if any(d < 2 or value < 0 for d, value in weights.items()):
        raise ValueError("internal degrees must be at least two and weights nonnegative")
    degrees = iter(weights)
    p = next(degrees, None)
    if p is None:
        return {"local": True, "slope": None}
    slope = Fraction(weights[p], p - 1)
    for q in degrees:
        if Fraction(weights[q], q-1) != slope:
            g = gcd(p-1, q-1)
            i, j = (q-1)//g, (p-1)//g
            return {"local": False, "comb_degrees": [p,q], "internal_counts": [i,j],
                    "leaves_each": 1+i*(p-1), "test_root_degree": p,
                    "change_in_subtree_size": str(j*weights[q]-i*weights[p])}
    return {"local": True, "slope": str(slope)}


def evaluate(tree, weight, dissimilarity):
    """Return leaf count, f-size and index for a tree (empty tuple is a leaf)."""
    if not tree:
        return 1, weight(0), Fraction(0)
    if len(tree) < 2:
        raise ValueError("unary vertices are excluded")
    children = [evaluate(child, weight, dissimilarity) for child in tree]
    return (sum(n for n,_,_ in children), weight(len(tree))+sum(s for _,s,_ in children),
            sum(v for _,_,v in children)+dissimilarity([s for _,s,_ in children]))


def comb(degree, internal):
    tree = ()
    for _ in range(internal):
        tree = (tree,) + ((),)*(degree-1)
    return tree


def mad(x):
    median = sorted(x)[len(x)//2]
    return Fraction(sum(abs(y-median) for y in x),len(x))


def variance(x):
    mean = Fraction(sum(x),len(x))
    return sum((y-mean)**2 for y in x)/(len(x)-1)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("weights", help='JSON object, e.g. {"2":"1/2","3":1,"5":3}')
    args = p.parse_args()
    raw = json.loads(args.weights, parse_float=Fraction)
    print(json.dumps(classify({int(k): Fraction(v) for k,v in raw.items()}),indent=2))
