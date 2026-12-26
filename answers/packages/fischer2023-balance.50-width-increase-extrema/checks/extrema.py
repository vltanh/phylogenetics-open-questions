"""Sharp binary threshold and Burnside counts of unlabelled nonunary minimizers."""
from collections import Counter
from fractions import Fraction
from functools import cache
from math import factorial, prod


def threshold(s):
    if s < 1:
        raise ValueError("positive half-increase required")
    return 4*s + (s-1).bit_length() - (s-1).bit_count()


def maximum(n):
    if n < 2:
        raise ValueError("positive-height tree required")
    low, high = 0, n//4+1
    while low+1 < high:
        mid = (low+high)//2
        if threshold(mid) <= n:
            low = mid
        else:
            high = mid
    return max(1,2*low)


@cache
def partitions(n, first=1):
    if n == 0:
        return ((),)
    return tuple((a,*tail) for a in range(first,n+1)
                 for tail in partitions(n-a,a))


@cache
def centralizer(cycles):
    return prod(a**mult*factorial(mult) for a,mult in Counter(cycles).items())


@cache
def transitions(parents, children):
    """Fixed child-to-parent maps, histogrammed by the number of empty parent fibres."""
    states = {(0,)*len(parents):1}
    for b in children:
        after = Counter()
        for loads, count in states.items():
            for j,a in enumerate(parents):
                if b%a == 0:
                    new = list(loads)
                    new[j] += b//a
                    after[tuple(new)] += a*count
        states = after
    result = Counter()
    for loads, count in states.items():
        if 1 not in loads:
            empty = sum(a for a,k in zip(parents,loads) if k == 0)
            result[empty] += count
    return tuple(result.items())


def minimizers(n):
    if n < 2:
        raise ValueError("positive-height tree required")

    @cache
    def layers(parents, vertices, previous_leaves):
        value = Fraction(int(vertices > 1 and previous_leaves + sum(parents) == n))
        upper = min(sum(parents)+1, n-previous_leaves, 2*n-1-vertices)
        for width in range(2,upper+1):
            for children in partitions(width):
                for new_leaves,count in transitions(parents,children):
                    leaves = previous_leaves+new_leaves
                    if leaves+width <= n:
                        value += Fraction(count,centralizer(children)) * layers(
                            children, vertices+width, leaves)
        return value

    result = layers((1,),1,0)
    assert result.denominator == 1
    return result.numerator


if __name__ == '__main__':
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('leaves',type=int)
    args = parser.parse_args()
    print("Maximum on binary shapes:", maximum(args.leaves))
    print("Minimizers among arbitrary nonunary shapes:", minimizers(args.leaves))
