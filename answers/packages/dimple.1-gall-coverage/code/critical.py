"""Search for a critical pair on rank + 1 labels.

The finite reduction appears in the uniform-order section of the paper.
Complete masks obtained by deleting a label must agree. The generator,
tip labels and a marked occurrence of each parallel pair can be fixed
before enumerating positions of the remaining labels.
"""

from itertools import combinations_with_replacement

from guide import arc_action, canonical, expand, generators, induced, sides


def anchored_positions(g):
    """Use initial labels for tips, followed by one label per parallel pair."""
    tips = tuple(range(sum(not children for children in g)))
    arcs = sides(g)
    words = [() for _ in arcs]
    a = len(tips)
    for j in range(len(arcs)-1):
        if arcs[j] == arcs[j+1]:
            words[j] = (a,)
            a += 1
    return tips, words, a


def insert_last(g, tips, words, side, last):
    """Account for every insertion of the last label on this side."""
    old = words[side]
    for i in range(len(old)+1):
        changed = words.copy()
        changed[side] = old[:i] + (last,) + old[i:]
        yield expand(g, tips, changed)


def _deletion_keys(network, rank):
    labels = set(range(rank+1))
    for missing in range(rank+1):
        yield canonical(*induced(*network, labels - {missing}))


def critical_pair(rank):
    """A simple pair invisible on every proper restriction, if one exists."""
    if rank < 3:
        raise ValueError("critical search takes rank >= 3")
    for g in generators(rank):
        tips, base, a = anchored_positions(g)
        h = rank - a
        action = tuple(arc_action(g))
        if len(action) < 2**h:
            continue
        if h == 0:
            seen = {}
            for j in range(len(base)):
                for net in insert_last(g, tips, base, j, rank):
                    obs = tuple(_deletion_keys(net, rank))
                    if obs in seen and canonical(*seen[obs]) != canonical(*net):
                        return seen[obs], net
                    seen[obs] = net
            continue

        # Every position must move. Otherwise a matching of the other
        # positions also aligns it. Sort ordinary labels along left sides.
        moving = [j for j in range(len(base)) if any(s[j] != j for s in action)]
        for f in combinations_with_replacement(moving, h+1):
            prefix = base.copy()
            for x, j in enumerate(f[:-1], start=a):
                prefix[j] += (x,)
            j = f[-1]
            # Use an alignment on all but the last ordinary label.
            for target in {s[j] for s in action} - {j}:
                good = [s for s in action if s[j] == target]
                if any(all(s[i] == i for i in f[:-1]) for s in good):
                    continue
                if not all(any(all(s[i] == i for n, i in enumerate(f[:-1]) if n != omit)
                               for s in good) for omit in range(h)):
                    continue
                left = prefix.copy()
                left[j] += (rank,)
                net = expand(g, tips, left)
                for other in insert_last(g, tips, prefix, target, rank):
                    if all(x == y for x, y in zip(_deletion_keys(net, rank),
                                                 _deletion_keys(other, rank), strict=True)):
                        assert canonical(*net) != canonical(*other)
                        return net, other
    return None
