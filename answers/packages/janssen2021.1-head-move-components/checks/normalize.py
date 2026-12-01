"""Constructive two-side normalizer; trace entries are primitive coordinate moves.

Coordinates use top-of-stack first, as in Lean. A fork's children are unordered;
their tuples are sorted when a merge creates a fork. `mirror` has zero graph cost.
"""

def normalize(core):
    _, sides, focus = core
    left, right = [list(reversed(s)) for s in sides]
    trace = []

    def state():
        return ('c', tuple(sorted((tuple(reversed(left)), tuple(reversed(right))))), focus)

    def record(op):
        trace.append((op, state()))

    def swap(which):
        nonlocal focus
        side = left if which == 'L' else right
        side[0], focus = focus, side[0]
        record('swap' + which)

    def merge(which):
        nonlocal focus
        side = left if which == 'L' else right
        assert len(left) + len(right) >= 2
        a = side.pop(0)
        focus = ('t',) + tuple(sorted((a, focus)))
        record('merge' + which)

    def split(which, pendant):
        nonlocal focus
        assert focus[0] == 't' and (left or right)
        a, b = focus[1:]
        assert pendant == a or pendant == b
        focus = b if pendant == a else a
        (left if which == 'L' else right).insert(0, pendant)
        record('split' + which)

    def transfer(which):
        side = left if which == 'L' else right
        pendant = side[0]
        merge(which)
        split('R' if which == 'L' else 'L', pendant)

    if not left:
        left, right = right, left
        record('mirror')
    while right:
        transfer('R')

    def star_swap(i):
        # Exchange the focus with left[i], restoring all other positions.
        for _ in range(i):
            transfer('L')
        swap('L')
        for _ in range(i):
            transfer('R')

    while True:
        if focus[0] == 't':
            split('L', focus[1])
        else:
            j = next((i for i, t in enumerate(left) if t[0] == 't'), None)
            if j is None:
                break
            star_swap(j)

    smallest = min([focus] + left)
    if focus != smallest:
        star_swap(left.index(smallest))
    for i in range(len(left)):
        j = min(range(i, len(left)), key=lambda k: left[k])
        if i != j:
            star_swap(i)
            star_swap(j)
            star_swap(i)
    assert not right and all(t[0] == 'l' for t in [focus] + left)
    return state(), trace
