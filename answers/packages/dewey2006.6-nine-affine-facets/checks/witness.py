"""Construct actual alignment paths attaining the two gap-run extremes."""

from facets import Instance


def headword(h, d, boundary_h):
    if boundary_h:
        pairs = min(h,d)
        return "DH"*pairs + "H"*(h-pairs) + "D"*(d-pairs)
    if not h:
        return "D"*d
    runs = min(h,d+1)
    return "H" + "DH"*(runs-1) + "H"*(h-runs) + "D"*(d-runs+1)


def max_word(instance, mismatch, diagonals):
    l,r = instance.before,instance.after
    h = instance.length-diagonals
    v = instance.uniform-diagonals
    center = "D" if mismatch else "H"
    remaining = h-int(mismatch == 0)
    candidates = range(max(0,remaining-r),min(l,remaining)+1)
    if mismatch:
        def nruns(left):
            right = remaining-left
            return min(left,l-left+1)+min(right,r-right+1)
    else:
        def nruns(left):
            right = remaining-left
            return min(left,l-left)+min(right,r-right)
    left = max(candidates,key=nruns)
    right = remaining-left
    u = headword(left,l-left,not mismatch)[::-1]+center+headword(right,r-right,not mismatch)
    splitting = [i for i in range(1,len(u)) if u[i-1:i+1]=="HH"]
    occupied = set(splitting)
    slots = splitting + [i for i in range(len(u)+1) if i not in occupied]
    counts = [0]*(len(u)+1)
    for i in slots[:v]:
        counts[i] = 1
    if v > len(slots):
        counts[slots[0]] += v-len(slots)
    return "".join("V"*counts[i]+letter for i,letter in enumerate(u))+"V"*counts[-1]


def min_word(instance, mismatch, diagonals):
    h = instance.length-diagonals
    v = instance.uniform-diagonals
    if not mismatch:
        start = min(instance.before,instance.length-h)
        u = "D"*start+"H"*h+"D"*(instance.length-start-h)
    else:
        l,r = instance.before,instance.after
        if h<=l:
            left=h
        elif h<=r:
            left=0
        else:
            left=l
        right=h-left
        u = "H"*left+"D"*(l-left)+"D"+"D"*(r-right)+"H"*right
    return "V"*v+u


def summarize(instance, path):
    positions = [0,0]
    gaps = diagonals = mismatch = 0
    previous = "D"
    for move in path:
        if move not in ("D","H","V"):
            raise ValueError("unexpected alignment move")
        if move == "D":
            diagonals += 1
            mismatch += positions[0]+1 == instance.marked
        elif move != previous:
            gaps += 1
        positions[0] += move != "V"
        positions[1] += move != "H"
        previous = move
    if positions != [instance.length,instance.uniform]:
        raise ValueError("path does not recover both strings")
    return mismatch,diagonals,gaps


def vertex_word(instance, point):
    mismatch,spaces,gaps = point
    residual = instance.length+instance.uniform-spaces
    if residual % 2:
        raise ValueError("spaces and lengths give a noninteger diagonal count")
    d = residual//2
    low,high = instance.count_bounds(mismatch,d)
    if gaps == low:
        return min_word(instance,mismatch,d)
    if gaps == high:
        return max_word(instance,mismatch,d)
    raise ValueError("call vertex_word on an extremal summary")
