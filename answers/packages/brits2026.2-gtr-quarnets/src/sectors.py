"""Recover internal sectors and cycle incidences from labeled trinet and quarnet calls."""
from itertools import combinations, permutations


def permits(quarnets, i, j, k, h):
    kind, detail = quarnets[frozenset((i,j,k,h))]
    return kind != "four cycle" and frozenset((i,j)) in detail


def cut_candidates(labels, quarnets):
    """Generate incident sides by fixing two leaves inside the side and one outside it."""
    full = frozenset(labels)
    cuts = set()
    for x in labels:
        cuts.update([frozenset((x,)), full - {x}])
    for a,b,z in permutations(labels, 3):
        side = frozenset((a,b)) | {w for w in full - {a,b,z}
                                  if not permits(quarnets,a,b,z,w)}
        if side in cuts:
            continue
        rest = full - side
        if all(permits(quarnets,x,y,u,v)
               for x,y in combinations(side,2) for u,v in combinations(rest,2)):
            cuts.update([side,rest])
    return cuts


def median_sides(labels, cuts, reference):
    small = [part for part in cuts if len(part & reference) <= 1]
    sectors = frozenset(frozenset().union(*(A for A in small if x in A)) for x in labels)
    if sum(map(len, sectors)) != len(labels) or len(sectors) < 3:
        raise ValueError("incompatible sectors")
    return sectors


def site_label(sectors, failures, quarnets):
    """Encode internal adjacencies and the identifiable hybrid sector."""
    reps = {min(part): part for part in sectors}
    if len(reps) == 3:
        if frozenset(reps) in failures:
            return None, frozenset(frozenset(pair) for pair in combinations(sectors,2))
        return None, frozenset()

    blocked = set()
    hybrids = set()
    for quartet in combinations(reps, 4):
        kind, detail = quarnets[frozenset(quartet)]
        if kind != "four cycle":
            continue
        hybrid, middle = detail
        hybrids.add(reps[hybrid])
        blocked.add(frozenset((reps[hybrid], reps[middle])))
        blocked.add(frozenset(reps[x] for x in quartet if x not in detail))
    hybrid, = hybrids
    adjacent = frozenset(frozenset(pair) for pair in combinations(sectors,2)) - blocked
    if any(sum(part in edge for edge in adjacent) != 2 for part in sectors):
        raise ValueError("cyclic orders disagree")
    return hybrid, adjacent


def reconstruct(labels, failures, quarnets):
    """Compute the incidence data, with triangle directions unmarked."""
    cuts = cut_candidates(labels, quarnets)
    sites = {median_sides(labels, cuts, frozenset(t)) for t in combinations(labels,3)}
    return {site: site_label(site, failures, quarnets) for site in sites}
