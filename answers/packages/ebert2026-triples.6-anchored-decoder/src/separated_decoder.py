"""Anchored-triple decoder for separated shortcut-free level-1 networks."""
from itertools import combinations


def components(vertices, related):
    """Connected components of an undirected relation supplied on vertex pairs."""
    unvisited = set(vertices)
    parts = []
    while unvisited:
        first = min(unvisited)
        unvisited.remove(first)
        members = [first]
        for u in members:
            new = [v for v in sorted(unvisited) if related(u,v)]
            members.extend(new)
            unvisited.difference_update(new)
        parts.append(tuple(sorted(members)))
    return parts


def decode_separated(labels, triples):
    """Build the separated shortcut-free representative from valid data."""
    labels, triples = tuple(sorted(labels)), set(triples)
    if not labels:
        raise ValueError('Expected a nonempty leaf set')
    out, input_leaves = [], {}

    def alloc():
        u = len(out)
        out.append([])
        return u

    def closer(x,y,z):
        return (x,y,z) in triples and (y,x,z) in triples

    def skeleton(markers):
        """Recover the ordinary rooted tree from its complete rooted triples."""
        initial = {frozenset((x,y)):sum(closer(x,y,z) for z in markers if z not in (x,y))
                   for x,y in combinations(markers,2)}

        def build(group, counts):
            if len(group)==1:
                return ('L',group[0])
            parts = components(group, lambda x,y:counts[frozenset((x,y))]>0)
            if len(parts)<2:
                raise ValueError('Invalid marker tree')
            children = []
            for part in parts:
                outside = set(group).difference(part)
                child_counts = {
                    frozenset((x,y)):counts[frozenset((x,y))] -
                      sum(closer(x,y,z) for z in outside)
                    for x,y in combinations(part,2)
                }
                children.append(build(part,child_counts))
            return ('T',tuple(children))

        return build(markers,initial)

    def recover(group, u=None):
        if u is None:
            u = alloc()
        if len(group)==1:
            input_leaves[u] = group[0]
            return u

        nonroot_pairs = {frozenset((x,y)) for x,y in combinations(group,2)
                         if any((x,y,z) in triples or (y,x,z) in triples
                                for z in group if z not in (x,y))}

        def nonroot(x,y):
            return frozenset((x,y)) in nonroot_pairs

        for sector in components(group, nonroot):
            if all(nonroot(x,y) for x,y in combinations(sector,2)):
                out[u].append(recover(sector))
                continue

            hybrid_group = tuple(x for x in sector if all(x==y or nonroot(x,y) for y in sector))
            if not hybrid_group:
                raise ValueError('Expected a descendant sector for the hybrid')
            anchor = hybrid_group[0]
            actual_hybrid = alloc()
            out[actual_hybrid].append(recover(hybrid_group))
            attachments = tuple(x for x in sector if x not in hybrid_group)

            def same_attachment(x,y):
                return not any(t in triples for t in
                               ((anchor,x,y),(anchor,y,x),(x,anchor,y),(y,anchor,x)))

            sectors = {part[0]:part for part in components(attachments,same_attachment)}
            terminals = {a for a in sectors if not any((anchor,b,a) in triples for b in sectors)}

            def materialize(branch, at):
                for child in branch[1]:
                    if child[0] == 'T':
                        new = alloc()
                        out[at].append(new)
                        materialize(child,new)
                    else:
                        child = child[1]
                        attach = at
                        if child in terminals:
                            attach = alloc()
                            out[at].append(attach)
                            out[attach].append(actual_hybrid)
                        group = sectors[child]
                        at_root = any((x,y,anchor) not in triples for x,y in combinations(group,2))
                        if at_root:
                            recover(group,attach)
                        else:
                            out[attach].append(recover(group))

            materialize(skeleton(tuple(sectors)),u)
        if len(out[u])<2:
            raise ValueError('Expected branching at an ordinary internal vertex')
        return u

    recover(labels)
    return out,input_leaves
