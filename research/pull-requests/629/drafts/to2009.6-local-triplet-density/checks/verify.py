"""Independent checks using direct small-network enumeration, without block gluing."""
from functools import cache
from itertools import combinations, product
from density import construct, fillings, graph_blocks, pad
from five_leaf_oracle import masks


@cache
def layout(taxa):
    return {q: i for i,q in enumerate(combinations(sorted(taxa),3))}


def mask(taxa, rows):
    pos = layout(tuple(sorted(taxa)))
    return sum(1 << (3*pos[q]+q.index(x)) for q, x in rows)


def exact(taxa, rows):
    bits = mask(taxa, rows)
    return next((m for m in masks(len(taxa)) if m & bits == bits), None)


def oracle(taxa, rows):
    assert {q for q,x in rows} == set(combinations(sorted(taxa),3))
    profile = exact(taxa, rows)
    return (tuple(sorted(taxa)), profile) if profile is not None else None


def requirements(cells, choices):
    return {(q, x) for q, pattern in zip(cells,choices)
            for i, x in enumerate(q) if pattern & (1 << i)}


def view(witness):
    """Evaluate actual grafts and joins in the returned construction expression."""
    op, args = witness.operation, witness.args
    if op == "leaf":
        return set(args), lambda q: set()
    if op == "local":
        taxa, bits = args[0]
        pos = layout(taxa)
        def local(q):
            q = tuple(sorted(q))
            return {x for i,x in enumerate(q) if (bits >> (3*pos[q]+i)) & 1}
        return set(taxa), local
    if op == "join":
        left, right = args
        shared = None
    else:
        assert op == "substitute"
        left, shared, right = args
    a, query_a = view(left)
    b, query_b = view(right)
    assert a & b == (set() if shared is None else {shared})
    def query(q):
        q = set(q)
        if q <= b:
            return query_b(q)
        inside = q & b
        if not inside:
            return query_a(q)
        if len(inside) == 2:
            return q - b
        if shared is None:
            return inside
        rep, = inside
        outs = query_a((q-b) | {shared})
        return (outs-{shared}) | ({rep} if shared in outs else set())
    return a | b, query


def validate(taxa, rows, got):
    assert (got is not None) == (exact(taxa, rows) is not None)
    if got is not None:
        leaves, displayed = view(got)
        assert leaves == set(taxa)
        assert all(x in displayed(q) for q,x in rows)



def check():
    four = tuple(range(4))
    cells = list(combinations(four,3))
    for choices in product(range(8),repeat=4):
        rows = requirements(cells, choices)
        got = construct(four,rows,oracle)
        validate(four,rows,got)
    five = tuple(range(5))
    bow = [(0,1,2),(0,3,4)]
    for choices in product(range(8),repeat=2):
        rows = requirements(bow,choices)
        got = construct(five,rows,oracle)
        validate(five,rows,got)
    # Endpoints of five-label enumeration were chosen without consulting the
    # decomposition; in particular some original four-leaf instances are no.
    for choices in product(range(8),repeat=4):
        rows = requirements(cells, choices)
        extended = pad(four,rows,{4})
        assert graph_blocks(five,extended) == [frozenset(five)]
        assert len({q for q,x in extended}) == 6 + len({q for q,x in rows})
        assert (exact(five,extended) is not None) == (exact(four,rows) is not None)
    blocks = graph_blocks(range(8), {((0,1,2),0),((0,3,4),0),((0,5,6),0)})
    assert set(blocks) == {frozenset(b) for b in ((0,1,2),(0,3,4),(0,5,6),(7,))}
    star = {((0,1,2),0),((0,3,4),0),((0,5,6),0)}
    leaves, displayed = view(construct(range(8),star,oracle))
    assert leaves == set(range(8)) and all(x in displayed(q) for q,x in star)
    assert len(list(fillings(four,{(cells[0],0)}))) == 27
    print("4096 complete four-leaf subset tests, 64 articulation tests, 4096 padded five-leaf tests, branching block and isolated-taxon checks passed")


if __name__ == "__main__":
    check()
