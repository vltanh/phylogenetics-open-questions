"""Exhaustive comparisons for small graphs and independent affine scoring."""

from fractions import Fraction
from itertools import combinations, permutations
from random import Random

from blocks import edge_blocks, glue, project
from polytope import BlockOracle, Scoring, block_support, planar_hull
from separators import separator_support


def all_alignments(lengths, prefix=None):
    if prefix is None:
        prefix = (0,) * len(lengths)
    if prefix == lengths:
        yield ()
        return
    available = [i for i, (u, v) in enumerate(zip(prefix, lengths)) if u < v]
    for r in range(1, len(available) + 1):
        for indices in combinations(available, r):
            col = tuple((i, prefix[i]) for i in indices)
            step = tuple(p + (i in indices) for i, p in enumerate(prefix))
            for suffix in all_alignments(lengths, step):
                yield (col,) + suffix


def literal_summary(sequences, edges, aln):
    result = [0] * 4
    for (a, b), weight in edges.items():
        pair = project(aln, {a, b})
        gap_rows = []
        for column in pair:
            if len(column) == 2:
                (_, p), (_, q) = column
                coordinate = 0 if sequences[a][p] == sequences[b][q] else 1
                result[coordinate] += weight
                gap_rows.append(None)
            else:
                result[2] += weight
                gap_rows.append(column[0][0])
        result[3] += weight * sum(r is not None and r != left
                                  for left, r in zip([None, *gap_rows], gap_rows))
    return tuple(result)


def extreme_points(points):
    points = sorted(set(points))
    if len(points) <= 1:
        return set(points)
    vertices = set()
    for a, b in combinations(points, 2):
        signs = [((b[0]-a[0])*(c[1]-a[1]) - (b[1]-a[1])*(c[0]-a[0]), c) for c in points]
        if all(value >= 0 for value, _ in signs) or all(value <= 0 for value, _ in signs):
            collinear = [point for value, point in signs if value == 0]
            vertices.update((min(collinear), max(collinear)))
    return vertices


def scalar(a, b):
    return sum(x*y for x, y in zip(a, b))


def check_graph_blocks():
    rng = Random(54)
    all_edges = list(combinations(range(5), 2))
    for _ in range(100):
        edges = set(e for e in all_edges if rng.getrandbits(1))
        groups = [{e} for e in edges]
        for k in range(3, 6):
            for cycle in permutations(range(5), k):
                if cycle[0] != min(cycle) or cycle[1] > cycle[-1]:
                    continue
                used = {tuple(sorted((p, q))) for p, q in zip(cycle, cycle[1:] + cycle[:1])}
                if used <= edges:
                    touching = [group for group in groups if group & used]
                    groups = [group for group in groups if not group & used]
                    groups.append(set().union(*touching))
        assert {frozenset(b) for b in edge_blocks(5, edges)} == {frozenset(g) for g in groups}


def check_oracles():
    rng = Random(992)
    runs = 0
    for mask in range(64):
        edges = {e: Fraction(rng.randrange(1, 5), rng.randrange(1, 4))
                 for k, e in enumerate(combinations(range(4), 2)) if mask & (1 << k)}
        sequences = ("AB", "A", "B", "" if mask % 3 == 0 else "BA")
        oracle = BlockOracle(sequences, edges, Scoring())
        summaries = {literal_summary(sequences, edges, a)
                     for a in all_alignments(tuple(map(len, sequences)))}
        for objectives in (((1, -1, -1, -2),), ((1, -2, 1, -2), (0, 0, 0, 1)),
                           ((0, 0, 0, 0), (-1, 2, 2, 1))):
            s, witness = oracle.support(objectives)
            assert s == literal_summary(sequences, edges, witness)
            assert tuple(scalar(s, obj) for obj in objectives) == max(
                tuple(scalar(candidate, obj) for obj in objectives) for candidate in summaries)
            for i, seq in enumerate(sequences):
                assert project(witness, {i}) == tuple(((i, j),) for j in range(len(seq)))
            runs += 1
        if mask % 2 == 0:
            axes = ((1, -1, 1, 0), (0, 0, -1, -1))
            witness_hull, _ = planar_hull(oracle, axes)
            assert {point for point, _ in witness_hull} == extreme_points(
                tuple(scalar(summary, obj) for obj in axes) for summary in summaries
            )
            for point, witness in witness_hull:
                assert point == tuple(scalar(literal_summary(sequences, edges, witness), obj) for obj in axes)
    return runs


def set_partitions(n, prefix=(0,)):
    if len(prefix) == n:
        yield prefix
        return
    for group in range(max(prefix) + 2):
        yield from set_partitions(n, (*prefix, group))


def check_cycle_gap():
    cases = 0
    for k in range(3, 8):
        labels = "A" + "B" * (k - 2) + "C"
        cycle = [(i, i+1) for i in range(k - 1)] + [(0, k-1)]
        edges = {e: Fraction(1 if e in cycle else Fraction(1, 100))
                 for e in combinations(range(k), 2)}
        scoring = Scoring((1,), (1,), (0,), (0,), {("A", "C"): (-1,)})
        global_optimum = max(
            sum((-1 if (labels[u], labels[v]) == ("A", "C") else 1) * weight
                for (u,v), weight in edges.items() if groups[u] == groups[v])
            for groups in set_partitions(k)
        )
        for cut in range(1, k):
            # Both parts have an incomplete cycle. Chords receive small positive weights.
            left = {edge: weight for edge, weight in edges.items() if edge in cycle[:cut]}
            right = {edge: weight for edge, weight in edges.items() if edge not in left}
            relaxed = 0
            for owned in (left, right):
                relaxed += max(
                    sum((-1 if (labels[u], labels[v]) == ("A", "C") else 1) * weight
                        for (u,v), weight in owned.items() if groups[u] == groups[v])
                    for groups in set_partitions(k)
                )
            assert relaxed > global_optimum
            if k <= 4:
                assert global_optimum == block_support(labels, tuple(range(k)), edges, scoring, ((1,),))[0][0]
            cases += 1
    return cases


def check_amalgamation():
    left = (((0, 0),), ((0, 1), (1, 0), (2, 0)), ((1, 1),))
    right = (((3, 0),), ((1, 0), (2, 0), (3, 1)), ((1, 1),), ((3, 2),))
    joint = glue((left, right))
    assert project(joint, {0,1,2}) == left
    assert project(joint, {1,2,3}) == right
    for invalid in [
        ((((0, 0),), ((1, 0),)), (((1, 0),), ((0, 0),))),
        ((((0, 0), (1, 0)),), (((0, 0), (1, 1)),)),
    ]:
        try:
            glue(invalid)
        except ValueError:
            pass
        else:
            raise AssertionError("incompatible projections were accepted")


def check_separator_oracle():
    sequences = ("AB", "BA", "A", "BB")
    ownership = ({(0,1): 1, (0,2): 2, (1,2): 3}, {(0,3): 1, (1,3): 4})
    edges = {edge: weight for bag in ownership for edge, weight in bag.items()}
    summaries = {literal_summary(sequences, edges, a)
                 for a in all_alignments(tuple(map(len, sequences)))}
    bags = ({0, 1, 2}, {0, 1, 3})
    for c in range(-3, 4):
        weights = ((2, c, -2, -1), (0, 0, -1, 0))
        summary, witness = separator_support(sequences, bags, (None,0), ownership,
                                             Scoring(), weights)
        assert literal_summary(sequences, edges, witness) == summary
        assert tuple(scalar(summary, w) for w in weights) == max(
            tuple(scalar(candidate, w) for w in weights) for candidate in summaries)


def check_affine_cycle_witness():
    score = (2, -1, -2, -1)
    for k in range(3, 8):
        sequences = ("A",) * (k-2) + ("B", "AB")
        cycle = tuple((i,i+1) for i in range(k-1)) + ((0,k-1),)
        edge_optima = []
        for a, b in cycle:
            scores = []
            for pair in all_alignments((len(sequences[a]),len(sequences[b]))):
                value = scalar(score,literal_summary((sequences[a],sequences[b]),{(0,1):1},pair))
                embedded = tuple(tuple(((a,b)[row],pos) for row,pos in col) for col in pair)
                scores.append((value, embedded))
            top = max(value for value, _ in scores)
            optima = [path for value, path in scores if value == top]
            assert len(optima) == 1
            edge_optima.extend(optima)

        for cut in range(1,k):
            glue(edge_optima[:cut])
            glue(edge_optima[cut:])
        try:
            glue(edge_optima)
        except ValueError:
            pass
        else:
            raise AssertionError("affine pair optima were unexpectedly compatible")



def check_many_rows():
    rows = ("ABA",) * 61
    weights = {}
    for t in range(30):
        for e in combinations((2*t, 2*t+1, 2*t+2), 2):
            weights[e] = 1
    oracle = BlockOracle(rows, weights, Scoring())
    assert len(oracle.blocks) == 30
    summary, aln = oracle.support(((1, -1, -1, -1),))
    assert summary == (270, 0, 0, 0)
    assert summary == literal_summary(rows, weights, aln)
    assert len(edge_blocks(1501, [(i, i + 1) for i in range(1500)])) == 1500


if __name__ == "__main__":
    check_graph_blocks()
    calls = check_oracles()
    obstructions = check_cycle_gap()
    check_amalgamation()
    check_many_rows()
    check_separator_oracle()
    check_affine_cycle_witness()
    print(f"100 block decompositions, {calls} exact affine support queries, 32 planar hulls, "
          f"{obstructions} strict cycle obstructions, five affine cycle lengths, seven two-row-separator queries and a 61-row construction checked.")
