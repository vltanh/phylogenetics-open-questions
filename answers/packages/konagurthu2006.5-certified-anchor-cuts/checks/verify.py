"""Independent finite checks of quasi-affine scores and cut certificates."""

from itertools import combinations
from random import Random

from anchor_cuts import anchor_candidates, avoidance, mincut, partition_loss, solve
from quasi_affine_core import Instance
from synthetic import padded_conflict, singleton_motif


def enumerate_paths(lengths, prefix=None):
    prefix = prefix if prefix is not None else (0,) * len(lengths)
    if prefix == lengths:
        yield ()
        return
    available = [i for i in range(len(lengths)) if prefix[i] < lengths[i]]
    for count in range(1, len(available) + 1):
        for subset in combinations(available, count):
            mask = sum(1 << i for i in subset)
            step = tuple(pos + (i in subset) for i, pos in enumerate(prefix))
            for suffix in enumerate_paths(lengths, step):
                yield (mask, *suffix)


def aligned_rows(rows, path):
    pos = [0] * len(rows)
    output = [[] for _ in rows]
    for mask in path:
        for i, row in enumerate(rows):
            if mask & (1 << i):
                output[i].append(pos[i])
                pos[i] += 1
            else:
                output[i].append(None)
    return output


def literal_score(instance, path, pair=None):
    columns = aligned_rows(instance.rows, path)
    score = 0
    for i, j in combinations(range(instance.k), 2) if pair is None else (pair,):
        previous = None
        for a, b in zip(columns[i], columns[j]):
            direction = None
            if a is not None and b is not None:
                score += instance.substitution(i, j, instance.rows[i][a], instance.rows[j][b])
            elif a is not None:
                direction = i, j
            elif b is not None:
                direction = j, i
            if direction is not None:
                r, s = direction
                score += instance.extension[r][s]
                if previous != direction:
                    score += instance.opening[r][s]
            previous = direction
    return score


def make_random(rng, k, max_length):
    rows = tuple("".join(rng.choice("ABC") for _ in range(rng.randrange(max_length + 1)))
                 for i in range(k))
    opening = [[rng.randrange(4) for _ in rows] for _ in rows]
    extension = [[rng.randrange(1, 4) for _ in rows] for _ in rows]
    scores = {(i, j, a, b): rng.randrange(-3, 6)
              for i, j in combinations(range(k), 2) for a in "ABC" for b in "ABC"}
    return Instance(rows, opening, extension, lambda i, j, a, b: scores[i, j, a, b])


def all_groups(n):
    def visit(labels):
        if len(labels) == n:
            if max(labels) > 0:
                yield labels
        else:
            for label in range(2 + max(labels)):
                yield from visit((*labels, label))
    yield from visit((0,))


def verify_partition_dp(rng):
    count = 0
    for k in range(2, 9):
        for _ in range(14):
            avoid = [[0] * k for _ in range(k)]
            require = [[0] * k for _ in range(k)]
            for i, j in combinations(range(k), 2):
                array = rng.choice((avoid, require))
                array[i][j] = array[j][i] = rng.randrange(9)
            edges = tuple(combinations(range(k), 2))
            groups = list(all_groups(k))
            base = min(sum(avoid[i][j] for i, j in edges if g[i] != g[j]) for g in groups)
            joint = min(sum((require if g[i] == g[j] else avoid)[i][j]
                            for i, j in edges) for g in groups)
            assert mincut(avoid) == base
            assert partition_loss(avoid, require) == joint
            count += 1
    return count


def verify_pairs(rng):
    count = 0
    for _ in range(100):
        pair = make_random(rng, 2, 4)
        queried = [(i, j) for i in range(pair.lengths[0]) for j in range(pair.lengths[1])]
        tables = avoidance(pair, queried)
        paths = [(literal_score(pair, path), set(zip(*aligned_rows(pair.rows, path))))
                 for path in enumerate_paths(pair.lengths)]
        baseline = min(cost for cost, _ in paths)
        assert baseline == tables.optimum
        for key in queried:
            assert tables.loss(*key) == min(cost for cost, seen in paths if key not in seen) - baseline
            assert tables.require_loss(*key) == min(cost for cost, seen in paths if key in seen) - baseline
            count += 1
    return count


def verify_blocks(rng):
    paths_checked = 0
    nonempty_certificates = 0
    for number in range(100):
        data = make_random(rng, 3 + (number % 2), 2)
        rows = data.rows
        incumbent = tuple(sum(1 << i for i, row in enumerate(rows) if j < len(row))
                          for j in range(max(data.lengths)))
        before = data.score(incumbent)
        actual = list(enumerate_paths(data.lengths))
        pair_models = [(i, j, data.project((i, j)))
                       for i, j in combinations(range(data.k), 2)]
        optimum = min(literal_score(data, path) for path in actual)
        output = solve(data, incumbent)
        assert literal_score(data, output.alignment) == output.cost == optimum <= before
        for path in actual:
            cost = literal_score(data, path)
            assert cost == data.score(path)
            for i, j, pair in pair_models:
                projection = [int(bool(mask & (1 << i))) + 2 * int(bool(mask & (1 << j)))
                              for mask in path]
                ordinary_path = tuple(mask for mask in projection if mask)
                assert literal_score(pair, ordinary_path) <= literal_score(data, path, (i, j))
            projected = aligned_rows(rows, path)
            if cost == optimum:
                columns = set(zip(*projected))
                assert all(cert.residue_indices in columns for cert in output.certificates)
            paths_checked += 1
        nonempty_certificates += len(output.certificates)

    instance = singleton_motif()
    certificate, = anchor_candidates(instance, (15,))
    assert (certificate.mincut_loss, certificate.joint_loss, certificate.incumbent_slack) == (3, 7, 4)
    off_anchor = min(literal_score(instance, path)
                     for path in enumerate_paths(instance.lengths) if path != (15,))
    assert off_anchor == 84 and solve(instance, (15,)).cost == 81

    data = padded_conflict(30)
    result = solve(data, (15,) * 65)
    assert literal_score(data, result.alignment) == result.cost == 56
    assert len(result.certificates) == 61
    assert all(mark.largest_pair_loss <= mark.incumbent_slack for mark in result.certificates)
    assert result.block_volume == 686
    assert max(map(max, result.block_lengths)) == 4
    return paths_checked, nonempty_certificates



def verify_boundaries():
    # Equality with the incumbent slack allows an equally good omitted anchor.
    tie = Instance(("A", "B"), [[0, 1], [1, 0]], [[0, 0], [0, 0]],
                   lambda i, j, a, b: 2)
    candidate, = anchor_candidates(tie, (3,))
    assert candidate.joint_loss == candidate.incumbent_slack == 0
    assert not candidate.certified
    assert literal_score(tie, (1, 2)) == solve(tie, (3,)).cost == 2

    # The cut can certify an anchor before computing the exact joint minimum.
    match = ((0, 0, 24, 18), (0, 0, 0, 18), (24, 0, 0, 18), (18, 18, 18, 0))
    cheap = Instance(("A",) * 4, [[9] * 4 for _ in range(4)], [[1] * 4 for _ in range(4)],
                     lambda i, j, a, b: match[i][j])
    candidate, = anchor_candidates(cheap, (15,))
    assert candidate.certified
    assert candidate.mincut_loss == candidate.joint_loss == 6
    omitted = min(literal_score(cheap, path) for path in enumerate_paths(cheap.lengths)
                  if path != (15,))
    assert (omitted, literal_score(cheap, (15,))) == (84, 78)

    # When a third row emits between two adjacent projected residues, the
    # intervening empty projection reopens the first pair's gap.
    openings = [[0, 3, 1], [2, 0, 4], [1, 2, 0]]
    extensions = [[0, -2, 1], [1, 0, -1], [1, 2, 0]]
    resets = Instance(("XY", "", "Z"), openings, extensions, lambda i, j, a, b: 0)
    separated = literal_score(resets, (1, 4, 1), (0, 1))
    consecutive = literal_score(resets, (1, 1, 4), (0, 1))
    assert separated - consecutive == openings[0][1]
    optimum = min(literal_score(resets, path) for path in enumerate_paths(resets.lengths))
    result = solve(resets, (1, 4, 1))
    assert result.certificates == ()
    assert result.cost == literal_score(resets, result.alignment) == optimum


def main():
    rng = Random(429)
    graph_count = verify_partition_dp(rng)
    match_count = verify_pairs(rng)
    path_count, cut_count = verify_blocks(rng)
    verify_boundaries()
    print(f"{graph_count} cut matrices and {match_count} forced/avoided pair queries checked.")
    print(f"{path_count} explicit multiway paths and {cut_count} certified cuts checked.")
    print("Strict partition-over-mincut witness and four-row length-65 example pass.")
    print("Tie, cheap-cut early exit and projected-reset boundaries pass.")


if __name__ == "__main__":
    main()
