"""Independently enumerate alignments and internal states on tiny instances."""

from functools import cache
from itertools import combinations, product
from pathlib import Path
import json

from search import GAP, align_block, column_scoring, cut_at, dca_blocks, edit_table
from search import nni_neighbors, packing_bound, search


def brute_columns(rows, edges):
    k = len(rows)
    alphabet = sorted(set("".join(rows)) | {GAP})
    states = tuple(product(alphabet, repeat=k - 2))
    return {
        pattern: min(sum(full[u] != full[v] for u, v in edges)
                     for extension in states for full in (pattern + extension,))
        for pattern in product(alphabet, repeat=k)
    }


def brute_alignments(rows, score):
    if not any(rows):
        yield 0
        return
    nonempty = [i for i, row in enumerate(rows) if row]
    for size in range(1, len(nonempty) + 1):
        for chosen in combinations(nonempty, size):
            column = tuple(row[0] if i in chosen else GAP for i, row in enumerate(rows))
            rest = tuple(row[1:] if i in chosen else row for i, row in enumerate(rows))
            yield from (score[column] + cost for cost in brute_alignments(rest, score))


@cache
def brute_pair(left, right):
    rows = left, right
    costs = brute_columns(rows, ((0, 1),))
    return min(brute_alignments(rows, costs))


def brute_cut(rows, anchor, midpoint):
    domains = [(midpoint,) if i == anchor else range(len(row) + 1)
               for i, row in enumerate(rows)]

    def score(cut):
        return sum(
            brute_pair(rows[i][:cut[i]], rows[j][:cut[j]]) +
            brute_pair(rows[i][cut[i]:], rows[j][cut[j]:])
            for i, j in combinations(range(len(rows)), 2)
        )

    return min(product(*domains), key=score)


def projection(columns, k):
    return tuple("".join(c[i] for c in columns if c[i] != GAP) for i in range(k))


def verify():
    example = json.loads(Path(__file__).with_name("example.json").read_text())
    tree = tuple(map(tuple, example["edges"]))
    cases = 0
    for rows in product(("", "A", "B", "AB"), repeat=4):
        brute = brute_columns(rows, tree)
        score_column = column_scoring(tree, len(rows), sorted(set("".join(rows)) | {GAP}))
        assert all(score_column(pattern) == cost for pattern, cost in brute.items())
        cost, align = align_block(rows, score_column)
        assert cost == min(brute_alignments(rows, brute))
        assert cost == sum(brute[c] for c in align)
        assert projection(align, 4) == rows
        ordered_pairs = sorted(
            [(edit_table(rows[u], rows[v])[-1][-1], u, v) for u, v in combinations(range(4), 2)],
            reverse=True,
        )
        assert packing_bound(tree, ordered_pairs) <= cost
        blocks = list(dca_blocks(rows, 1))
        assert all(len(row) <= 1 for block in blocks for row in block)
        assert tuple("".join(block[i] for block in blocks) for i in range(4)) == rows
        anchor = max(range(len(rows)), key=lambda i: len(rows[i]))
        if len(rows[anchor]) > 1:
            midpoint = len(rows[anchor]) // 2
            assert cut_at(rows, anchor, midpoint) == brute_cut(rows, anchor, midpoint)
        cases += 1
    rows = tuple(example["rows"])
    blocks, moves = search(rows, example["edges"], example["width"])
    assert len(blocks) == 3
    assert any(all(block) for block in blocks)
    assert [cost for cost, _, _ in moves] == [4, 3]
    assert all(projection(align, 4) == rows for _, _, align in moves)
    for cost, candidate, align in moves:
        brute = brute_columns(rows, candidate)
        assert cost == sum(min(brute_alignments(block, brute)) for block in blocks)
        assert cost == sum(brute[column] for column in align)
    assert moves[0][2] != moves[1][2]
    assert moves[1][1] in list(nni_neighbors(tree, len(rows)))
    for candidate in (tree, *nni_neighbors(tree, 4)):
        brute = brute_columns(rows, candidate)
        assert sum(min(brute_alignments(block, brute)) for block in blocks) >= 3

    seed = ((0, 5), (1, 5), (2, 6), (3, 7), (4, 7), (5, 6), (6, 7))
    rows = ("ABA", "BAA", "ABA", "BAB", "ABA")
    blocks, moves = search(rows, seed, 2)
    assert any(all(block) for block in blocks)
    assert all(projection(align, 5) == rows for _, _, align in moves)
    assert all(next_move[0] < move[0] for move, next_move in zip(moves, moves[1:]))
    final_cost, final_tree, _ = moves[-1]
    for candidate in nni_neighbors(final_tree, 5):
        brute = brute_columns(rows, candidate)
        assert sum(min(brute_alignments(block, brute)) for block in blocks) >= final_cost
    print(f"Verified {cases} four-row instances, all quartet topologies, and a five-taxon search.")


if __name__ == "__main__":
    verify()
