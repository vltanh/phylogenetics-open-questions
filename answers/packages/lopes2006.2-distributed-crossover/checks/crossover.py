"""Exact crossover for finite-alphabet paths with projected affine gap costs."""

from argparse import ArgumentParser
from concurrent.futures import ProcessPoolExecutor
from itertools import combinations
from pathlib import Path
import json


def vertices(path, lengths):
    """The alignment lattice vertices, including the endpoints."""
    n = len(lengths)
    current = [0] * n
    points = [tuple(current)]
    for mask in path:
        if not 0 < mask < 1 << n:
            raise ValueError("each path step must advance a nonempty set of rows")
        for row in range(n):
            if mask & (1 << row):
                current[row] += 1
        points.append(tuple(current))
    if points[-1] != lengths:
        raise ValueError("parent path does not consume the input words")
    return points


def parent_blocks(words, first, second):
    lengths = tuple(map(len, words))
    vertices_a = vertices(first, lengths)
    at_b = {point: i for i, point in enumerate(vertices(second, lengths))}
    shared = [(i, at_b[point], point) for i, point in enumerate(vertices_a) if point in at_b]
    return [(
        tuple(word[start[row]:end[row]] for row, word in enumerate(words)),
        (first[i:j], second[other_i:other_j]),
    ) for (i, other_i, start), (j, other_j, end) in zip(shared, shared[1:])]


def summarize(task):
    """Compute score coefficients independent of the generation gap prices."""
    words, paths, substitution = task
    pairs = tuple(combinations(range(len(words)), 2))
    all_summaries = []
    for path in paths:
        cursor = [0] * len(words)
        first = [0] * len(pairs)
        last = [0] * len(pairs)
        scores = [0] * len(pairs)
        opens = [0] * len(pairs)
        extensions = [0] * len(pairs)
        for step in path:
            advance = [bool(step & (1 << i)) for i in range(len(words))]
            for p, (i, j) in enumerate(pairs):
                kind = int(advance[i]) + 2 * int(advance[j])
                if not kind:
                    continue
                if not first[p]:
                    first[p] = kind
                if kind == 3:
                    scores[p] += substitution[words[i][cursor[i]], words[j][cursor[j]]]
                elif last[p] == kind:
                    extensions[p] += 1
                else:
                    opens[p] += 1
                last[p] = kind
            for i, adv in enumerate(advance):
                cursor[i] += adv
        all_summaries.append(tuple(zip(first, last, scores, opens, extensions)))
    return tuple(all_summaries)


def potentials(summaries, opening, extension):
    """Unary block scores and genuine two-block interaction tables."""
    if not summaries:
        return [], {}
    rebate = opening-extension
    prior = [None] * len(summaries[0][0])
    unary = [[0, 0] for _ in summaries]
    edges = {}
    for block, (a, b) in enumerate(summaries):
        for pair, (left, right) in enumerate(zip(a, b)):
            first_a, last_a, score_a, open_a, extend_a = left
            first_b, last_b, score_b, open_b, extend_b = right
            assert bool(first_a) == bool(first_b)
            if not first_a:
                continue
            unary[block][0] += score_a-opening*open_a-extension*extend_a
            unary[block][1] += score_b-opening*open_b-extension*extend_b
            prev = prior[pair]
            if prev is not None:
                prev_block, prev_types = prev
                weight = edges.setdefault((prev_block, block), [0, 0, 0, 0])
                for x, prev_type in enumerate(prev_types):
                    for y, kind in enumerate((first_a, first_b)):
                        if prev_type == kind and kind in (1, 2):
                            weight[2*x+y] += rebate
            prior[pair] = (block, (last_a, last_b))

    interacting = {}
    for (i, j), (aa, ab, ba, bb) in edges.items():
        # An additive interaction can be absorbed into the two endpoint unaries.
        unary[i][0] += aa
        unary[i][1] += ba
        unary[j][1] += ab-aa
        remainder = aa+bb-ab-ba
        if remainder:
            interacting[i, j] = (0, 0, 0, remainder)
    return unary, interacting


def frontier_optimum(unary, edges):
    """Maximize scores by retaining only earlier choices with future interactions."""
    n = len(unary)
    incoming = [[] for _ in unary]
    last = list(range(n))
    for (i, j), table in edges.items():
        incoming[j].append((i, table))
        last[i] = max(last[i], j)
    stage = {(): 0}
    active = []
    traceback = []
    width = 0
    for t in range(n):
        positions = {index: pos for pos, index in enumerate(active)}
        relevant = [(positions[i], table) for i, table in incoming[t]]
        remain = [index for index in active if last[index] > t]
        copy = [positions[index] for index in remain]
        keep_new = last[t] > t
        new_stage, back = {}, {}
        for state, score in stage.items():
            carry = tuple(state[index] for index in copy)
            for choice in (0, 1):
                new = carry+(choice,) if keep_new else carry
                score_new = score+unary[t][choice]
                score_new += sum(table[2*state[index]+choice] for index, table in relevant)
                if new not in new_stage or score_new > new_stage[new]:
                    new_stage[new] = score_new
                    back[new] = (state, choice)
        active = remain+[t] if keep_new else remain
        width = max(width, len(active))
        stage = new_stage
        traceback.append(back)
    score = stage[()]
    state = ()
    choices = []
    for back in reversed(traceback):
        state, choice = back[state]
        choices.append(choice)
    return score, tuple(reversed(choices)), width


def compose(task):
    """Multiply two 2-by-2 matrices in the max-plus semiring, with pointers."""
    left, right = task
    scores, pivots = [], []
    for i in (0, 1):
        for j in (0, 1):
            zero = left[2*i]+right[j]
            one = left[2*i+1]+right[2+j]
            pivot = int(one > zero)
            scores.append(one if pivot else zero)
            pivots.append(pivot)
    return tuple(scores), tuple(pivots)


def chain_optimum(unary, edges, submit=map):
    """Balanced composition and traceback when every interaction is adjacent."""
    if not unary:
        return 0, (), 0
    initial = []
    for t, base in enumerate(unary):
        edge = edges.get((t-1, t), (0, 0, 0, 0))
        initial.append(tuple(base[y]+edge[2*x+y] for x in (0, 1) for y in (0, 1)))
    layers = [initial]
    decisions = []
    while len(layers[-1]) > 1:
        previous = layers[-1]
        tasks = [(previous[i], previous[i+1]) for i in range(0, len(previous)-1, 2)]
        computed = list(submit(compose, tasks))
        scores = [matrix for matrix, _ in computed]
        pivots = [pivot for _, pivot in computed]
        if len(previous) % 2:
            scores.append(previous[-1])
            pivots.append(None)
        layers.append(scores)
        decisions.append(pivots)

    row = layers[-1][0]
    end = int(row[1] > row[0])
    traceback = [(0, end)]
    for pivots in reversed(decisions):
        unpacked = []
        for (first, last), pivot in zip(traceback, pivots):
            if pivot is None:
                unpacked.append((first, last))
            else:
                middle = pivot[2*first+last]
                unpacked.extend(((first, middle), (middle, last)))
        traceback = unpacked
    return row[end], tuple(last for _, last in traceback), int(bool(edges))


def recombine(words, paths_a, paths_b, substitution, opening, extension, workers=1, *, submit=None):
    """Find a best child. An optional ordered map can run the independent tasks."""
    if len(words) < 2 or not 0 <= extension <= opening or workers < 1:
        raise ValueError("require two or more rows, nonnegative affine penalties and workers")
    blocks = parent_blocks(words, paths_a, paths_b)
    tasks = [(chunk, paths, substitution) for chunk, paths in blocks]

    def solve(submit):
        summaries = list(submit(summarize, tasks))
        unary, edges = potentials(summaries, opening, extension)
        if all(j == i+1 for i, j in edges):
            return chain_optimum(unary, edges, submit)
        return frontier_optimum(unary, edges)

    if submit is not None:
        if workers != 1:
            raise ValueError("specify either a custom task map or a local worker count")
        score, choices, width = solve(submit)
    elif workers == 1:
        score, choices, width = solve(map)
    else:
        with ProcessPoolExecutor(max_workers=workers) as pool:
            score, choices, width = solve(pool.map)
    path = tuple(step for (_, alternatives), bit in zip(blocks, choices) for step in alternatives[bit])
    return path, score, choices, width


def render_alignment(words, path):
    """Translate a path of row masks back to rows of symbols."""
    indices = [0] * len(words)
    aligned = [[] for _ in words]
    for step in path:
        for row, word in enumerate(words):
            if step & (1 << row):
                aligned[row].append(word[indices[row]])
                indices[row] += 1
            else:
                aligned[row].append("-")
    return tuple("".join(row) for row in aligned)


def encode_alignment(msa):
    """Translate rows of single characters and '-' gaps to words and masks."""
    if len(msa) < 2 or len({len(row) for row in msa}) != 1:
        raise ValueError("require at least two equal-width alignment rows")
    words = tuple(row.replace("-", "") for row in msa)
    path = tuple(sum(1 << i for i, char in enumerate(column) if char != "-")
                 for column in zip(*msa))
    return words, path


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path, help="JSON containing two arrays of aligned rows")
    parser.add_argument("--match", type=int, default=2)
    parser.add_argument("--mismatch", type=int, default=-1)
    parser.add_argument("--opening", type=int, default=5)
    parser.add_argument("--extension", type=int, default=1)
    parser.add_argument("--workers", type=int, default=1)
    args = parser.parse_args()
    try:
        first, second = json.loads(args.input.read_text())
        words, first_path = encode_alignment(first)
        other, second_path = encode_alignment(second)
        if other != words:
            raise ValueError("parents must align the same ordered input words")
        alphabet = set("".join(words))
        substitutions = {(a, b): args.match if a == b else args.mismatch
                         for a in alphabet for b in alphabet}
        child, score, choices, width = recombine(
            words, first_path, second_path, substitutions, args.opening, args.extension, args.workers,
        )
    except ValueError as error:
        parser.error(str(error))
    print(json.dumps({"alignment": render_alignment(words, child),
                      "score": score, "choices": choices, "frontier_width": width}, indent=2))
