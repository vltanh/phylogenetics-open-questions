"""Ordered, batched offspring evaluation for a frozen parent generation."""
from concurrent.futures import ProcessPoolExecutor
from dataclasses import dataclass
from hashlib import sha256
from itertools import accumulate, combinations
from random import Random


@dataclass(frozen=True)
class Generation:
    children: tuple
    consumed: int
    evaluated: int


def commit_batches(elites, quota, limit, batch_size, evaluate):
    """Commit results in request order. The evaluator may execute attempts concurrently."""
    if quota < 0 or limit < 0 or batch_size < 1:
        raise ValueError('Expected nonnegative quota and limit, positive batch size')
    elites = tuple(elites)
    seen = set(elites)
    accepted = []
    if quota == 0:
        return Generation(elites, 0, 0)
    for first in range(0, limit, batch_size):
        end = min(first + batch_size, limit)
        ids = range(first, end)
        results = tuple(evaluate(ids))
        if len(results) != len(ids):
            raise ValueError('Need exactly one result per attempt')
        for attempt, child in zip(ids, results):
            if child is None or child in seen:
                continue
            seen.add(child)
            accepted.append(child)
            if len(accepted) == quota:
                return Generation(elites + tuple(accepted), attempt + 1, end)
    return Generation(elites + tuple(accepted), limit, limit)


def serial_reference(elites, quota, proposals):
    elites = tuple(elites)
    children = list(elites)
    if quota == 0:
        return tuple(children), 0
    count = 0
    for count, child in enumerate(proposals, 1):
        if child is not None and child not in children:
            children.append(child)
            if len(children) == len(elites) + quota:
                return tuple(children), count
    return tuple(children), count


def symbol_score(left, right):
    if left == right:
        return 0 if left == '-' else 2
    return -2 if left == '-' or right == '-' else -1


def fitness(alignment):
    return sum(symbol_score(a, b) for column in zip(*alignment)
               for a, b in combinations(column, 2))


def cuts(alignment):
    """Map the vector of consumed sequence lengths to the boundary column."""
    positions = [tuple(accumulate((symbol != '-' for symbol in row), initial=0))
                 for row in alignment]
    return {vector: index for index, vector in enumerate(zip(*positions))}


def cross(left, right, width, rng):
    left_cuts, right_cuts = cuts(left), cuts(right)
    shared = sorted(left_cuts.keys() & right_cuts.keys(), key=left_cuts.__getitem__)
    if len(shared) < width + 2:
        return ()
    selected = sorted(rng.sample(shared[1:-1], width), key=left_cuts.__getitem__)
    parts = []
    for alignment, positions in ((left, left_cuts), (right, right_cuts)):
        bounds = [0, *(positions[cut] for cut in selected), len(alignment[0])]
        parts.append([tuple(row[a:b] for row in alignment)
                      for a, b in zip(bounds, bounds[1:])])
    children = []
    for start in range(2):
        fragments = [parts[(start + j) % 2][j] for j in range(width + 1)]
        children.append(tuple(''.join(row) for row in zip(*fragments)))
    return tuple(children)


def profile_alignment(a, b):
    """Align two fixed profiles by linear-gap global dynamic programming."""
    if not a or not b:
        raise ValueError('provide the columns before removing all-gap columns')
    a_gap = ('-',) * len(a[0])
    b_gap = ('-',) * len(b[0])
    a = [column for column in a if column != a_gap]
    b = [column for column in b if column != b_gap]
    score = [[0] * (len(b) + 1) for _ in range(len(a) + 1)]
    move = [[None] * (len(b) + 1) for _ in range(len(a) + 1)]
    a_score = [sum(symbol_score(x, '-') for x in col) * len(b_gap) for col in a]
    b_score = [sum(symbol_score('-', y) for y in col) * len(a_gap) for col in b]
    for i in range(len(a) + 1):
        for j in range(len(b) + 1):
            choices = []
            if i and j:
                cross_score = sum(symbol_score(x, y) for x in a[i-1] for y in b[j-1])
                choices.append((score[i-1][j-1] + cross_score, (1, 1)))
            if i:
                choices.append((score[i-1][j] + a_score[i-1], (1, 0)))
            if j:
                choices.append((score[i][j-1] + b_score[j-1], (0, 1)))
            if choices:
                score[i][j], move[i][j] = max(choices, key=lambda item: item[0])
    result = []
    i, j = len(a), len(b)
    while i or j:
        take_a, take_b = move[i][j]
        result.append((a[i-1] if take_a else a_gap) + (b[j-1] if take_b else b_gap))
        i -= take_a
        j -= take_b
    return tuple(reversed(result))


def mutate(parent, rng):
    count = len(parent)
    length = len(parent[0])
    if length < 2 or count < 2:
        return parent
    width = rng.randint(2, min(60, length))
    start = rng.randrange(length - width + 1)
    end = start + width
    perm = rng.sample(range(count), count)
    split = rng.randrange(1, count)
    a = tuple(zip(*(parent[i][start:end] for i in perm[:split])))
    b = tuple(zip(*(parent[i][start:end] for i in perm[split:])))
    columns = profile_alignment(a, b)
    aligned = [''] * count
    if columns:
        for i, row in zip(perm, zip(*columns)):
            aligned[i] = ''.join(row)
    return tuple(row[:start] + body + row[end:] for row, body in zip(parent, aligned))


@dataclass(frozen=True)
class MSAProposals:
    parents: tuple
    weights: tuple
    seed: int
    generation: int
    max_width: int

    def __call__(self, attempt):
        seed = sha256(f'{self.seed}/{self.generation}/{attempt}'.encode()).digest()
        rng = Random(int.from_bytes(seed, 'big'))
        left, right = rng.choices(self.parents, cum_weights=self.weights, k=2)
        mode = rng.randrange(3)
        siblings = ()
        if mode == 0:
            siblings = cross(left, right, 2, rng)
        if mode < 2 and not siblings:
            siblings = cross(left, right, 1, rng)
        if not siblings:
            siblings = (mutate(left, rng),)
        eligible = tuple(child for child in siblings if len(child[0]) <= self.max_width)
        return max(eligible, key=fitness, default=None)


_worker_propose = None


def initialize_worker(propose):
    global _worker_propose
    _worker_propose = propose


def worker_attempt(attempt):
    return _worker_propose(attempt)


def freeze_population(parents):
    """Validate rectangular alignments of the same ordered input rows."""
    population = tuple(tuple(rows) for rows in parents)
    if not population or any(not rows or not all(isinstance(row, str) for row in rows)
                             for rows in population):
        raise ValueError('expected a nonempty population of nonempty row arrays')
    ungapped = tuple(row.replace('-', '') for row in population[0])
    max_width = 2 * max(map(len, ungapped))
    for rows in population:
        if len(set(map(len, rows))) != 1 or tuple(row.replace('-', '') for row in rows) != ungapped:
            raise ValueError('all parents must align the same sequences in the same row order')
        if len(rows[0]) > max_width or any(all(symbol == '-' for symbol in col) for col in zip(*rows)):
            raise ValueError('width must be at most twice the longest input and columns must contain a residue')
    return population


def one_generation(parents, seed, generation, limit, batch_size, workers):
    """Return a full generation or its certified prefix if attempts run out."""
    if workers < 1 or batch_size < 1 or limit < 0:
        raise ValueError('workers and batch size must be positive and the attempt cap nonnegative')
    parents = freeze_population(parents)
    scores = tuple(map(fitness, parents))
    elite_count = max(1, len(parents) // 10)
    order = sorted(range(len(parents)), key=lambda index: -scores[index])
    elites = tuple(parents[index] for index in order[:elite_count])
    minimum = min(scores)
    weights = tuple(accumulate(score - minimum + 1 for score in scores))
    longest = max(len(row.replace('-', '')) for row in parents[0])
    propose = MSAProposals(tuple(parents), weights, seed, generation, 2 * longest)
    quota = len(parents) - elite_count
    if workers == 1:
        return commit_batches(elites, quota, limit, batch_size,
                              lambda ids: tuple(map(propose, ids)))
    with ProcessPoolExecutor(max_workers=workers, initializer=initialize_worker,
                             initargs=(propose,)) as pool:
        return commit_batches(elites, quota, limit, batch_size,
                              lambda ids: tuple(pool.map(worker_attempt, ids)))


def search(parents, seed, generations, limit, batch_size, workers, patience=None):
    """Return the ordered population trace up to the fixed or stagnation cap."""
    if generations < 0:
        raise ValueError('the generation cap must be nonnegative')
    parents = freeze_population(parents)
    trace = []
    best = max(map(fitness, parents))
    stagnant = 0
    for generation in range(generations):
        current = one_generation(parents, seed, generation, limit, batch_size, workers)
        trace.append(current)
        if len(current.children) < len(parents):
            break
        parents = current.children
        best_now = max(map(fitness, parents))
        stagnant = 0 if best_now > best else stagnant + 1
        best = best_now
        if patience is not None and stagnant >= patience:
            break
    return tuple(trace)


def main():
    import argparse
    import json
    from pathlib import Path

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('parents', type=Path, help='JSON array of parent row arrays')
    parser.add_argument('--workers', type=int, default=1)
    parser.add_argument('--generations', type=int, default=5)
    parser.add_argument('--attempts', type=int, default=1000)
    parser.add_argument('--batch-size', type=int, default=16)
    parser.add_argument('--seed', type=int, default=0)
    args = parser.parse_args()
    if min(args.workers, args.batch_size) < 1 or min(args.generations, args.attempts) < 0:
        parser.error('workers and batch size must be positive and caps nonnegative')
    raw = json.loads(args.parents.read_text())
    if not isinstance(raw, list) or not raw or any(
        not isinstance(rows, list) or not rows or not all(isinstance(row, str) for row in rows)
        for rows in raw
    ):
        parser.error('expected a nonempty array of nonempty arrays of row strings')
    try:
        trace = search(raw, args.seed, args.generations, args.attempts,
                       args.batch_size, args.workers)
    except ValueError as error:
        parser.error(str(error))
    print(json.dumps([item.__dict__ for item in trace], indent=2))


if __name__ == '__main__':
    main()
