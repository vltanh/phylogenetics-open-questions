"""Reference serial and batch FSA annealing over exact supplied posterior terms."""
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction
from itertools import chain, combinations
from graphlib import CycleError, TopologicalSorter


def quotient(rows, blocks):
    owner = {letter: block for block in blocks for letter in block}
    dag = {block: set() for block in blocks}
    for row in rows:
        for first, second in zip(row, row[1:]):
            dag[owner[first]].add(owner[second])
    return dag


def acyclic(dag):
    try:
        # TopologicalSorter interprets edges in reverse. Cycles are invariant.
        list(TopologicalSorter(dag).static_order())
        return True
    except CycleError:
        return False


def contract(blocks, edges):
    image = {block: block for block in blocks}
    for left, right in edges:
        target = tuple(sorted(left + right))
        image[left] = target
        image[right] = target
    return tuple(sorted(set(image.values())))


def reachable(graph_and_source):
    dag, source = graph_and_source
    seen = set()
    stack = list(dag[source])
    while stack:
        dst = stack.pop()
        if dst in seen:
            continue
        seen.add(dst)
        stack.extend(dag[dst] - seen)
    return source, seen


def score(terms, left, right):
    numerator = denominator = 0
    for x in left:
        for y in right:
            n, d = terms.get(tuple(sorted((x, y))), (0, 0))
            numerator += n
            denominator += d
    if not denominator:
        return float("inf") if numerator > 0 else None
    return Fraction(numerator) / denominator


def by_priority(candidates):
    return sorted(candidates, key=lambda item: (-item[0], item[1], item[2]))


def batch_graph(pairs, reach):
    return {a: {b for b in pairs if any(y in reach[x] for x in a for y in b)}
            for a in pairs}


def batch_prefix(scored, reach):
    """Largest batch ending at a priority change, or the first single move."""
    assert scored
    pairs = tuple((x, y) for _, x, y in scored)
    cut = [0]
    seen = set()
    for rank, (priority, left, right) in enumerate(scored, start=1):
        if left in seen or right in seen:
            break
        seen.update((left, right))
        if rank == len(scored) or priority > scored[rank][0]:
            cut.append(rank)
    lo, hi = 0, len(cut)
    while lo + 1 < hi:
        mid = (lo + hi) // 2
        if acyclic(batch_graph(pairs[:cut[mid]], reach)):
            lo = mid
        else:
            hi = mid
    return pairs[:max(1, cut[lo])]


def balanced_chunks(items, workers):
    size = max(1, (len(items) + workers - 1) // workers)
    return (items[i:i + size] for i in range(0, len(items), size))


def reach_job(args):
    dag, sources = args
    return [reachable((dag, source)) for source in sources]


def score_job(args):
    terms, pairs = args
    return [(score(terms, x, y), x, y) for x, y in pairs]


def batch_loop(rows, terms, threshold, blocks, pool, workers):
    # This reference recomputes the round snapshot. The paper also gives
    # constant-size aggregate updates across rounds.
    trace = []
    widths = []
    mapper = map if pool is None else pool.map
    while True:
        dag = quotient(rows, blocks)
        reach = dict(chain.from_iterable(mapper(reach_job, (
            (dag, group) for group in balanced_chunks(blocks, workers)
        ))))
        live_pairs = tuple((x, y) for x, y in combinations(blocks, 2)
                           if y not in reach[x] and x not in reach[y])
        scored_groups = mapper(score_job, (
            (terms, group) for group in balanced_chunks(live_pairs, workers)
        ))
        scored = by_priority(item for item in chain.from_iterable(scored_groups)
                             if item[0] is not None and item[0] >= threshold)
        if not scored:
            return blocks, tuple(trace), tuple(widths)
        pairs = batch_prefix(scored, reach)
        widths.append(len(pairs))
        trace.extend(pairs)
        blocks = contract(blocks, pairs)


def initial_blocks(rows, initial):
    if initial is None:
        return tuple(sorted((residue,) for row in rows for residue in row))
    return tuple(sorted(tuple(sorted(block)) for block in initial))


def parallel_anneal(rows, terms, threshold=1, workers=1, initial=None):
    blocks = initial_blocks(rows, initial)
    if workers < 2:
        return batch_loop(rows, terms, threshold, blocks, None, 1)
    with ProcessPoolExecutor(max_workers=workers) as pool:
        return batch_loop(rows, terms, threshold, blocks, pool, workers)


def sequential_anneal(rows, terms, threshold=1, initial=None):
    """Recompute quotient feasibility per candidate, including genuine loops."""
    blocks = initial_blocks(rows, initial)
    trace = []
    while True:
        feasible = []
        for x, y in combinations(blocks, 2):
            priority = score(terms, x, y)
            if priority is None or priority < threshold:
                continue
            move = (x, y)
            contracted = contract(blocks, (move,))
            if acyclic(quotient(rows, contracted)):
                feasible.append((priority, move, contracted))
        if not feasible:
            return blocks, tuple(trace)
        _, move, blocks = min(feasible, key=lambda item: (-item[0], item[1]))
        trace.append(move)
