"""Exact bounded-block inversion medians and independent small-instance comparisons."""

from collections import deque
from dataclasses import dataclass
from functools import lru_cache
from itertools import combinations, permutations, product
from random import Random

Genome = tuple[int, ...]


def invert(genome: Genome, start: int, end: int) -> Genome:
    """Reverse and negate the half-open interval [start, end)."""
    return genome[:start] + tuple(-x for x in genome[start:end][::-1]) + genome[end:]


def reversal_distances(source: Genome) -> dict[Genome, int]:
    distances = {source: 0}
    queue = deque([source])
    while queue:
        genome = queue.popleft()
        for start in range(len(genome)):
            for end in range(start + 1, len(genome) + 1):
                candidate = invert(genome, start, end)
                if candidate not in distances:
                    distances[candidate] = distances[genome] + 1
                    queue.append(candidate)
    return distances


def matching(genome: Genome) -> list[int]:
    ends = [0]
    for marker in genome:
        left, right = 2 * abs(marker) - 1, 2 * abs(marker)
        ends.extend((left, right) if marker > 0 else (right, left))
    ends.append(2 * len(genome) + 1)
    mate = [0] * len(ends)
    for left, right in zip(ends[::2], ends[1::2]):
        mate[left], mate[right] = right, left
    return mate


def cycle_bound(first: list[int], second: list[int]) -> int:
    unseen = set(range(len(first)))
    cycles = 0
    while unseen:
        current = unseen.pop()
        queue = [current]
        cycles += 1
        for current in queue:
            for neighbor in (first[current], second[current]):
                if neighbor in unseen:
                    unseen.remove(neighbor)
                    queue.append(neighbor)
    return len(first) // 2 - cycles


def common_cuts(genomes: tuple[Genome, Genome, Genome]) -> list[int]:
    reference, second, third = genomes
    rank = {abs(marker): index for index, marker in enumerate(reference, 1)}
    second_max = third_max = 0
    cuts = [0]
    for index, (left, right) in enumerate(zip(second, third), 1):
        second_max = max(second_max, rank[abs(left)])
        third_max = max(third_max, rank[abs(right)])
        if second_max == third_max == index:
            cuts.append(index)
    return cuts


@lru_cache(maxsize=128)
def local_median(triple: tuple[Genome, Genome, Genome]) -> tuple[int, Genome]:
    tables = tuple(reversal_distances(genome) for genome in triple)
    return min((sum(table[state] for table in tables), state) for state in tables[0])


@dataclass(frozen=True)
class Certificate:
    genome: Genome
    cuts: tuple[int, ...]
    upper: int
    lower: int

    @property
    def gap(self) -> int:
        return self.upper - self.lower


def bounded_blocks(
    genomes: tuple[Genome, Genome, Genome], width: int
) -> Certificate | None:
    if len(genomes) != 3 or width < 1:
        raise ValueError("Provide three genomes and a positive width")
    n = len(genomes[0])
    labels = set(range(1, n + 1))
    if any(len(genome) != n or {abs(marker) for marker in genome} != labels
           for genome in genomes):
        raise ValueError("Each genome must use every marker from 1 through n exactly once")

    cuts = common_cuts(genomes)
    paths = {0: (0, 0, ())}
    for cut_index in range(1, len(cuts)):
        end = cuts[cut_index]
        best = None
        for index in range(cut_index - 1, -1, -1):
            start = cuts[index]
            if end - start > width:
                break
            if start not in paths:
                continue
            decode = [0] + [abs(marker) for marker in genomes[0][start:end]]
            encode = {marker: index for index, marker in enumerate(decode) if index}
            triple = tuple(
                tuple(encode[abs(marker)] if marker > 0 else -encode[abs(marker)]
                      for marker in genome[start:end])
                for genome in genomes
            )
            cost, median = local_median(triple)
            total = paths[start][0] + cost
            if best is None or total < best[0]:
                block = tuple(decode[marker] if marker > 0 else -decode[-marker]
                              for marker in median)
                best = (total, start, block)
        if best is not None:
            paths[end] = best
    if n not in paths:
        return None

    blocks = []
    partition = [n]
    end = n
    while end:
        _, end, block = paths[end]
        blocks.append(block)
        partition.append(end)
    candidate = tuple(marker for block in reversed(blocks) for marker in block)
    perimeter = sum(cycle_bound(a, b) for a, b in combinations(map(matching, genomes), 2))
    return Certificate(candidate, tuple(reversed(partition)), paths[n][0], (perimeter + 1) // 2)


def signed_states(n: int) -> list[Genome]:
    return [tuple(sign * x for sign, x in zip(signs, order))
            for order in permutations(range(1, n + 1))
            for signs in product((1, -1), repeat=n)]


def brute_partition_upper(genomes, width, tables):
    """Enumerate every feasible segmentation, using exact global BFS on small blocks."""
    n = len(genomes[0])
    cuts = [i for i in range(1, n)
            if all({abs(x) for x in g[:i]} == {abs(x) for x in genomes[0][:i]}
                   for g in genomes)]
    best = None
    for use in product((False, True), repeat=len(cuts)):
        path = (0,) + tuple(c for c, keep in zip(cuts, use) if keep) + (n,)
        if any(end - start > width for start, end in zip(path, path[1:])):
            continue
        # This routine minimizes independent block scores. A block has its own
        # virtual endpoints and its BFS never moves markers across these endpoints.
        total = 0
        for start, end in zip(path, path[1:]):
            if end == start:
                continue
            names = {abs(x): i for i, x in enumerate(genomes[0][start:end], 1)}
            inputs = [tuple(names[abs(x)] if x > 0 else -names[abs(x)] for x in g[start:end])
                      for g in genomes]
            local = tables[end - start]
            total += min(sum(local[g][state] for g in inputs) for state in local)
        best = total if best is None else min(best, total)
    return best


def repeated_example(copies: int) -> tuple[Genome, Genome, Genome]:
    # Three distinct length-three rearrangements around the central (1, 2, 3).
    example = ((-2, -1, 3), (1, -3, -2), (-3, -2, -1))
    return tuple(tuple(x + 4 * j if x > 0 else x - 4 * j
                       for j in range(copies)
                       for x in (pattern + (4,))) for pattern in example)


def main() -> None:
    exhaustive = random_cases = 0
    rng = Random(20261202)
    tables = {n: {state: reversal_distances(state) for state in signed_states(n)}
              for n in range(1, 5)}
    for n, table in tables.items():
        states = list(table)
        cases = (product(states, repeat=3) if n <= 2
                 else (tuple(rng.choices(states, k=3)) for _ in range(350)))
        for triple in cases:
            true_perimeter = sum(table[a][b] for a, b in combinations(triple, 2))
            optimum = min(sum(table[g][state] for g in triple) for state in states)
            for width in range(1, n + 1):
                result = bounded_blocks(triple, width)
                expected_upper = brute_partition_upper(triple, width, tables)
                if expected_upper is None:
                    assert result is None
                    continue
                assert result is not None
                true_cost = sum(table[g][result.genome] for g in triple)
                assert result.lower <= (true_perimeter + 1) // 2 <= optimum <= true_cost
                assert result.upper == expected_upper and true_cost <= result.upper
                if result.gap == 0:
                    assert true_cost == optimum
            if n <= 2:
                exhaustive += 1
            else:
                random_cases += 1
    assert bounded_blocks(((), (), ()), 1) == Certificate((), (0,), 0, 0)
    for copies in (1, 2, 10, 100, 2500, 6250):
        triple = repeated_example(copies)
        distances = [cycle_bound(a, b) for a, b in combinations(map(matching, triple), 2)]
        assert distances == [2 * copies] * 3, distances
        result = bounded_blocks(triple, 3)
        assert result is not None and result.lower == result.upper == 3 * copies, result
    print(f"Checked {exhaustive} exhaustive and {random_cases} sampled triples at every width")
    print("Replayed six certified high-divergence families up to 25,000 markers")


if __name__ == "__main__":
    main()
