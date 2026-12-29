"""Small exhaustive checks of the two-guard selector with an exact LCS oracle."""

from functools import cache
from itertools import product


def lcs_length(words):
    """Match the next chosen letter at its earliest feasible index in each word."""
    alphabet = sorted(set.intersection(*(set(word) for word in words)))
    tables = []
    for word in words:
        table = [[-1] * len(alphabet)]
        for pos in range(len(word) - 1, -1, -1):
            row = table[-1].copy()
            if word[pos] in alphabet:
                row[alphabet.index(word[pos])] = pos + 1
            table.append(row)
        tables.append(table[::-1])

    @cache
    def solve(positions):
        best = 0
        for letter in range(len(alphabet)):
            ends = tuple(table[pos][letter] for table, pos in zip(tables, positions))
            if -1 not in ends:
                best = max(best, 1 + solve(ends))
        return best

    return solve((0,) * len(words))


def check_selector(lists, low):
    k = len(lists)
    size = len(lists[0])
    max_length = max(len(word) for row in lists for word in row)
    guard = k * max_length
    cycles = (k - 1) * (size - 1) * max_length + 1
    inputs = []
    for i, row in enumerate(lists):
        blocks = ['<' * guard + word + '>' * guard for word in row]
        sequence = blocks * cycles
        if i:
            sequence += blocks[:size - 1]
        inputs.append(''.join(sequence))

    scores = [lcs_length(words) for words in product(*lists)]
    assert min(scores) >= low
    baseline = cycles * size * (2 * guard + low)
    score = lcs_length(inputs)
    assert (score >= baseline + cycles) == (max(scores) > low)
    return score - baseline


if __name__ == '__main__':
    count = 0
    for k in (2, 3):
        for lists in product(product('ab', repeat=2), repeat=k):
            check_selector(lists, 0)
            count += 1
    # All isolated triples score one. A crossing gains another payload match.
    crossing = (('ab', 'ab'), ('aa', 'bb'), ('aba', 'aba'))
    assert check_selector(crossing, 1) == 1
    print(f'Passed {count} exhaustive singleton-payload instances and the crossing example.')
