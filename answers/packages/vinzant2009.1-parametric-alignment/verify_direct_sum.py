"""Finite witnesses for the same-alphabet direct sum. Uses only Python 3."""
from collections import Counter
from itertools import combinations, product
from random import Random

from verify import wlcs


def nondominated(vectors):
    return {v for v in vectors if not any(
        u != v and all(i >= j for i, j in zip(u, v)) for u in vectors)}


def counts(word):
    return tuple(word.count(a) for a in "ACGT")


def all_subsequences(word):
    words = {""}
    for a in word:
        words |= {v + a for v in words}
    return words


def dna_frontier():
    x, y = "ATACTCGT", "TAATCCTG"
    common = all_subsequences(x) & all_subsequences(y)
    actual = nondominated({counts(s) for s in common})
    expected = {counts(a + "A" + c + "C" + g) for a, c, g in product("AT", "CT", "GT")}
    assert actual == expected and len(actual) == 8
    return len(actual)


def off_diagonal_prefixes(word):
    """Entry r gives the largest diagonal-free self-matching of word[:r]."""
    n = len(word)
    row = [0] * (n + 1)
    optimum = [0]
    for i, a in enumerate(word, 1):
        previous, row = row, [0]
        for j, b in enumerate(word, 1):
            value = max(previous[j], row[-1])
            if i != j and a == b:
                value = max(value, 1 + previous[j - 1])
            row.append(value)
        optimum.append(row[i])
    return optimum


def certify_cuts(chunks, sizes, alphabet):
    """Check the charging inequality on every candidate pair of consecutive
    anchors surrounding multiple blocks. Guard coordinates are one-based.
    Virtual endpoint anchors sit at 0 and len(guard)+1.
    """
    guard = "".join(chunks)
    block_positions = [0]
    for gap in chunks:
        block_positions.append(block_positions[-1] + len(gap))
    assert len(block_positions) == len(sizes)
    checked = 0
    for a, b in combinations(alphabet, 2):
        for left in range(len(guard) + 1):
            crowded = []
            for right in range(left + 1, len(guard) + 2):
                enclosed = [n for p, n in zip(block_positions, sizes) if left <= p < right]
                if len(enclosed) >= 2:
                    crowded.append((right, sum(enclosed)))
            if not crowded:
                continue
            suffix = guard[left:]
            projected = "".join(c for c in suffix if c in (a, b))
            optimum = off_diagonal_prefixes(projected)
            for right, size in crowded:
                interval = guard[left:right - 1]
                length = interval.count(a) + interval.count(b)
                if length - optimum[length] < 2 * size:
                    raise AssertionError((left, right, a, b, size, length - optimum[length]))
                checked += 1
    return checked


def dna_tile_check():
    rng = Random(295)
    alphabet = "ACGT"
    bits = [rng.randrange(2) for _ in range(42)]
    guard = "".join(alphabet[::-1] if bit else alphabet for bit in bits)
    shapes = []
    for a, b in combinations(alphabet, 2):
        shapes.append("".join("0" if c == a else "1" for c in guard if c in (a, b)))
    assert len(set(shapes)) == 1
    return certify_cuts([guard], [2, 2], alphabet)


def binary_msa():
    # Small verified guards for three two-letter blocks. The finite test
    # inspects exactly the intervals that could enclose multiple blocks.
    rng = Random(754)
    chunks = ["".join(rng.choice("AC") for _ in range(90)) for _ in range(2)]
    checked = certify_cuts(chunks, [2, 2, 2], "AC")
    patterns = list(product((0, 1), repeat=3))

    def join(parts):
        return parts[0] + chunks[0] + parts[1] + chunks[1] + parts[2]

    rows = [join(["CA" if bit else "AC" for bit in bits]) for bits in patterns]
    assert len(set(rows)) == 8 and all(Counter(r) == Counter(rows[0]) for r in rows)
    scores = 0
    for w in ({"A": 1, "C": 100}, {"A": 100, "C": 1}, {"A": 1, "C": 1}):
        local = ("-AC", "CA-") if w["A"] >= w["C"] else ("AC-", "-CA")
        alignments = [join([local[bit] for bit in bits]) for bits in patterns]
        assert [s.replace("-", "") for s in alignments] == rows
        for i, j in combinations(range(8), 2):
            score = sum(w[a] for a, b in zip(alignments[i], alignments[j]) if a == b != "-")
            assert score == wlcs(rows[i], rows[j], w)
            scores += 1
    return checked, scores


if __name__ == "__main__":
    print(f"Eight-base DNA pair: {dna_frontier()} exact maximal count vectors.")
    print(f"DNA orientation guard: all {dna_tile_check()} nucleotide pairs certified.")
    intervals, scores = binary_msa()
    print(f"Binary guard: {intervals} crowded intervals certified.")
    print(f"Eight distinct rows: {scores} pairwise optimum scores independently verified.")
