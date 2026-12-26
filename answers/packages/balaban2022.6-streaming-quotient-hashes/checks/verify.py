#!/usr/bin/env python3
"""Independent literal replacement checks; no evolutionary simulation claims."""
from fractions import Fraction
import io
import itertools
from pathlib import Path
import random
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))
import nsb_stream as implementation

ALPHABET = "ACGT"
COMPLEMENT = str.maketrans("ACGT", "TGCA")


def literal(records, k, pair):
    result = set()
    for record in records:
        record = record.upper()
        for strand in (record, record.translate(COMPLEMENT)[::-1]):
            for start in range(len(strand) - k + 1):
                word = strand[start:start + k]
                if set(word) <= set(ALPHABET):
                    result.add(word.replace(pair[0], pair[1]))
    return result


def encoded_literal(records, k, pair):
    # Derive the three-symbol alphabet from the literal output, independently
    # of the implementation's digit table.
    letters = [pair[1]] + [char for char in ALPHABET if char not in pair]
    ranks = {char: i for i, char in enumerate(letters)}
    return {sum(ranks[char] * 3**i for i, char in enumerate(word))
            for word in literal(records, k, pair)}


def chunks(records):
    for record in records:
        yield None
        yield record


def check_records(records, k):
    actual = implementation.key_sets(chunks(records), k)
    for channel, pair in enumerate(implementation.MERGES):
        assert actual[channel] == encoded_literal(records, k, pair), (records, k, pair)
    return actual


def main():
    exhaustive = 0
    for n in range(7):
        for word in map("".join, itertools.product(ALPHABET, repeat=n)):
            for k in range(1, min(5, n + 2)):
                check_records([word], k)
                exhaustive += 1
    rng = random.Random(20261129)
    pairs = 0
    for _ in range(200):
        records = ["".join(rng.choice("ACGTNacgt-") for _ in range(rng.randrange(0, 120)))
                   for _ in range(rng.randrange(1, 8))]
        other = ["".join(rng.choice("ACGTN") for _ in range(rng.randrange(0, 120)))
                 for _ in range(rng.randrange(1, 8))]
        k = rng.randrange(1, 45)
        left, right = check_records(records, k), check_records(other, k)
        result = implementation.compare_sets(left, right)
        for pair in implementation.MERGES:
            a, b = literal(records, k, pair), literal(other, k, pair)
            expected = Fraction(len(a & b), len(a | b)) if a | b else Fraction(1)
            assert result[pair]["jaccard_exact"] == str(expected)
        midpoint = len(records) // 2
        first = implementation.key_sets(chunks(records[:midpoint]), k)
        second = implementation.key_sets(chunks(records[midpoint:]), k)
        assert all(a | b == c for a, b, c in zip(first, second, left))
        pairs += 1
    # Cross-line windows, separate records, invalid bases, and wrapped qualities.
    fasta = ">one\nAC\nGT\n>empty\n>two\nac N gt\n"
    fastq = "@one\nAC\nGT\n+\n@@\n!!\n@two\nACNGT\n+two\n!!!!!\n"
    for document in (fasta, fastq):
        parsed = implementation.key_sets(implementation.sequence_chunks(io.StringIO(document)), 3)
        assert parsed == implementation.key_sets(chunks(["ACGT", "ACNGT"]), 3)
    for broken in ("@r\nAC\n", "@r\nAC\n+\n!\n", "@r\nA\n+\n!!\n", "ACGT\n"):
        try:
            list(implementation.sequence_chunks(io.StringIO(broken)))
        except ValueError:
            pass
        else:
            raise AssertionError("Malformed input accepted")
    # Long-k exactness, including k beyond the upstream 64-bit representation.
    check_records(["ACGT" * 40, "A" * 150, "T" * 150], 101)
    disk_cases = 0
    with tempfile.TemporaryDirectory() as directory:
        for k in (1, 3, 31, 101):
            a, b = ["ACGT" * 40, "ACNGT"], ["ATGC" * 40, "CAAC"]
            actual = implementation.compare_disk(chunks(a), chunks(b), k,
                        str(Path(directory) / f"{k}.sqlite"), cache_kib=256)
            expected = implementation.compare_sets(check_records(a, k), check_records(b, k))
            assert actual == expected
            disk_cases += 1
        # Exceeds Python's default limit on decimal conversion of large ints.
        a, b, k = ["A" * 10000], ["C" * 10000], 10000
        actual = implementation.compare_disk(chunks(a), chunks(b), k,
                    str(Path(directory) / "large.sqlite"), cache_kib=256)
        expected = implementation.compare_sets(implementation.key_sets(chunks(a), k),
                                               implementation.key_sets(chunks(b), k))
        assert actual == expected
        disk_cases += 1
    # A->C: canonicalizing the DNA strand first gives J=1 instead of 1/3.
    source_a, source_c = literal(["A"], 1, "AC"), literal(["C"], 1, "AC")
    assert Fraction(len(source_a & source_c), len(source_a | source_c)) == Fraction(1, 3)
    assert {"A".replace("A", "C")} == {"C".replace("A", "C")}
    print(f"PASS: {exhaustive} exhaustive word/k cases, {pairs} random record-pair cases, "
          f"4 parser failures, wrapped FASTA/FASTQ, long k=101 and k=10000, {disk_cases} disk comparisons, "
          "record merge equality, strand counterexample")


if __name__ == "__main__":
    main()
