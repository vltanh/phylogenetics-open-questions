#!/usr/bin/env python3
"""Exact NSB replacement Jaccards from streaming FASTA/FASTQ.

Both DNA strands are included BEFORE taking an alphabet quotient. There are
no hash collisions: the keys are exact radix-3 integers, not fingerprints.
The disk backend uses an external SQLite set with a configured page cache.
This computes raw set statistics; it does not apply NSB's evolutionary or
chance-match correction, or estimate TK4 distances.
"""
from __future__ import annotations

import argparse
from contextlib import contextmanager
from fractions import Fraction
import gzip
import json
from pathlib import Path
import sqlite3
import tempfile
from typing import Iterable, Iterator, TextIO

MERGES = ("AC", "AG", "AT", "CG")
BASE = {"A": 0, "C": 1, "G": 2, "T": 3}
COMP = (3, 2, 1, 0)
DIGITS = ((0, 0, 1, 2), (0, 1, 0, 2),
          (0, 1, 2, 0), (1, 0, 0, 2))


def sequence_chunks(handle: TextIO) -> Iterator[str | None]:
    """Yield sequence chunks and None record boundaries, without joining reads.

    Supports wrapped FASTA and wrapped FASTQ, including wrapped qualities.
    Empty FASTA records and empty FASTQ records are allowed. FASTA whitespace
    is ignored; FASTQ sequence lines are stripped at their ends. Malformed
    FASTQ raises ValueError; no successful result is emitted by the CLI.
    """
    lines = iter(handle)
    first = next((line for line in lines if line.strip()), None)
    if first is None:
        return
    if first.startswith(">"):
        yield None
        for line in lines:
            if line.startswith(">"):
                yield None
            elif line.strip() and not line.startswith(";"):
                yield "".join(line.split())
        return
    if not first.startswith("@"):
        raise ValueError("Input must be FASTA or FASTQ")
    header = first
    while header is not None:
        if not header.startswith("@"):
            raise ValueError("FASTQ record must begin with @")
        yield None
        length = 0
        for line in lines:
            if line.startswith("+"):
                break
            chunk = line.strip()
            length += len(chunk)
            yield chunk
        else:
            raise ValueError("FASTQ record is missing its + line")
        quality_length = 0
        while quality_length < length:
            try:
                quality_length += len(next(lines).rstrip("\r\n"))
            except StopIteration as exc:
                raise ValueError("FASTQ quality is truncated") from exc
        if quality_length != length:
            raise ValueError("FASTQ sequence and quality lengths differ")
        header = next(lines, None)
        # An empty FASTQ read may have an empty quality line.
        if length == 0 and header is not None and not header.strip():
            header = next(lines, None)


@contextmanager
def open_sequences(path: str):
    opener = gzip.open if path.endswith(".gz") else open
    with opener(path, "rt", encoding="ascii") as handle:
        yield sequence_chunks(handle)


def quotient_keys(chunks: Iterable[str | None], k: int) -> Iterator[tuple[int, int]]:
    """Emit (merge index, exact key), twice per merge for every valid k-window.

    Non-ACGT characters break windows. A None event breaks a record. The
    working state consists of eight O(k)-bit integers and a run counter.
    """
    if k < 1:
        raise ValueError("k must be positive")
    power = 3 ** (k - 1)
    forward, reverse = [0] * 4, [0] * 4
    run = 0
    for chunk in chunks:
        if chunk is None:
            forward, reverse, run = [0] * 4, [0] * 4, 0
            continue
        for char in chunk.upper():
            base = BASE.get(char)
            if base is None:
                forward, reverse, run = [0] * 4, [0] * 4, 0
                continue
            for index, digits in enumerate(DIGITS):
                forward[index] = forward[index] // 3 + digits[base] * power
                reverse[index] = (reverse[index] % power) * 3 + digits[COMP[base]]
            run = min(run + 1, k)
            if run == k:
                for index in range(4):
                    yield index, forward[index]
                    yield index, reverse[index]


def key_sets(chunks: Iterable[str | None], k: int) -> tuple[set[int], ...]:
    result = tuple(set() for _ in MERGES)
    for index, key in quotient_keys(chunks, k):
        result[index].add(key)
    return result


def statistics(a: int, b: int, intersection: int) -> dict:
    union = a + b - intersection
    # Empty/empty has software convention 1, made explicit in every report.
    jaccard = Fraction(intersection, union) if union else Fraction(1)
    return {"left": a, "right": b, "intersection": intersection, "union": union,
            "jaccard_exact": str(jaccard), "jaccard": float(jaccard),
            "containment_left_exact": str(Fraction(intersection, a)) if a else None,
            "containment_right_exact": str(Fraction(intersection, b)) if b else None}


def compare_sets(left: tuple[set[int], ...], right: tuple[set[int], ...]) -> dict:
    return {name: statistics(len(a), len(b), len(a & b))
            for name, a, b in zip(MERGES, left, right)}


def compare_disk(left: Iterable[str | None], right: Iterable[str | None], k: int,
                 database: str, cache_kib: int = 8192) -> dict:
    """Exact external-memory variant. database must be a new temporary file.

    SQLite's cache limit controls its page cache, not total process RSS. Keys
    are hexadecimal strings to support arbitrary k without integer overflow
    or Python's decimal-string conversion limit.
    Equality is exact; no ordering assumption on the strings is needed.
    """
    if cache_kib <= 0:
        raise ValueError("cache_kib must be positive")
    with sqlite3.connect(database) as connection:
        connection.execute(f"PRAGMA cache_size = {-cache_kib}")
        connection.execute("PRAGMA temp_store = FILE")
        connection.execute("PRAGMA journal_mode = OFF")
        for table, chunks in (("left_keys", left), ("right_keys", right)):
            connection.execute(f"CREATE TABLE {table} "
                               "(channel INTEGER, key TEXT, PRIMARY KEY(channel,key)) WITHOUT ROWID")
            connection.executemany(f"INSERT OR IGNORE INTO {table} VALUES (?, ?)",
                                   ((i, hex(v)) for i, v in quotient_keys(chunks, k)))
        result = {}
        for index, name in enumerate(MERGES):
            a = connection.execute("SELECT COUNT(*) FROM left_keys WHERE channel=?", (index,)).fetchone()[0]
            b = connection.execute("SELECT COUNT(*) FROM right_keys WHERE channel=?", (index,)).fetchone()[0]
            overlap = connection.execute(
                "SELECT COUNT(*) FROM left_keys AS a JOIN right_keys AS b "
                "ON a.channel=b.channel AND a.key=b.key WHERE a.channel=?", (index,)).fetchone()[0]
            result[name] = statistics(a, b, overlap)
        return result


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("left")
    parser.add_argument("right")
    parser.add_argument("-k", type=int, required=True)
    parser.add_argument("--disk", action="store_true", help="Use exact SQLite external sets")
    parser.add_argument("--cache-kib", type=int, default=8192)
    args = parser.parse_args()
    if args.k < 1:
        parser.error("k must be positive")
    with open_sequences(args.left) as left, open_sequences(args.right) as right:
        if args.disk:
            with tempfile.TemporaryDirectory(prefix="nsb-quotient-") as directory:
                result = compare_disk(left, right, args.k, str(Path(directory) / "keys.sqlite"), args.cache_kib)
        else:
            result = compare_sets(key_sets(left, args.k), key_sets(right, args.k))
    print(json.dumps({"k": args.k, "both_strands_before_quotient": True,
                      "empty_union_jaccard_convention": 1,
                      "statistic": "raw exact quotient-set statistics; no chance-match correction",
                      "merges": result}, indent=2))


if __name__ == "__main__":
    main()
