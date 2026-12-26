"""Reproduce exact rank residues from a separately supplied pinned source file."""

from argparse import ArgumentParser
from hashlib import sha256
from itertools import combinations
from math import isqrt
from pathlib import Path
from re import MULTILINE, findall

SNAPSHOT_SHA256 = "48b7ad872338b20fe663c7713bf3bfae5481ce50ded633cec909fd4a0c3a84e3"
PRIME = 1_000_003
RESIDUES = {10: 105295, 20: 799522, 30: 430506, 40: 303405, 50: 288668, 60: 688530}


def modular_det(matrix, modulus):
    matrix = [[v % modulus for v in row] for row in matrix]
    result = 1
    for col in range(len(matrix)):
        pivot = next((i for i in range(col, len(matrix)) if matrix[i][col]), None)
        if pivot is None:
            return 0
        if pivot != col:
            matrix[pivot], matrix[col] = matrix[col], matrix[pivot]
            result = -result
        value = matrix[col][col]
        result = (result * value) % modulus
        inverse = pow(value, -1, modulus)
        for i in range(col + 1, len(matrix)):
            factor = matrix[i][col] * inverse % modulus
            matrix[i] = [(v - factor * x) % modulus for v, x in zip(matrix[i], matrix[col])]
    return result


def check(path):
    data = path.read_bytes()
    if sha256(data).hexdigest() != SNAPSHOT_SHA256:
        raise ValueError("profile data SHA-256 differs from the pinned IQ-TREE snapshot")
    assert all(PRIME % divisor for divisor in range(2, isqrt(PRIME) + 1))
    source = data.decode()
    for k, expected in RESIDUES.items():
        profiles = []
        for i in range(1, k + 1):
            line, = findall(rf"^frequency C{k}pi{i} = (.+);$", source, flags=MULTILINE)
            fields = line.split()
            assert len(fields) == 20 and all(len(t.partition(".")[2]) == 10 for t in fields)
            profiles.append([int(t.replace(".", "")) for t in fields])
        rows = list(combinations(range(20), 2))[:k]
        minor = [[profile[a] * profile[b] for profile in profiles] for a, b in rows]
        residue = modular_det(minor, PRIME)
        assert residue == expected
        composition, = findall(rf"^model C{k} = (.+);$", source, flags=MULTILINE)
        trained = findall(rf"C{k}pi\d+:1:(0\.\d+)", composition)
        assert len(trained) == k and all(any(digit != "0" for digit in w[2:]) for w in trained)
        print(f"C{k} rank {k}, minor residue {residue}, positive tabulated weights")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path, help="pinned model/modelmixture.cpp")
    check(parser.parse_args().source)
