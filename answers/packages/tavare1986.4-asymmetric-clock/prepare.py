"""Reconstruct third-position histograms from the cited mammalian RefSeq records."""

from collections import Counter
from hashlib import sha256
from itertools import product
import json
from pathlib import Path
import re
import sys

RECORDS = {
    "ALB": ("NM_000477.7", "NM_134326.2", "NM_009654.4"),
    "AFP": ("NM_001134.3", "NM_012493.2", "NM_007423.4"),
}
BASES = "ACGT"
PATTERNS = tuple(map("".join, product(BASES, repeat=3)))
CODE = dict(zip(map("".join, product("TCAG", repeat=3)),
                "FFLLSSSSYY**CC*WLLLLPPPPHHQQRRRRIIIMTTTTNNKKSSRRVVVVAAAADDEEGGGG"))


def read(folder, acc):
    record = (folder / (acc + ".txt")).read_text()
    assert re.search(r"^VERSION\s+(\S+)", record, re.M)[1] == acc
    cds, = re.findall(r"^     CDS +([0-9]+)\.\.([0-9]+)$", record, re.M)
    start, end = map(int, cds)
    assert "/codon_start=1" in record
    dna = re.sub(r"[0-9\s]", "", record.split("\nORIGIN")[1].split("//")[0]).upper()
    coding = dna[start - 1:end]
    assert len(coding) == end - start + 1 and len(coding) % 3 == 0
    protein = "".join(CODE[coding[i:i+3]] for i in range(0, len(coding), 3))
    annotated, = re.findall(r'/translation="([^"]+)"', record)
    assert protein == "".join(annotated.split()) + "*" and "*" not in protein[:-1]
    return (protein[:-1], coding[2:-3:3],
            dict(version=acc, start=start, end=end, sha256=sha256(coding.encode()).hexdigest()))


def pair(x, y, opening):
    """Global amino-acid alignment with affine gaps. Ties prefer M, X, Y."""
    n, m = len(x), len(y)
    neg = -10**8
    def gap(k):
        return -opening - (k - 1)

    trace = [bytearray((n+1)*(m+1)) for _ in range(3)]
    prev = [(0, neg, neg)] + [(neg, neg, gap(j)) for j in range(1, m+1)]
    for i in range(1, n+1):
        row = [(neg, gap(i), neg)]
        for j in range(1, m+1):
            top, left, diag = prev[j], row[-1], prev[j-1]
            dx = (top[0]-opening, top[1]-1, top[2]-opening)
            dy = (left[0]-opening, left[1]-opening, left[2]-1)
            a, b, c = max(diag), max(dx), max(dy)
            k = i*(m+1) + j
            trace[0][k], trace[1][k], trace[2][k] = diag.index(a), dx.index(b), dy.index(c)
            row.append((a + (2 if x[i-1] == y[j-1] else -1), b, c))
        prev = row
    which = prev[-1].index(max(prev[-1]))
    i, j = n, m
    mapping = {}
    while i and j:
        state = which
        which = trace[state][i*(m+1)+j]
        if state == 0:
            mapping[i-1] = j-1
        if state != 2:
            i -= 1
        if state != 1:
            j -= 1
    return mapping


def build(folder):
    result = {}
    for gene, ids in RECORDS.items():
        data = [read(folder, a) for a in ids]
        output = dict(records=[d[2] for d in data], alignments={})
        result[gene] = output
        for anchor, opening in ((0, 8), (0, 4), (1, 8), (2, 8)):
            seq = data[anchor][0]
            maps = [pair(seq, other[0], opening) if i != anchor
                    else dict(enumerate(range(len(seq)))) for i, other in enumerate(data)]
            cols = set.intersection(*(set(d) for d in maps))
            counts = Counter("".join(data[i][1][m[j]] for i, m in enumerate(maps)) for j in cols)
            output["alignments"]["HRM"[anchor] + str(opening)] = [counts[p] for p in PATTERNS]
    return result


if __name__ == "__main__":
    print(json.dumps(build(Path(sys.argv[1])), indent=2))
