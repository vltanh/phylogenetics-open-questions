"""Replay initializer call counts and accepted lists in a diagnostic copy of FastTree 1.0.0."""

from argparse import ArgumentParser
from hashlib import sha256
from pathlib import Path
import re
import subprocess

from verify import balanced_groups, fasta, miss_all, short_sample, walsh


PIN = "45432d47950acdd2d468473f14307ecf78566507e0d94d6a2e955dee9d8e6458"
ENTRY = "void SetAllLeafTopHits(NJ_t *NJ, int m, /*OUT*/besthit_t **tophits) {\n"
TRANSFER = "\ttophits[closeNode] = SortSaveBestHits(besthitsNeighbor, closeNode, /*IN-SIZE*/2*m, /*OUT-SIZE*/m);\n"
EXIT = '  if (verbose>1) fprintf(stderr, "#Close neighbors among leaves:'


def diagnostic_source(source):
    assert sha256(source).hexdigest() == PIN, "FastTree 1.0.0 source checksum differs"
    text = source.decode("ascii")
    assert all(text.count(marker) == 1 for marker in (ENTRY, TRANSFER, EXIT))
    text = text.replace(ENTRY, ENTRY + "  long auditStart = seqOps;\n")
    text = text.replace(TRANSFER, TRANSFER
                        + '  fprintf(stderr,"Audit transfer %d %d",seed,closeNode);\n'
                        + '  for (int a = 0; a < m; ++a) fprintf(stderr," %d",tophits[closeNode][a].j);\n'
                        + '  fputc(\'\\n\',stderr);\n')
    return text.replace(EXIT, '  fprintf(stderr,"Audit calls %ld\\n",seqOps-auditStart);\n' + EXIT)


def replay(binary, fixture):
    rows, width = fixture
    run = subprocess.run(
        [str(binary), "-nt", "-verbose", "3", "-nni", "0", "-boot", "1"],
        input=fasta(rows, width), text=True, capture_output=True, check=True, timeout=30,
    )
    seeds = [int(s) for s in re.findall(r"^Trying seed (\d+)", run.stderr, re.M)]
    calls = int(re.search(r"^Audit calls (\d+)$", run.stderr, re.M)[1])
    transfers = [tuple(map(int, line.split()))
                 for line in re.findall(r"^Audit transfer (.*)$", run.stderr, re.M)]
    m = round(len(rows)**0.5)
    assert calls == len(rows) * len(seeds) + 2 * m * len(transfers)
    assert len(rows) == len(seeds) + len(transfers)
    return seeds, transfers


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path)
    parser.add_argument("work", type=Path, help="unused scratch directory for the diagnostic build")
    args = parser.parse_args()
    work = args.work.resolve()
    work.mkdir(parents=True)
    patched = work / "FastTree-diagnostic.c"
    patched.write_text(diagnostic_source(args.source.read_bytes()))
    binary = work / "fasttree-diagnostic"
    subprocess.run(["gcc", "-O2", "-o", str(binary), str(patched), "-lm"], check=True, timeout=90)
    for fixture in (walsh(4), walsh(6), short_sample(17, 0.75), short_sample(36, 0.75)):
        seeds, transfers = replay(binary, fixture)
        assert len(seeds) == len(fixture[0]) and not transfers
    for m in (4, 5, 6):
        seeds, transfers = replay(binary, balanced_groups(m))
        assert len(seeds) == m and len(transfers) == m*m
        seeds, transfers = replay(binary, miss_all(m))
        actual = next(hits for parent, recipient, *hits in transfers if parent == 0 and recipient == 1)
        assert seeds[0] == 0 and len(actual) == m
        assert set(actual).isdisjoint(range(2, m + 2))
    print("Native FastTree 1.0.0 calls, seed counts and inherited lists agree.")


if __name__ == "__main__":
    main()
