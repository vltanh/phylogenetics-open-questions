"""Replay the scoring batches of the benchmark independently through HMMER."""
import argparse
import csv
import json
from math import fsum, isclose
from pathlib import Path
import subprocess
import sys

from evaluate import read
from report import PANELS, MODES


def replay(path, n, q, noise, seed, writer):
    seqs = list(read(path / "fragments.fa").items())
    assert [name for name, _ in seqs] == [f"q{i}" for i in range(q)]
    for b, d in MODES:
        run = path / f"audit_{b}_{d}"
        models = run / "models"
        metadata = json.loads((models / "melt.json").read_text())["metadata"]
        sizes = [hi - lo for lo, hi in (m["sequence_range"] for m in metadata)]
        h = len(sizes)
        chosen = [[(i, s) for i, s in r] for r in json.loads((run / "selected.json").read_text())]
        reports = [{} for _ in seqs]
        routes = json.loads((run / "routes.json").read_text()) if b else [range(h)] * q
        assert len(chosen) == len(routes) == q
        for lo in range(0, q, 400):
            chunk = range(lo, min(lo + 400, q))
            for i in range(h):
                indices = {j for j in chunk if i in routes[j]}
                if not indices:
                    continue
                data = "".join(f">{seqs[j][0]}\n{seqs[j][1]}\n" for j in sorted(indices))
                cmd = ["hmmsearch", "--cpu", "0", "--max", "--noali", "-E", "999999999",
                       "--tblout", "/dev/stdout", "-o", "/dev/null"]
                if b:
                    cmd += ["-Z", str(len(chunk))]
                out = subprocess.run(cmd + [str(models / f"subsets/{i}.hmm"), "-"], text=True,
                                     input=data, check=True, stdout=subprocess.PIPE).stdout
                for line in out.splitlines():
                    if line.startswith("#") or not line:
                        continue
                    fields = line.split()
                    j = int(fields[0].removeprefix("q"))
                    assert j in indices and i not in reports[j]
                    reports[j][i] = float(fields[5])
        if not b:
            full, reference = reports, [dict(r) for r in chosen]
        for report, row, original, route in zip(reports, chosen, full, routes):
            assert report == {i: s for i, s in original.items() if i in route}
            mass = {i: sizes[i] * 2.0 ** bit for i, bit in report.items()}
            selected = dict(row)
            assert len(row) == len(selected) == min(10, len(mass))
            assert set(selected) <= set(route)
            for i, adjusted in row:
                assert isclose(adjusted, mass[i] / fsum(mass.values()), rel_tol=1e-12)
            for j in set(mass) - set(selected):
                assert all(mass[i] >= mass[j] or isclose(mass[i], mass[j], rel_tol=1e-12)
                           for i in selected)
        lost = [fsum(s for i, s in t.items() if i not in dict(u)) for t, u in zip(reference, chosen)]
        writer.writerow([n, q, noise, seed, b, d, sum(map(len, reports)), sum(map(len, reference)),
                         sum(len(set(t) & set(dict(u))) for t, u in zip(reference, chosen)),
                         f"{fsum(lost) / q:.12g}", f"{max(lost):.12g}"])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    args = parser.parse_args()
    out = csv.writer(sys.stdout, lineterminator="\n")
    out.writerow("size queries noise seed budget minimum reports full_hits retained mean_lost max_lost".split())
    index = 0
    for n, q, noise, seeds in PANELS:
        for seed in seeds:
            replay(args.directory / f"case{index}", n, q, noise, seed, out)
            sys.stdout.flush()
            index += 1
