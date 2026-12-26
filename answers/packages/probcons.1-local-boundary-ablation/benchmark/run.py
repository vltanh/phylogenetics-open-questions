"""Reproduce the paired BAliBASE 3.0 RV40 boundary ablation with pinned archives."""

import argparse
from concurrent.futures import ThreadPoolExecutor
import csv
from hashlib import sha256
from pathlib import Path
import os
import shutil
import subprocess
import tarfile
from urllib.request import urlretrieve


ARCHIVES = (
    ("probcons.orig.tar.gz", "https://deb.debian.org/debian/pool/main/p/probcons/probcons_1.12.orig.tar.gz",
     "ecf3f9ab9ad47e14787c76d1c64aeea5533d4038c4be0236c00cdd79104cf383"),
    ("BAliBASE_R1-5.tar.gz", "https://bigest-icube.fr/balibase/BalibaseDownload/BAliBASE_R1-5.tar.gz",
     "5378cf4e2e0741f788a0175d4fcb78c54387102b243e8de16c5e2cafed928190"),
)


def replace_once(source, before, after):
    assert source.count(before) == 1, before
    return source.replace(before, after, 1)


def run(args, cwd, **kwargs):
    return subprocess.run(args, cwd=cwd, check=True, text=True, **kwargs)


def verified_archives(root):
    for name, url, digest in ARCHIVES:
        path = root / name
        if not path.exists():
            partial = path.with_suffix(".download")
            urlretrieve(url, partial)
            partial.rename(path)
        if sha256(path.read_bytes()).hexdigest() != digest:
            raise ValueError(f"unexpected digest for {path}")


def build(root):
    verified_archives(root)
    extracted_source = root / "probcons"
    with tarfile.open(root / "probcons.orig.tar.gz") as archive:
        archive.extractall(root, filter="data")
    shutil.copyfile(Path(__file__).with_name("BoundaryPosterior.h"),
                    extracted_source / "BoundaryPosterior.h")
    model = extracted_source / "ProbabilisticModel.h"
    model.write_text(replace_once(model.read_text(), " public:\n",
                                  ' public:\n#include "BoundaryPosterior.h"\n'))
    main = extracted_source / "Main.cc"
    source = main.read_text()
    source = replace_once(
        source,
        "VF *forward = model.ComputeForwardMatrix (seq1, seq2); assert (forward);",
        "VF *forward = enableTraining ? model.ComputeForwardMatrix(seq1, seq2) : NULL;",
    )
    source = replace_once(
        source,
        "VF *backward = model.ComputeBackwardMatrix (seq1, seq2); assert (backward);",
        "VF *backward = enableTraining ? model.ComputeBackwardMatrix(seq1, seq2) : NULL;",
    )
    source = replace_once(
        source,
        "VF *posterior = model.ComputePosteriorMatrix (seq1, seq2, *forward, *backward);",
        "VF *posterior = model.ComputeBoundaryPosteriorMatrix(seq1, seq2, LOCAL_BOUNDARY);",
    )
    main.write_text(source)
    for gap_pairs in (1, 2):
        for local in (0, 1):
            binary = root / f"pc-{gap_pairs}-{local}"
            run(["g++", "-O3", "-std=gnu++17", "-include", "cstring", "-DNDEBUG", f"-DNumInsertStates={gap_pairs}",
                 '-DVERSION="1.12"', f"-DLOCAL_BOUNDARY={local}", "Main.cc", "-o", binary],
                extracted_source)
        checker = root / f"native-check-{gap_pairs}"
        check_source = Path(__file__).resolve().parents[1] / "checks/native_check.cc"
        run(["g++", "-O2", "-std=gnu++17", "-include", "cstring",
             f"-DNumInsertStates={gap_pairs}", '-DVERSION="1.12"', "-I", extracted_source, check_source, "-o", checker],
            extracted_source)
        run([checker], extracted_source)
    with tarfile.open(root / "BAliBASE_R1-5.tar.gz") as archive:
        members = [item for item in archive.getmembers()
                   if item.name.startswith(("bb3_release/RV40/", "bb3_release/bali_score_src/"))
                   and "/expat-" not in item.name]
        archive.extractall(root, members, filter="data")
    run(["gcc", "-O2", "-std=gnu89", "-fcommon", "bali_score.c", "util.c", "init.c",
         "readxml.c", "-lexpat", "-lm", "-o", root / "bali_score"],
        root / "bb3_release/bali_score_src")


def fasta(text):
    rows = {}
    current = None
    for raw in text.splitlines():
        line = raw.strip()
        if not line:
            continue
        if line.startswith(">"):
            current = line[1:].split()[0]
            if current in rows:
                raise ValueError(f"duplicate name {current}")
            rows[current] = ""
        else:
            rows[current] += line.upper()
    return rows


def to_msf(rows):
    length = len(next(iter(rows.values())))
    assert all(len(seq) == length for seq in rows.values())
    lines = ["PileUp", f"       MSF: {length}  Type: P  Check: 0 ..", ""]
    lines.extend(f" Name: {name}  Len: {length}  Check: 0  Weight: 1.00" for name in rows)
    lines.extend(("", "//"))
    for start in range(0, length, 50):
        lines.append("")
        lines.extend(f"{name}  {seq[start:start + 50]}" for name, seq in rows.items())
    return "\n".join(lines) + "\n"


def score_job(root, job):
    path, gap_pairs, local = job
    prefix = root / "runs" / f"{path.stem}-{gap_pairs}-{local}"
    completed = run([root / f"pc-{gap_pairs}-{local}", "-c", "2", "-ir", "100", path],
                    root, capture_output=True)
    rows = fasta(completed.stdout)
    original = fasta(path.read_text())
    assert {name: seq.replace("-", "") for name, seq in rows.items()} == original, path
    test = prefix.with_suffix(".msf")
    test.write_text(to_msf(rows))
    score = run([root / "bali_score", path.with_suffix(".xml"), test], root, capture_output=True)
    summary = [line for line in score.stdout.splitlines() if line.startswith("auto ")]
    assert len(summary) == 1 and "Using core blocks" in score.stdout, score.stdout
    sp, tc = summary[0].split()[-2:]
    print(path.stem, gap_pairs, local, sp, tc, flush=True)
    return path.stem, gap_pairs, local, sp, tc


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("workspace", type=Path, help="scratch directory with room for archives and test alignments")
    parser.add_argument("output", type=Path, help="write the paired CSV to this path")
    parser.add_argument("--jobs", type=int, default=8)
    parser.add_argument("--skip-build", action="store_true", help="reuse binaries in the pinned workspace")
    args = parser.parse_args()
    root = args.workspace.resolve()
    root.mkdir(parents=True, exist_ok=True)
    (root / "runs").mkdir(exist_ok=True)
    compile_scratch = root / "cc-tmp"
    compile_scratch.mkdir(exist_ok=True)
    os.environ["TMPDIR"] = str(compile_scratch)
    if not args.skip_build:
        build(root)
    cases = sorted((root / "bb3_release/RV40").glob("*.tfa"))
    assert len(cases) == 49 and all(case.with_suffix(".xml").is_file() for case in cases)
    jobs = [(case, gaps, local) for case in cases for gaps in (1, 2) for local in (0, 1)]
    with ThreadPoolExecutor(args.jobs) as workers:
        results = list(workers.map(lambda job: score_job(root, job), jobs))
    with args.output.open("w", newline="") as stream:
        writer = csv.writer(stream, lineterminator="\n")
        writer.writerow(("family", "insertion_pairs", "local_boundary", "sp", "tc"))
        writer.writerows(results)


if __name__ == "__main__":
    main()
