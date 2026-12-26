"""Compare the independent control executable against the recorded audit outputs."""
import argparse
import csv
import hashlib
from pathlib import Path
import subprocess
from evaluate import CASES, inputs


def run(binary, directory, ledger):
    with ledger.open() as stream:
        rows = list(csv.DictReader(stream))
    directory.mkdir(parents=True, exist_ok=False)
    for i, case in enumerate(CASES):
        folder = directory / f"case{i}"
        folder.mkdir()
        inputs(folder, *case)
        output = folder / "control.fa"
        cmd = [str(binary), "add", "--threads", "2", "-i", str(folder / "fragments.fa"),
               "-b", str(folder / "backbone.fa"), "-t", str(folder / "guide.nwk"),
               "-e", str(folder / "models"), "-o", str(output)]
        with (folder / "stdout.log").open("x") as out:
            subprocess.run(cmd, stdout=out, stderr=subprocess.STDOUT, check=True)
        reference = {r["audit"] for r in rows if tuple(int(r[k]) for k in
                     ("seed", "size", "queries", "width")) == case[:4] and float(r["noise"]) == case[4]}
        assert {hashlib.sha256(output.read_bytes()).hexdigest()} == reference
        print(folder.name, "agrees with the reference", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary", type=Path)
    parser.add_argument("directory", type=Path)
    parser.add_argument("--ledger", type=Path, default=Path(__file__).with_name("timings.csv"))
    args = parser.parse_args()
    run(args.binary, args.directory, args.ledger)
