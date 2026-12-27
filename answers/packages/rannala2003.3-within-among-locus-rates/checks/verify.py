"""Check joint locus rates and site-rate shapes in a strict-clock BPP run."""

import argparse
import csv
from decimal import Decimal
import math
from pathlib import Path
import shutil
import subprocess
import tempfile


def trace(path):
    with path.open(newline="") as stream:
        return list(csv.DictReader(stream, delimiter="\t"))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("bpp", type=Path, help="path to the pinned BPP executable")
    parser.add_argument("scratch", type=Path, help="existing disk-backed scratch directory")
    args = parser.parse_args()
    here = Path(__file__).resolve().parent
    with tempfile.TemporaryDirectory(dir=args.scratch) as directory:
        workspace = Path(directory)
        for name in ("fixed.ctl", "synthetic.phy", "map.txt"):
            shutil.copyfile(here / name, workspace / name)
        result = subprocess.run([args.bpp.resolve(), "--cfile", "fixed.ctl"], cwd=workspace,
                                text=True, capture_output=True, check=True, timeout=60)
        assert "bpp v4.8.7" in result.stdout
        mcmc = trace(workspace / "joint.mcmc.txt")
        first = trace(workspace / "joint.locus_1_params_sample.txt")
        second = trace(workspace / "joint.locus_2_params_sample.txt")

    assert len(mcmc) == len(first) == len(second) == 120
    assert all(math.isfinite(float(row["lnL"])) for row in mcmc)
    assert len({row["lnL"] for row in mcmc}) > 1
    assert any(name.startswith("theta:") for name in mcmc[0])
    assert any(name.startswith("tau:") for name in mcmc[0])

    mean_rates = [[Decimal(row[f"mu_{i}"]) for row in locus]
                  for i, locus in enumerate((first, second), start=1)]
    shapes = [[Decimal(row["alpha"]) for row in locus] for locus in (first, second)]
    for draws in mean_rates + shapes:
        assert all(draw > 0 for draw in draws)
        assert len(set(draws)) > 1
    assert mean_rates[0] != mean_rates[1] and shapes[0] != shapes[1]
    for mu1, mu2 in zip(*mean_rates):
        assert abs(mu1 + mu2 - 2) <= Decimal("0.000001")  # trace precision
    print("Both locus rates and both site-rate shapes changed across 120 draws.")
    print("The locus rates sum to 2 in every draw, up to output rounding.")
    print("The joint MCMC sampled divergence and population parameters with a finite, changing sequence likelihood.")


if __name__ == "__main__":
    main()
