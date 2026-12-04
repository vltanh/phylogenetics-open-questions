"""Replay the pinned SimPhy release and compare zero-rate conditional root ages."""

from argparse import ArgumentParser
from hashlib import sha256
from math import sqrt
from pathlib import Path
from random import Random
from statistics import mean, variance
from tempfile import TemporaryDirectory
import json
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from simphy_schedule import convert, locus_tree
from structured_arg import Demography, sample_conditional


NATIVE_SHA256 = "e124de1cc137c4d98427891bbe8c1186fddd94daf29f3939fb1c6b09168629b6"


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("binary", type=Path)
    parser.add_argument("--scratch", type=Path, required=True)
    parser.add_argument("--families", type=int, default=6000)
    args = parser.parse_args()
    binary = args.binary.resolve()
    assert sha256(binary.read_bytes()).hexdigest() == NATIVE_SHA256
    with TemporaryDirectory(dir=args.scratch) as scratch:
        subprocess.run([
            str(binary), "-RS", "1", "-RL", "f:1", "-RG", str(args.families),
            "-S", "((A:8,B:8):12,(C:8,D:8):12);", "-SP", "f:3", "-SI", "f:2",
            "-SU", "f:1", "-LB", "f:0.08", "-LD", "f:0", "-OM", "1", "-OL", "1",
            "-ON", "1", "-OT", "0", "-CS", "1957", "-O", "native", "-V", "0",
        ], cwd=scratch, check=True, capture_output=True)
        files = Path(scratch) / "native/1"
        fixture = (ROOT / "examples/native-locus.trees").read_text()
        assert fixture == (files / "l_trees.trees").read_text()
        assert (ROOT / "examples/native-daughters.out").read_text() == (files / "bounded_locus_subtrees.out").read_text()
        native = [locus_tree(line).height for line in (files / "g_trees1.trees").read_text().splitlines()]
    reference = Demography.load(convert(locus_tree(fixture), ("A_2", "3"), 1, 2, 1 / 3, 0))
    rng = Random(337)
    companion = []
    for _ in native:
        result = sample_conditional(reference, rng, trace=False)
        companion.append(result["genealogy_nodes"][result["site_roots"][0]]["time"])
    standard_error = sqrt((variance(native) + variance(companion)) / len(native))
    z = abs(mean(native) - mean(companion)) / standard_error
    assert z < 4
    print(json.dumps({"native_gene_trees": len(native), "companion_gene_trees": len(companion),
                      "native_root_age_mean": mean(native), "companion_root_age_mean": mean(companion),
                      "difference_in_standard_errors": z}, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
