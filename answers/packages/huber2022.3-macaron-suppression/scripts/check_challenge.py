"""Generate or compare the Mathlib-only Challenge with the definitions in the library."""
import argparse
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
PACKAGE = ROOT / "lean/palomar/MacaronSuppression"

def section(file, start, stop):
    data = file.read_text()
    return data[data.index(start):data.index(stop,data.index(start))].rstrip() + "\n"

def challenge():
    split = ROOT.parent / "huber2022.1-level-two-distance-reconstruction/SplitFilter.lean"
    level = section(split, "abbrev Matrix", "def gp") + "\n" + section(split,"def BridgeTest","def Filter")
    limb = section(ROOT/"lean/LimbDecoder.lean", "/-- The ordered pairs", "theorem limb2_le")
    transfer = ROOT/"lean/SplitTransfer.lean"
    local = section(transfer,"def leafMatrix", "/-- A quartet") + "\n" + section(transfer,"structure LocalChart","/-- Completeness")
    new = section(ROOT/"lean/RecoveryData.lean","namespace Recovery","end Recovery")
    head = """module
public import Mathlib

/-! # Macaron suppression from shortest inter-taxon distances

The mathematical claims below concern a finite incidence-chart model. Cores
are indexed by K and can have different rooted split families. An atlas
specifies the true-edge inequalities and the intrinsic, single-node metric
test (the field LocalChart.isolated). The latter specializes the reduced split
criterion of Huber et al., Theorem 2. Endpoint witnesses give off-diagonal
arm additivity at a junction or an intrinsic pair of distinct nearby ports.
These assumptions describe the geometry, while the recovery functions use
only the taxon matrix and representative choices indexed by the measured
shores. The last theorem assumes the published reduced uniqueness criterion.
The paper relates these charts to label-preserving graph isomorphism classes. -/

@[expose] public section
namespace LevelTwo
variable {X : Type*} [Fintype X] [DecidableEq X]
"""
    with_scopes = (head + level + "\nend LevelTwo\n\nnamespace Macaron\nopen Finset LevelTwo\n"
        + "section\nvariable {I : Type*} [Fintype I] [DecidableEq I]\n\n"
        + limb + "end\n\nsection\nvariable {X I : Type*} [DecidableEq X] [DecidableEq I]\n\n" + local + "end\n\n"
        + new + "end Recovery\nend Macaron\n\n")
    wrappers = (PACKAGE/"Solution.lean").read_text().split("namespace MacaronChallenge\n",1)[1]
    wrappers = re.sub(r"  exact Macaron\.Recovery\.[^\n]+", "  sorry", wrappers)
    return with_scopes + "namespace MacaronChallenge\n" + wrappers

if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write', action='store_true')
    args = parser.parse_args()
    path = PACKAGE / "Challenge.lean"
    if args.write:
        path.write_text(challenge())
    elif path.read_text() != challenge():
        raise SystemExit('Challenge differs from the library or theorem signatures')
    else:
        print('Challenge definitions and three theorem statements match the library')
