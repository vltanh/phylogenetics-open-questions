# Finite-taxon safety radii for balanced SPR

[Question](../../../questions/warnow2017.1.json) · [Paper](docs/paper.pdf) · [Proof map](docs/FORMALIZATION.md) · [Prior work](RESEARCH.md)

For exact balanced subtree prune and regraft (BSPR) from an arbitrary starting tree, the safety radius is one half for four through twelve taxa. For each fixed larger size, combining the gains of opposite sibling joins yields a lower bound strictly greater than one third. The sharp uniform bound and the exact arbitrary-start radius from thirteen taxa onward remain open.

The radius of an exact pipeline initialized by GreedyBME, NJ or BIONJ is one half for every size. This conclusion uses the published recovery theorems for those initializers and the global balanced minimum evolution objective.

## Verification

Use Python, the pinned Lean toolchain and a C++20 compiler. Run these commands from the package directory.

```sh
python3 checks/package.py --check
(cd lean && lake build)
python3 checks/comparator.py
python3 checks/verify.py
mkdir -p "$HOME/.local/state/agent-scratch"
work=$(mktemp -d -p "$HOME/.local/state/agent-scratch")
TMPDIR="$work" g++ -std=c++20 -O3 -fopenmp checks/cuts.cpp -o "$work/bspr-cuts"
OMP_NUM_THREADS=8 "$work/bspr-cuts"
```

The [Python checker](checks/verify.py) generates the labeled current trees against each true shape through nine taxa. It checks path gains, opposite signs and sharpness by rational arithmetic. The [C++ checker](checks/cuts.cpp) fixes each current shape and enumerates the labeled truths through twelve taxa. It checks the scaled integer cut gain for an improving move on every wrong tree. Its optional argument sets the largest taxon count. Omit `-fopenmp` for a serial run.

The [Lean audit](lean/scripts/Audit.lean) checks the library and Solution, including private and generated declarations. [Comparator](lean/palomar/BSPRRadius/comparator.json) compares the independent Challenge to the Solution using the Lean kernel, NanoDa and verified con-ron.
