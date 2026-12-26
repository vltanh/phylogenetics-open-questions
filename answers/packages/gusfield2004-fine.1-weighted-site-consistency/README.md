# Weighted site consistency from a consecutive-ones ordering

**Claimed · gusfield2004-fine.1.** Gusfield, Eddhu and Langley asked for a linear-time algorithm to delete the fewest conflicting columns of a binary matrix derived on a galled tree. Asano, Evans, Uehara and Valiente reported a linear-time result in 2006. The accessible follow-up states an O(nm) bound once the conflict graph is known. We have not independently verified the complete 2006 chapter against the raw-matrix input measure, so this package does not certify a literature resolution. [Original question](https://doi.org/10.1287/ijoc.1040.0099) · [2006 author bibliography](https://www.jaist.ac.jp/~uehara/pub/books.html) · [Follow-up on constructing the conflict graph](https://bioinfo.uib.es/~cesc/recerca/publicacions/jmda-template.pdf)

The draft gives a direct algorithm for **every binary matrix whose column supports are intervals in some common row order**. This includes zero-rooted galled-tree data and matrices with pairwise-conflicting triples. From an n-by-m matrix and positive deletion costs, it finds a minimum-cost deletion set in O(nm) time for word-sized score sums. A second pass counts the optimal sets and how many retain each column, in O(nm) arithmetic operations on potentially large integers. A column is forced precisely when its retention count equals the number of optima. [Paper](docs/paper.pdf) · [TeX source](docs/paper.tex)

## Run the solver

Supply a known row order in the input JSON to run the optimization directly with Python 3. The example has three mutually conflicting columns and three optimal answers.

```sh
echo '{"matrix":[[1,0,0],[1,1,0],[1,1,1],[0,1,1],[0,0,1]],"order":[0,1,2,3,4]}' | python3 checks/site_consistency.py --count
```

For a raw matrix, build the adapter once against the pinned upstream PC-tree sources. Run these commands from this directory. The external library retains its upstream license.

```sh
scratch_dir="$HOME/.local/state/agent-scratch/site-consistency-build"
mkdir -p "$scratch_dir/pc-tree"
curl -fsSL https://codeload.github.com/N-Coder/pc-tree/tar.gz/d9d51fb312b82b30d0892e0fd99def53db8763a6 | tar xz -C "$scratch_dir/pc-tree" --strip-components=1
TMPDIR="$scratch_dir" c++ -std=c++17 -O2 -DNDEBUG -I"$scratch_dir/pc-tree/include" checks/row_order.cpp "$scratch_dir"/pc-tree/src/*.cpp -o "$scratch_dir/row_order"
python3 checks/site_consistency.py --order-tool "$scratch_dir/row_order" --count < matrix.json
python3 -B checks/verify.py --order-tool "$scratch_dir/row_order"
```

The input takes a rectangular `matrix` with zero-one entries and optional positive integer `weights` in column order. Output indices start at zero. `retained` gives one optimum, and its complement is the deletion set. The tests exhaust all 1,024 interval families on four rows and all 512 binary three-by-three matrices. They also compare 140 randomly permuted weighted instances with exhaustive enumeration. [Solver](checks/site_consistency.py) · [Checker](checks/verify.py) · [PC-tree implementation](https://github.com/N-Coder/pc-tree)

## Formalization

All **12 original targets** now pass the pinned Lean 4.37.0-rc1 build, target axiom audit, con-ron, NanoDa and Lean. The enforcing whole-library audit checks **347 public/private/generated declarations**, with only `propext`, `Classical.choice` and `Quot.sound`. Con-ron verifies 5,323 exported declarations. The three original value/count/marginal proof gaps are closed by the manuscript's longest-interval bijection and marked-context argument. [Current audit](docs/AUDIT.md) · [Source fidelity](checks/source-fidelity.json) · [Portable evidence](checks/integration-evidence) · [Verification record](checks/build-repair-verification.json)

The unchanged formal model covers recursive galls/arms, the conflict predicate, endpoint compression, the interval DP and exact counts/marginals. The disk embedding of arbitrary networks, matrix preprocessing, repeated-column expansion, recognition, imperative memoization and machine-level complexity remain justified by the manuscript and executable checks. The complete raw-matrix mathematical answer is our **Claimed** result; kernel verification applies to the stated formal core. [Lean proofs](lean/SiteConsistency/Results.lean) · [Palomar package](lean/palomar/SiteConsistency)

To reproduce from `lean/`:

```sh
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=../checks/integration-evidence/comparator-both.json
python3 scripts/sync_challenge_defs.py --check
python3 /path/to/formalize-math-paper/scripts/route_check.py check ../docs/paper_routes.tsv --all
```

The independent Challenge intentionally contains specification placeholders; the Solution imports no Challenge. The source package includes all proof modules, the paper, exact checker evidence and a deterministic source archive. No external registry submission or independent human peer review is claimed.
