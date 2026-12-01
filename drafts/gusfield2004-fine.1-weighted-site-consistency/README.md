# Weighted site consistency from a consecutive-ones ordering

**Literature and Claimed · gusfield2004-fine.1.** Gusfield, Eddhu and Langley asked for a linear-time algorithm to delete the fewest conflicting columns of a binary matrix derived on a galled tree. Asano, Evans, Uehara and Valiente reported a linear-time result in 2006. Their collaborators subsequently describe the supplied conflict graph as a separate input to that bound. [Original question](https://doi.org/10.1287/ijoc.1040.0099) · [2006 author bibliography](https://www.jaist.ac.jp/~uehara/pub/books.html) · [Follow-up on constructing the conflict graph](https://bioinfo.uib.es/~cesc/recerca/publicacions/jmda-template.pdf)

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

Twelve uncompiled Lean targets cover the gall-arm interval argument, the conflict predicate, endpoint compression, optimality and counting recurrences, the per-column counts, and the table-size inequality. Nine targets have proof scripts. Three direct obligations remain for the optimum recurrence, the count recurrence, and the inclusion counts. The paper proves those three. The library models galls by their arms and attached subtrees. The PC-tree implementation and its recognition cost are external to Lean. [Lean draft](lean/SiteConsistency/Results.lean) · [Palomar package](lean/palomar/SiteConsistency)
