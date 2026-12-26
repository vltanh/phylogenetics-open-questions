# Certifying global–local agreement forests after a matched edge cut

This partial answer to `bordewich2020.18` computes the capacity of every matched global cut in two rooted binary trees. A packing of conflicting triplet hulls provides a lower bound. The solver finds the minimum among local pendant cuts that retain all markers. When a feasible cut count equals the packing bound, it certifies unrestricted optimality for both maximum agreement forests and maximum acyclic agreement forests. Search over unmatched global edges and arbitrary internal local cuts remains open.

[Manuscript](docs/paper.pdf) · [TeX](docs/paper.tex) · [Standalone archive](submission.zip) · [Archive checksum](submission.sha256)

## Run the solver

Supply two rooted binary Newick trees on separate lines, using distinct positive integer leaf labels and no branch lengths. PACE comment lines are accepted. The solver and certificate checker use Python 3.10 or later.

```sh
python3 algorithm/solver.py example.nw --shared-edge -l 2 > result.json
python3 algorithm/certificate.py example.nw result.json 2
python3 algorithm/solver.py example.nw -g 2 -l 1 --pool 1 4 7
```

The first mode tries at most one matched global edge at any proper shared clade. The last mode tries up to two common singleton global cuts from the supplied pool. Use `--exact-g` to require the requested global count. A null witness means the selected pendant-local search found no solution. If every candidate was excluded by capacity in matched-edge mode, the same bound rules out arbitrary local edges for that global restriction.

## Formalization

Run `lake build` from `lean/` with the pinned toolchain and Mathlib revision. Lean proves triplet hull packing–hitting duality, lower bounds and capacity exclusions, the one-label exposure criterion, additivity of local minima, acyclic grafting when both reduced backbones agree, and an exact nine-leaf comb optimum. The manuscript gives the all-edge sensitivity formulas, the implicit postorder algorithm, the quotient assembly argument and the arbitrary-size comb family.

Check the bundle with `sha256sum -c submission.sha256`. After extracting it, run `sha256sum -c MANIFEST.sha256` from the package directory. Rebuild it with `python3 checks/package.py`.
