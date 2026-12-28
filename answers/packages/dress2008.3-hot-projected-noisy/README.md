# Projected Noisy filtering of heads-or-tails agreement

This draft addresses [dress2008.3](../../../questions/dress2008.3.json). It forms subcolumns from the residue pairs co-aligned in both HoT orientations and applies the exact Noisy shuffle score on a common taxon cycle. The dynamic program maximizes retained shared pairs among masks that keep at most one subcolumn per intersection. Order and residue identity are preserved. The full filter's downstream phylogenetic accuracy remains open.

Run `python checks/verify.py` for exhaustive synthetic checks. To use the reference solver, pass JSON on standard input to `python checks/solver.py`. Supply rectangular alignment strings in `heads`, strings aligned in reversed sequence order in `tails`, and a permutation of zero-based row indices in `cycle`. Use `-` for gaps and provide a rational cutoff such as `"4/5"` in `cutoff`. The output contains masked rows, original zero-based residue coordinates for each retained column, exact score fractions, and total shared pair count.

See the [paper](docs/paper.pdf), [source audit](SOURCES.md), and [standalone archive](submission.zip). All seven Lean proofs remain unfinished. Lean and Comparator were deferred.

The-Anh Vu-Le directed the research. OpenAI Codex developed the draft, executable checks, and formal statements. Dress and coauthors posed the original question, and Landan and Graur introduced HoT. Apache-2.0 applies to the package.
