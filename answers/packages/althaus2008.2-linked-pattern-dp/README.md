# Exact linked-parsimony search with few column-pattern runs

The draft addresses `althaus2008.2`, which asks how to accelerate the one-recombination search of Althaus and Naujoks. It preserves the penalty for changes of parent and the requirement that the two attachment edges be distinct. The solver returns one optimal labelled network and a parent history. It uses ordered pattern runs, minimum-cost Fitch profiles, a two-tag distance test, and a cap of four taxa per complete row type.

- [Manuscript](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Exact reference solver](checks/linked_dp.py) and [independent checks](checks/verify.py)
- [Lean draft](lean/LinkedPattern/Main.lean) and [standalone Palomar archive](submission/palomar-submission.tar.gz)

Run `python3 checks/verify.py` from this package. The checks compare 94 exact optima against an exhaustive tree-and-edge oracle with an independent Sankoff scorer, verify all returned witnesses, and compare 20 capped inputs with uncompressed optimization. The 80-taxon demonstration has 24 columns, three distinct rows, and six retained taxa. Benchmark timings depend on the machine.

The result settles the exact optimum and one witness efficiently in the bounded-run regime, including large repeated-row inputs. Runtime on heterogeneous inputs and a direct comparison with the original pruned implementation remain open. The manuscript gives the operation and table-size bounds. Lean encodes eight statements with explicit unfinished proofs. Lean and Comparator compilation were deferred. The source archive can be regenerated with `python3 checks/package_submission.py` and checked from `submission/` with `sha256sum -c SHA256SUMS`.

Ernst Althaus and Rouven Naujoks posed the question and developed the original objective. The-Anh Vu-Le directed the catalogue work. OpenAI Codex contributed the derivation, implementation, verification checks, manuscript and Lean draft. [Question source](https://doi.org/10.1007/978-3-540-68552-4_21)
