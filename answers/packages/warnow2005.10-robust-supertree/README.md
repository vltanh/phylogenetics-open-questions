# Optimal correction of source-tree errors in supertree reconstruction

This draft answers [warnow2005.10](../../../questions/warnow2005.10.json) for unrooted binary source trees. The algorithm accepts arbitrary overlapping taxon sets. It reconstructs the exact supertree whenever those scopes and the allowed whole-source errors guarantee universal uniqueness. For at most $e$ corruptions, the sharp condition is that every four-way partition is crossed by more than $2e$ source scopes. Known erasures and downward-closed families of error sets have corresponding exact criteria.

The implementation counts refuting source trees by looking at leaf parents. It stores each source tree directly and needs no quartet expansion or coverage pretest. With the default rule, it needs neither the error budget nor the minimum crossing count. Some individual profiles may give a unique supertree outside the uniform guarantee. The implementation can check how many original sources the returned tree disagrees with.

- [Paper PDF](docs/paper.pdf) and [TeX source](docs/paper.tex)
- [Primary sources and earlier work](docs/SOURCES.md)
- [Executable decoder](decoder.py), [finite checks](checks/verify.py) and [independent quartet checks](checks/independent.py)
- [Lean proofs](lean/RobustSupertree/Main.lean) and [standalone Palomar source](palomar-robust-supertree.tar.gz)

Run `python -B checks/verify.py` from this package directory. To use the decoder, call `decode(taxa, sources)` with integer leaf labels and adjacency dictionaries for the source trees. Each internal vertex has a negative integer ID, local to its source. Pass `admissible` as an optional predicate on source-index sets, or `erasures` as the indices of any known missing sources. The returned tree uses the same adjacency convention. Run `disagreements(candidate, sources)` to check the returned tree against the input.

Lean verifies the indexed witness and error-set arguments, two-budget overlap and exact cardinality and erasure bounds. The tree geometry supplies the hypotheses for the abstract criterion, including the NNI construction and restriction identities. The manuscript proves those tree steps and the runtime bound. In the extracted archive, run `lake build`, `lake env lean Audit.lean` and `lake env lake comparator --config=palomar/RobustSupertree/comparator.json`.

Tandy Warnow posed the question. Mike Steel and Michael Sanderson established the noiseless criterion and suggested cherry recursion. Stephen Willson proved optimal correction for complete quartet lists. The-Anh Vu-Le directed this work. OpenAI Codex (GPT-6.2) assisted with the mathematical draft, decoder, finite checks and Lean statements.
