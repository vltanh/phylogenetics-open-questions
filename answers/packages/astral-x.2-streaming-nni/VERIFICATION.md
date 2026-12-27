# Verification

Run `python -B checks/verify.py` and compare its output with [results.json](checks/results.json). The verifier counts quartets by independently computing path distances. It checks dynamic recoloring, initial edge tallies, both induced NNI alternatives, the globally steepest sequence and the returned local optimum. The cases include incomplete genes and a move that introduces a new species bipartition.

The CLI smoke checks cover quoted names and the Newick round trip, exact gain, a zero-move budget, and rejection of gene collections whose combined taxa differ from the seed. [Reference implementation](code/run.py)

Check the [archive](palomar-source.zip) with `sha256sum -c palomar-source.sha256`. Run `python -B checks/build_archive.py` to regenerate it. From the extracted `lean/` directory, run `lake build` and `lake env lean -DwarningAsError=true scripts/Audit.lean`. The [Comparator configuration](lean/palomar/QuartetNNI/comparator.json) pairs the Challenge and Solution. The [metadata](lean/palomar/QuartetNNI/formalization.yaml) gives the manuscript alignment.

Lean verifies rooted representations of quartet locality, exact local gain and component-set invariance, along with doubling, matrix composition and bounded integral ascent. The static tally procedure, affected-edge caching in the adjacency graph, heavy-light sweep and resource bounds have manuscript proofs.
