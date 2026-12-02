# Quasi-natural affine A* with octree suffix bounds

The alignment search applies Altschul’s quasi-natural rule to every full column. A gap continues only if the immediately preceding column has the same gap direction for that pair. An intervening double gap has zero pair cost and causes a later single gap to reopen. An octree value is indexed by the projected previous mask, including the empty mask.

- [Draft PDF](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Primary sources and related PRs](docs/sources.md)
- [Exact solver](checks/align.py), [replay](checks/verify.py) and [results](checks/results.json)
- [Lean draft](lean/QuasiOctree/Core.lean) and [standalone Palomar source](palomar-source.zip)

The solver and checks use the Python standard library and require Python 3.10 or later.

    python checks/align.py A AB ABA AB --opening 5 --extension 1 --triplet 0,1,2 --leaf-side 2
    python checks/verify.py

The CLI accepts ungapped rows. Triplet indices are zero-based. Pick triplets that share no pair of rows. The implementation adds all remaining pairs. The first gap column costs the extension plus the opening surcharge. The library accepts an integer substitution function and nonnegative integer weights for individual pairs.

The octree retains all child shells on one active path and stores at most one full leaf. With fixed leaf size, the auxiliary space for one triplet heuristic is quadratic in the longest axis, including regeneration. Search records consume additional space. Biological reference agreement and runtime on historical benchmark instances remain open for this implementation.

The Lean draft states the scoring and attainment, projected consistency and dominance, altered path ordering, both boundary examples, unique regeneration from an exact shell, and the storage sum bound. The paper and Python code specify the search queue and eviction policy. Twelve Lean proofs remain unfinished. Lean and Comparator compilation were deferred.

Matthew McNaughton, Paul Lu, Jonathan Schaeffer and Duane Szafron proposed the extension. Stephen F. Altschul supplied the gap convention. Knut Reinert, Jens Stoye and Torsten Will gave the published A* antecedent. The repository contributors prepared this draft with OpenAI Codex (GPT-6) assistance.
