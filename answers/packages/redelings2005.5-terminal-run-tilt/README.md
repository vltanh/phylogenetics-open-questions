# Terminal gap preferences in a normalized statistical alignment prior

This draft answers `redelings2005.5` with a probability tilt that favors leading and trailing gap runs in the original symmetric pair alignment setting. The tilted pair law has a common marginal for the two endpoint lengths, as required by the tree factorization. [Redelings and Suchard, Fig. 3, Eq. (10), and Remarks p. 416](https://doi.org/10.1080/10635150590947041)

- [TeX](docs/paper.tex) and [PDF](docs/paper.pdf)
- [Exact checks](checks/verify.py) and [replayed results](checks/results.json)
- [Pinned standalone Palomar source](palomar-source.zip) and [archive checksum](palomar-source.zip.sha256)
- [Definitions](lean/TerminalGapTilt/Core.lean), [Challenge](lean/palomar/TerminalGapTilt/Challenge.lean), and [Solution](lean/palomar/TerminalGapTilt/Solution.lean)

The automaton recognizes the first and last match, boosts maximal visible gap runs in the two terminal regions, and counts a run once when there is no match. It gives exact fixed-length forward and traceback calculations. The common branch marginal is derived by a one-endpoint generating function, and the joint prior is normalized on compatible edge-alignment records. Joint sampler mixing and empirical accuracy remain untested.

The finite checks compare enumeration with the forward recursion for 75 endpoint masses, verify 2,523 path symmetries, and replay three length-marginal resolvents and the rerooted finite-tree law. The manuscript supplies the infinite-series convergence and arithmetic complexity arguments.

Ten Lean proof bodies are unfinished. The draft models the exact forward recurrence, without modeling its tabulated running time or randomized traceback. It represents tree states by length-consistent edge data and checks root independence algebraically. Lean and Comparator compilation were deferred.
