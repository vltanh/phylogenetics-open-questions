# Controlling false negatives of DCM–Buneman

The draft answers part of `dcm.2`. At a threshold with adequate local witness coverage and controlled errors on its clique pairs, DCM–Buneman retains every uncontracted edge longer than twice the error tolerance. It can lose at most the fraction of deliberately contracted splits. The theorem permits unresolved output. A separate result for binary output uses only the six pair errors of each witness.

The coverage comes from one nearest leaf in each off-edge direction of the contracted reference. The argument proves a compatible-refinement theorem for the original conservative strict consensus merger, then derives an explicit threshold window and a Jukes–Cantor concentration bound. The final Phase II output has the bound when the selected threshold lies in that window. Controlling the choice of threshold without this condition remains open. [Paper](docs/paper.pdf) · [TeX](docs/paper.tex)

Run `python3 checks/verify.py` for independent finite tests of 1,308 witness systems and 2,616 conservative mergers, of which 1,470 use noncomplete covers. The checker also verifies that the four-point margin can tie at the proposed edge threshold.

The [Lean draft](lean/) gives the metric witness graph, the finite split representation of single-leaf SCM, the clique restriction of maximal Buneman trees, and the threshold and witness bounds. Its ten theorem declarations per copy are unfinished. The encoding of the merger by the two outermost cuts of a collision is described in the manuscript proof and is an unverified model bridge. The statistical concentration step is given in TeX, and the Lean draft states its deterministic Jukes–Cantor inversion. Lean and Comparator compilation are deferred. [Standalone Palomar archive](submission.zip) · [Checksums](MANIFEST.sha256)

Daniel H. Huson, Scott M. Nettles, and Tandy J. Warnow posed the question. The-Anh Vu-Le directed the research. OpenAI Codex developed the witness and merger arguments and prepared the draft, formal statements and checker.
