# Iterative repair of DIALIGN fragments in a marked PO-MSA

Partial draft for [grasso2004.6](../../../questions/grasso2004.6.json). The implementation iterates weighted fragment replacements in a fixed candidate library. It retains the original sequence occurrences and arcs, merges aligned identical symbols, and marks aligned alternatives. An order-conflict witness identifies the fragment IDs on which an exact bounded repair branches. A single minimum cut gives the least loss for one proposed pair when the removable fragments are also single pairs. Positive-gain repairs stop at a bounded local optimum. Verification on the original biological benchmarks and integration with DIALIGN's adaptive fragment-generation schedule remain open.

- [Reference implementation](fragment_repair.py) and [executable checks](checks/verify.py), run with `python3 checks/verify.py`
- [Paper source](docs/paper.tex) and [PDF](docs/paper.pdf)
- [Source and prior-work audit](RESEARCH.md)
- [Draft Lean statements](lean/FragmentRepair/Main.lean) and [Lean notes](lean/README.md)
- [Standalone Palomar archive](palomar-source.zip) and [SHA-256 checksum](palomar-source.zip.sha256)

The implementation accepts an ordered list of input sequences and a list of `Fragment` records. Each fragment specifies two zero-based start occurrences, a positive common segment length and a nonnegative weight. Input fragment IDs are their zero-based indices in that list. Construct `Problem(sequences, fragments)`, pass a consistent initial set of IDs and its protected subset to `improve`, and call `marked_alignment` on a yielded state to read its nodes, alignment marks and sequence threads. The method `bounded_repair` takes disjoint accepted and proposed ID sets and returns an optimal release within its count cap, or `None` if infeasible. The unit repair method requires a consistent accepted state and one new single-match proposal.

Catherine Grasso and Christopher Lee posed the question. The-Anh Vu-Le directed the research. OpenAI Codex developed the algorithms, manuscript, Python checks, draft Lean statements and Palomar files.
