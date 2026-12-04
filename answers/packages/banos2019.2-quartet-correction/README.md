# Sharp error correction for level-one quartet calls

For a binary level-1 network on n taxa, the decoder takes one reduced call per four-set, with up to t substitutions and e erasures. If 2t + e < n − 3, it recovers the reduced topology of Baños’s Theorem 4. It contracts 2- and 3-cycles, recovers circular order on all remaining cycles, and marks hybrids on cycles of length at least five. Tree nearest-neighbor interchanges attain the distance bound and make recovery ambiguous at or above the stated threshold.

The result extends Willson’s five-taxon correction method for trees. The input calls are tree splits or unmarked circular orders. The five-taxon decoder still accounts for the hybrid port when deciding which restricted quartets are cyclic. Then an anchored subset of the recovered calls gives the global tree of blobs. The runtime is O((2t + e + 1)n⁴). The method assumes the supplied bounds and treats all call errors as potentially adversarial. It makes no claim about the number of table errors obtained by estimating quartets from sequences.

## Running the reference decoder

The dependency-free script accepts JSON from standard input. Each integer taxon label is distinct. Each quartet row lists four labels in ascending order and has a label integer from 0 through 5. For an ascending support a < b < c < d, the first three label values correspond to the pairings ab|cd, ac|bd, and ad|bc. Values 3 through 5 encode the same pairings taken as opposite pairs around a 4-cycle. Leave missing rows out of the list or give them a null label. Supply both error budgets as nonnegative integers.

    python3 reconstruct.py < checks/example.json
    python3 checks/verify.py

The example returns the four-leaf tree ab|cd. The decoder returns a leaf list, an undirected edge list, and the directed arcs targeting hybrid vertices on cycles of length at least five. The reference checks reconstruct 480 substituted or erased tables and enumerate all 195 literal marked five-leaf networks by simple treks. The script assumes an input within the stated budgets of a valid profile.

- [Draft paper in PDF](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Lean verification and proof scope](LEAN.md)
- [Standalone Palomar archive](palomar-source.zip) and [SHA-256 checksum](palomar-source.zip.sha256)

Hector Baños posed the question. The-Anh Vu-Le directed the research. OpenAI Codex developed the draft, code and Lean formalization. A separate Codex agent independently reviewed the proofs.
