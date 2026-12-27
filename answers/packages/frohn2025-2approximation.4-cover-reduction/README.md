# Softwired and parental parsimony on phylogenetic networks

[Paper](docs/paper.pdf) · [TeX](docs/paper.tex) · [Proof map](docs/FORMALIZATION.md) · [Source analysis](SCOPE.md) · [Verification](VERIFICATION.md)

**AI reviewed and Lean verified** for the [formal statements](lean/palomar/CoverTransfer/Challenge.lean). The manuscript derives complexity consequences from these results and the cited source theorems.

For one binary character, a temporal normal network can encode the minimum number of violated clauses in a 2-CNF formula. Every reticulation in the construction has a leaf as its child. The [published deletion threshold](https://doi.org/10.1016/j.dam.2006.04.039) excludes every fixed approximation factor below \(8\sqrt5-15\) unless \(\mathrm P=\mathrm{NP}\). This includes factor two. It applies to both softwired and parental scoring.

In the other direction, every ordinary path from a reticulation to a taxon supplies a default state. Deviating from that default costs a change on the path. A reduction to deleting 2-CNF clauses uses this charge to limit how many parent choices must be prescribed. The alphabet can grow with the input.

| Setting | Guarantee |
| --- | --- |
| [Binary tree-child networks](../../../questions/fischer2015.1.json) | Deterministic \(2^{O(k)}\operatorname{poly}(n)\) decision for softwired score at most \(k\). A randomized polynomial algorithm gives \(O(\sqrt{\log n})\) approximation. |
| [Beyond tree-child](../../../questions/frohn2025-2approximation.1.json) | If \(u\) reticulations lack ordinary paths to leaves, decision takes \(2^{O(k+u)}\operatorname{poly}(n)\) and the randomized bound takes \(2^u\operatorname{poly}(n)\). In a temporal orchard even one omnian per directed path admits a linear gap in the number of leaves. |
| [Other objectives](../../../questions/frohn2025-2approximation.2.json) | The score-parameter and randomized bounds extend to semi-simplex tree-child parental parsimony. Maximizing joint probability at fixed binary symmetric transition odds and maximizing marginal probability at input odds both have constant-factor obstructions. |
| [Factor two](../../../questions/frohn2025-2approximation.3.json) | The general bound fails under the stated complexity assumption. Nested terminal preference sets permit a deterministic factor two after enumerating exceptional switches. |
| [APX-hardness](../../../questions/frohn2025-2approximation.4.json) | The problem is APX-hard even on temporal normal networks whose reticulations all have a leaf child of the same state. This restricted class is APX-complete by the nested-preference algorithm. |

Here \(n\) is the vertex count and an ordinary arc has a head of indegree one. To see the difference between path and total bounds, note that an omnian is a nonleaf lacking an ordinary child and that \(u\) is at most the total number of omnians. The linear-gap orchard construction can have linearly many such vertices on different branches.

## A switch that looks locally harmless

On two rails with private zero leaves at both ends, a sequence of paired zero and one demands admits an optimum of two. Consistently keeping the same incoming side makes the best attainable score on that tree grow with the number of pairs. The [source analysis](SCOPE.md) explains how this example tests a local comparison in the factor-two proof.

~~~sh
PYTHONPATH=checks python3 -B - <<'PY'
from selector import Test, build_rails, chronological, guarded
from verify import scores, topological_order

rails = build_rails(2, [Test(i, 0, 1, d) for i in range(5) for d in (0, 1)])
net = rails.network
left = {r: net.parents[r][0] for r in rails.tests}
assert chronological(rails) == 2
assert scores(net, topological_order(net), left)[0] == 5
assert chronological(guarded([(0, 0, 1), (0, 0, 0)], 3)) == 4*2 + 3
PY
~~~

The final assertion compares the guarded construction against the single unavoidable violation of conflicting demands. See [the executable checks](checks/verify.py) for switching enumeration, parent reconstruction, partial flags, parental choices, likelihood sums and rational rounding.

[Lean library](lean/CoverTransfer.lean) · [Solution](lean/palomar/CoverTransfer/Solution.lean) · [Comparator](lean/palomar/CoverTransfer/comparator.json) · [Metadata](lean/palomar/CoverTransfer/formalization.yaml) · [Source archive](palomar-source.zip) · [Checksum](palomar-source.zip.sha256)

The questions are due to Martin Frohn and Steven Kelk, and to Mareike Fischer, Leo van Iersel, Steven Kelk and Celine Scornavacca. The-Anh Vu-Le directed the work.
