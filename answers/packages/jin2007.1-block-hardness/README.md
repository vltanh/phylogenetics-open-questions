# Fixed-tree parsimony with horizontal transfers

[Question jin2007.1](../../../questions/jin2007.1.json) · **Claimed** · **AI reviewed and Lean verified**

[Paper](docs/paper.pdf) · [TeX](docs/paper.tex) · [Proof map](docs/FORMALIZATION.md) · [Source and scope](SOURCE_AUDIT.md) · [Verification](VERIFICATION.md)

Choosing at most \(B\) transfers on a supplied species tree to meet a parsimony threshold is NP-complete. This holds for binary data with distinct taxon rows, for a common display, for a different display at every site and for any prescribed grouping in between. The species tree in the reduction depends only on the number of vertices of the input graph. The budget can be given in binary.

In the [reduction](checks/reduction.py) a graph with \(n\) vertices and \(q\) edges gives a species tree with \(6n+1\) tips and budget \(n\). Put \(M=q(4n+2)\) and \(H=n(M+1)+M\). The optimum is \(H\) minus the maximum cut size. Forcing sites restrict the branches containing recipients to one main tip per graph vertex. This choice persists across the alignment even when each site can choose a different switching. A single switching of a network with transfers immediately above tips attains the bound. Singleton columns separate the taxon rows at an additive cost of \(6n+1\).

The hardness argument covers every class between the indicated pendant witnesses admitting both clocks and arbitrary acyclic augmentations. The [proof map](docs/FORMALIZATION.md) gives the precise finite equivalences checked in Lean. The paper supplies the complexity deductions from Simple Max Cut, certificate sizes and operation counts.

## Exact search

For \(N\) taxa and \(m\ge1\) sites, [directed messages](checks/one_transfer.py) evaluate every legal single transfer and the baseline in \(O(N^2m)\) time and \(O(Nm)\) space. For general budgets the [dynamic program](checks/exact.py) enumerates event orders, donor states and switching masks. It is fixed-parameter tractable in \(B\) and the number of nonconstant sites, hence in \(B\) and the target score. The exponential dependence on alignment width makes this search most useful for narrow data.

Use Python 3.10 or later with assertions enabled. The tree is a nested pair of subtrees with consecutive integer tip labels from zero. The alignment contains binary columns indexed by tip. Each block lists positions in the alignment.

~~~sh
PYTHONPATH=checks python3 -B - <<'PY'
from direct import replay
from exact import exact
from one_transfer import candidate_scores
tree = ((0, 1), (2, 3))
columns = ((0, 1, 0, 1), (0, 1, 1, 0))
blocks = [[0], [1]]
print(min(candidate_scores(tree, columns, blocks), key=lambda x: x[1]))
for model in ("both", "stacked", "coparent", "vertical"):
    result = exact(tree, columns, blocks, 2, model)
    replay(tree, columns, blocks, 2, model, result)
    print(model, result)
PY
~~~

The single-transfer minimum is 3. With budget 2, the reduced intersection of the clocks without adjacent reticulations (`both`) still costs 3. Allowing adjacent reticulations (`stacked`), imposing only the co-parent clock (`coparent`) or only the strict vertical clock (`vertical`) gives 2. Making the alignment one block forces cost 3 in all these models. The vertical optimum applies to both clocks when passive subdivision points are available as spacers. [Direct enumeration](checks/direct.py) accepts `paths` to enforce the path condition in Moret et al. literally.

The result of `exact` gives the score, ordered endpoint lists on occupied edges and a tuple of selection masks. Event \(j\) has donor \(2j\) and recipient \(2j+1\). Bit \(i\) in its mask means that position \(i\) takes the transfer. [The checks](checks/verify.py) reconstruct the corresponding switchings and compare their scores to explicit enumeration.

[Lean results](lean/FixedTreeParsimony/Main.lean) · [Challenge](lean/palomar/FixedTreeParsimony/Challenge.lean) · [Solution](lean/palomar/FixedTreeParsimony/Solution.lean) · [Comparator](lean/palomar/FixedTreeParsimony/comparator.json) · [Metadata](lean/palomar/FixedTreeParsimony/formalization.yaml) · [Source archive](submission/palomar-source.zip) · [Checksum](submission/SHA256SUMS)

Guohua Jin, Luay Nakhleh, Sagi Snir and Tamir Tuller posed the complexity and algorithm question. The-Anh Vu-Le directed the work. OpenAI Codex assisted with the mathematics, proofs, manuscript and executable checks.
