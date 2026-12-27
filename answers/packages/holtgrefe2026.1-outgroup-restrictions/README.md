# The outgroup construction for semi-directed network restrictions

The outgroup construction commutes with induced restriction after
two-attachment blobs are suppressed. Inverting the normalized quarnet
can lose a two-attachment blob that remains in the usual rooted
trinet, even on normalized level-two inputs. Also, some level-two
networks have no eligible leaf outgroup. Every level-one network
has at least two. Eligibility in a level-$k$ network can be detected
from subsets containing the proposed outgroup of size at most
$\max\{3,k+1\}$.

[PDF manuscript](docs/paper.pdf) and [TeX source](docs/paper.tex).
The draft gives a conditional reduction to ordinary rooted encoding
when the indicated restrictions have no lost blobs. A reduction using
joint information across the entire anchored family remains open.

## Reference implementation

    python3 outgroup.py examples/no-level-two-outgroup.json
    python3 checks/verify.py

The implementation finds roots on pendant edges, orients the
undirected tree components, and checks the local eligibility criterion
using an explicit input graph. The tests compare rooted LSA restriction
with a separate mixed up-down path restriction. The fixture has four
leaves and no eligible outgroup.

## Lean and Palomar

The pinned Lean project states the finite collapse witness and
local-restriction argument. The graph normalization and correspondence
with rooted LSA restriction are in the manuscript. Five Lean proofs are
unfinished. Lean and Comparator compilation were deferred.

The [standalone Palomar source package](submission/palomar-submission.tar.gz)
contains Challenge, Solution, Comparator metadata, manuscript, code,
and checks. [SHA-256 checksum](submission/SHA256SUMS).

Holtgrefe, Huber, van Iersel, and Moulton posed the question.
The-Anh Vu-Le directed the work with OpenAI Codex assistance.
