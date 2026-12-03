# Certified regularization search for partially annotated pair alignment

The draft partially answers catalogue question **contralign.3**. It uses the
source conditional-likelihood objectives, including incomplete annotations,
to bound the validation loss of every penalty in a box. One parameter vector
and its train and holdout evaluations suffice. A rejected box requires no
inner training fits. The curvature criterion can fail and then leaves the box
undecided. A biological training-time benchmark and a comparison between
perceptron learning and L-BFGS remain open.

Run **python checks/verify.py** with Python 3.10 or later. The independent
check compares the probability and gradient calculations with literal path
enumeration and checks a certified penalty interval against independent
scalar optimization. In the synthetic example, penalty 1 beats all penalties
in [4, 100] on the held-out conditional-likelihood objective.

The reference uses a topologically ordered additive-feature graph.
Construct an Example from per-vertex tuples of outgoing Edge records.
An Edge supplies a target vertex index, integer feature vector and Boolean
annotation filter. Vertex 0 is the start and the final vertex is the end.
Use prepare_anchor for the training and validation statistics, and
box_certificate for any number of penalty boxes. For annotations needing
finite-state memory, the manuscript describes the product graph construction.

- [Draft PDF](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Source audit](SOURCE_AUDIT.md), [implementation](checks/certify.py) and [checks](checks/verify.py)
- [Lean definitions](lean/HoldoutCertificate/Defs.lean) and [statements](lean/HoldoutCertificate/Main.lean)
- [Standalone Palomar source](submission/palomar-submission.tar.gz) and [SHA-256](submission/SHA256SUMS)

Lean 4 is pinned to v4.37.0-rc1 and Mathlib to
31ce06eaadf4a200c0e1407c5f10953cf606b8f8. Six proof bodies are explicit
placeholders. Lean and Comparator compilation were deferred.

Chuong B. Do, Samuel S. Gross and Serafim Batzoglou posed the question.
The-Anh Vu-Le directed the work. OpenAI Codex developed the certificate,
reference implementation, manuscript, independent checks and Lean draft.
