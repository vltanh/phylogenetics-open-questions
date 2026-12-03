# Unrooted general Markov site-rate classes

Draft resolution of `jayaswal2005.1`. Rate classes in a hidden Markov chain choose the number of alternating conditional transitions along each edge. The extension retains the entire positive Barry–Hartigan baseline and the original vertex marginals. A max-sum update proposes a feasible improving edge direction. It does not seek a global optimum.

- [Draft manuscript](docs/paper.pdf) and [TeX source](docs/paper.tex)
- [Exact rational reference](checks/model.py) and [checks](checks/verify.py)
- [Lean statement draft](lean/BHRate/Results.lean) and [standalone Palomar source](submission/palomar-submission.tar.gz)

Run `PYTHONDONTWRITEBYTECODE=1 python3 checks/verify.py` in this directory. The reference uses Python 3.10 or newer and the standard library. The model accepts rational vertex marginals and positive matching edge joint tables, a parent-first tree, fixed nonnegative class depths, and a positive initial class vector and transition matrix. Use `None` for unobserved states. The rational code is a reference for small examples, since exact arithmetic can cause denominators to grow.

Seven draft Lean proofs are unfinished, with compilation and Comparator deferred. The manuscript establishes the full site model and conditional likelihood improvement, while the Lean draft currently states the edge and local optimization identities.

Barry and Hartigan supplied the original model. Jayaswal, Jermiin and Robinson posed the question. The-Anh Vu-Le directed the catalogue work, and OpenAI Codex prepared the draft, checks and Lean statements.
