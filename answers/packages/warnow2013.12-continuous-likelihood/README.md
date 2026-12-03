# Absolute fast convergence of continuous maximum likelihood

Draft resolution of [warnow2013.12](../../../questions/warnow2013.12.json),
posed in Tandy Warnow's 2013 chapter. The draft proves a polynomial
sample bound for continuous exact likelihood under Jukes–Cantor with
the absolute-fast-convergence quantifiers. It also proves a bound for
the bounded generating paralinear class in the general Markov model.
True bounds on branch lengths and a transition grid are absent from
the estimator. The proof uses a finite rounded family only in the
probability argument and also covers small additive log-likelihood
optimization error.

- [Draft PDF](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Exact checker](checks/verify.py), run with `python checks/verify.py`
- [Draft Lean](lean/) and [standalone Palomar archive](continuous-likelihood-palomar.zip)

The polynomial result complements the sharper bounded-grid analysis of
Roch and Sly. The draft leaves continuous logarithmic sample bounds and
efficient likelihood optimization open. OpenAI Codex developed the draft
under vltanh's direction. Lean and Comparator compilation were deferred.
