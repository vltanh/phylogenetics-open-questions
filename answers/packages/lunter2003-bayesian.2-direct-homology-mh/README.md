# Direct Metropolis–Hastings updates for leaf homology structures

This draft addresses [`lunter2003-bayesian.2`](../../../questions/lunter2003-bayesian.2.json), posed by Lunter, Miklós, Drummond and Hein in §5, p. 241. The direct sampler stores a feasible partition of observed residues. It merges incomparable blocks or splits a block around two leaf residues. A mixture of a uniform split and a tree-guided cut has an explicit Hastings factor. The algorithm requires one new evaluation of the marginal likelihood for each nontrivial proposal when the current value is cached.

The alternative window update refreshes the leaf display from exact prefix counts for one proposal, then retains only the resulting homology. At fixed evolutionary parameters, the projection preserves the homology posterior and cannot worsen the stationary variance per step of homology observables under the manuscript's finite-state hypotheses. Timing on biological datasets and full joint mixing with an unknown tree and rates remain open.

- [Manuscript PDF](docs/paper.pdf) and [TeX source](docs/paper.tex)
- [Lean statement inventory](LEAN.md) and [standalone Palomar draft](palomar-source.zip) with [SHA-256 checksum](palomar-source.zip.sha256)
- [Reference proposals and display unranking](checks/direct_homology.py) and [exact finite checks](checks/verify.py)

Run `python3 checks/verify.py` from this package. The reference takes a supplied marginal posterior weight and checks proposals, display counts and projections on small finite cases. It uses neither a TKF91 engine nor the progressive window implementation. The reference counts display orders recursively. A production window update can reuse the published forward count table.

The-Anh Vu-Le directed the research. OpenAI Codex wrote the mathematical draft, exact checks and Lean statements. A separate Codex agent reviewed the path feasibility, proposal balance, TKF91 support and projection proofs. The manuscript credits the source algorithms.
