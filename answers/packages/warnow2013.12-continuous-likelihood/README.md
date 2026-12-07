# Absolute fast convergence of continuous likelihood

Draft answer to [warnow2013.12](../../../questions/warnow2013.12.json). Exact continuous Jukes–Cantor topology likelihood has a polynomial sample requirement uniform over any fixed range of true branch lengths. A short decisive quartet set separates wrong topologies, and rounded stochastic rows bound the likelihood supremum. The proof also covers the stated general Markov generating class.

- [Manuscript](docs/paper.pdf) and [TeX source](docs/paper.tex)
- [Source audit](docs/SOURCE_AUDIT.md) and [Lean scope](docs/FORMALIZATION.md)
- [Exact quartet and rounding checker](checks/verify.py) and [independent general Markov checks](checks/independent.py)
- [Standalone archive](continuous-likelihood-palomar.zip) and [checksum](continuous-likelihood-palomar.zip.sha256)

Run `python3 -B checks/verify.py` and `python3 -B checks/independent.py`. Verify the standalone archive with `sha256sum -c continuous-likelihood-palomar.zip.sha256`. After extraction, run `lake build` and `lake env lean scripts/Audit.lean` from the extracted `lean/` directory.
