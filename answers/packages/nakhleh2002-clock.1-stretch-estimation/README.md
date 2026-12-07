# Estimating departure from a molecular clock

Draft answer to [nakhleh2002-clock.1](../../../questions/nakhleh2002-clock.1.json). The minimum stretch is strongly consistently estimable under four-state GTR plus Gamma. The manuscript derives sequence-length bounds for known models and a nonidentifiability construction on a known mean-one JC rate grid. Free stretch depends on the pairwise distances. The root-specific target additionally requires its rooted topology.

- [Manuscript](docs/paper.pdf) and [TeX source](docs/paper.tex)
- [Source audit](docs/SOURCE_AUDIT.md) and [Lean scope](docs/FORMALIZATION.md)
- [Exact triplet verifier](checks/verify.py) and [independent quartet checks](checks/independent.py)
- [Standalone archive](clock-stretch-palomar.zip) and [checksum](clock-stretch-palomar.zip.sha256)

Run `python3 -B checks/verify.py` and `python3 -B checks/independent.py`. The checks compare rational JC pattern probabilities and evaluate the stretch difference using logarithms. Verify the standalone archive with `sha256sum -c clock-stretch-palomar.zip.sha256`. After extraction, run `lake build` and `lake env lean scripts/Audit.lean` from its `lean/` directory.
