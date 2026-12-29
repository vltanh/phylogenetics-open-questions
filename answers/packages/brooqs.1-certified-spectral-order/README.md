# BROOQS spectral ordering for small cycles

The strict polar-angle sort recovers the true order of every positive four- or five-component cycle with the correct component partition. An explicit centered spectral gap and area margin give a finite-sample error bound for complete matrix observations. Under the stated independence and mean hypotheses, the centered order of the prefix means is almost surely correct for all sufficiently large samples on those cycles. The general case from six through nineteen components remains open for [brooqs.1](../../../questions/brooqs.1.json).

The specified nineteen-cycle has the correct order. Its twenty-component counterpart has a stable incorrect order, outside the size range of Conjecture 1. For that example the centered sort almost surely settles on the wrong order. Both have gap at least 3 and consecutive area margin at least 10⁻⁸ for their respective certified orders. A separate binary64 reversal on a five-cycle illustrates a numerical error.

- [Paper](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Sources](SOURCE_AUDIT.md) and [proof map](docs/FORMALIZATION.md)
- [Independent rational checks](checks/verify.py) and [certificate data](checks/certificates.json)
- [Lean library](lean/CycleSpectral.lean), [Challenge](lean/palomar/CycleSpectral/Challenge.lean), [Solution](lean/palomar/CycleSpectral/Solution.lean), [Comparator](lean/palomar/CycleSpectral/comparator.json) and [alignment](lean/palomar/CycleSpectral/formalization.yaml)
- [Source archive](submission/palomar-submission.tar.gz) and [checksum](submission/SHA256SUMS)

Run from the package directory.

```sh
python3 -B checks/verify.py
python3 -B checks/package_submission.py
(cd lean && python3 -B scripts/sync.py --check && lake build && lake env lean -DwarningAsError=true scripts/Audit.lean)
```

The exact checker uses the Python standard library. The [verification guide](docs/FORMALIZATION.md) covers the optional numerical replay, the integer trial tables and the pinned spectral lemmas. The Lean proof starts from the parental quartet mixture. Gene-tree sampling enters through independent bounded matrix measurements.

Shayesteh Arasti and Siavash Mirarab posed the question. The-Anh Vu-Le directed this contribution.
