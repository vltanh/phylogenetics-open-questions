# The length of a concordant tract around an ancestral sweep

Catalogue question [slatkin2006.1](../../../questions/slatkin2006.1.json) asks for a formal analysis of the spatial concordance effect of an internal-branch selective sweep. The paper gives separate formulas for concordance probability, captured width, and the contiguous tract that includes neutral extensions. [Slatkin and Pollack, Figure 1 and Discussion, p. 1984](https://doi.org/10.1534/genetics.105.049593)

- [Paper PDF](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Exact verification and formula calculator](checks/verify.py). Run `python checks/verify.py`. No external dependency is required.
- [Lean definitions](lean/SweepTracts/Defs.lean), [proofs](lean/SweepTracts/Main.lean) and [Solution](lean/palomar/SweepTracts/Solution.lean).
- [Standalone source archive](submission/palomar-submission.tar.gz) with pinned Lean and Mathlib. Verify from `submission/` with `sha256sum -c SHA256SUMS`.

The answer is partial. The closed conditional tract law uses an independent hard-sweep capture model and a two-state Markov neutral approximation. The companion literature record covers published quantitative simulations. [Dutheil et al.](https://doi.org/10.1371/journal.pgen.1005451)

## Verification

The formulas are AI reviewed and Lean verified. Lean proves the threshold width, overlay covariance, integrated concordance gain, finite weighted mean identity, transform of the capture core, conditional Markov integral and conditional mean gain. The manuscript supplies the stochastic model, the geometry of the contiguous tract and the conditional independence argument.

Run the local checks from the package directory.

```sh
python3 checks/verify.py
cd lean
lake exe cache get
lake build
lake env lean scripts/AuditAll.lean
```

The Challenge contains the shared definitions and intentional proof placeholders. The Solution imports the proof library. The audit rejects dependencies beyond `propext`, `Classical.choice` and `Quot.sound`. Comparator and NanoDa require separate execution.
