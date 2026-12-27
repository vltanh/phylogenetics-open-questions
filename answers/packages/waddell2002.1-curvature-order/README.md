# Likelihood and parameter-volume order on free-length quartets

**Question** `waddell2002.1` · **Outcome** Partial original result

The general ordering fails. On the same quartet site frequencies, the CFN fits for splits 12|34 and 13|24 both have unique interior maximum likelihood estimates with all five branch lengths free. The better-fitting split has smaller covariance volume in the same branch-length coordinates. The reversal holds whether covariance is calculated from the observed information, the product of site scores, or the sandwich. It persists on an open set of site frequencies and hence holds for some finite alignments and all their exact replications.

Waddell, Kishino and Ota suggested that better-fitting trees might have larger covariance volume, which would increase their posterior odds in the BIC determinant correction. The example gives the opposite sign under equal local prior densities. The draft also proves the positive trend for interior fits with the four pendant lengths held equal and fixed. The catalogue classifies this question as experimental. The mathematical counterexample settles a universal claim about the trend, while its frequency under any particular ensemble of alignments remains unmeasured. [Source §3.2, pp. 85–87](https://doi.org/10.11234/gi1990.13.82)

## Verification

Run the certificate with Python 3.14.10 and its standard library.

```sh
python -B verification/certificate.py
```

The certificate computes exact signs at both endpoints of the defining parity equation. Rational interval calculations verify feasible interior fits and strict inequalities for the two log likelihoods and all three determinant criteria throughout the root interval. It bounds the logarithms by an atanh series with a geometric remainder. A separate Codex agent checked the global maximization, information transformation, continuity and rational-alignment argument, and ran the certificate.

## Artifacts and credit

- [Draft PDF](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Lean declarations](lean/QuartetCurvature/Main.lean) and [Palomar manifest](lean/palomar/QuartetCurvature/formalization.yaml)
- [Standalone source archive](palomar-source.zip) and [SHA-256](palomar-source.zip.sha256)

The draft pins Lean v4.37.0-rc1 and Mathlib `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. All eight theorem proof bodies are unfinished. Lean and Comparator compilation were deferred.

The open- and closed-PR search found no earlier package for this stable ID. Matsen gives Fourier inequalities and a separate quartet example about the feasible branch-length domain. Fourment et al. compare estimators of the marginal likelihood and develop the regular Laplace approximation for a fixed topology. Neither addresses the direction of the determinant correction tested here. [Matsen, §§2–3](https://doi.org/10.1109/TCBB.2008.68) · [Fourment et al., Laplace approximation](https://doi.org/10.1093/sysbio/syz046)

Peter J. Waddell, Hirohisa Kishino and Rissa Ota posed the question. The-Anh Vu-Le directed the research. OpenAI Codex developed and independently reviewed the proof and certificate, and drafted the Lean statements.
