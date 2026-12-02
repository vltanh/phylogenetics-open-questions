# A categorical annotation model for statistical homology testing

[PDF](docs/paper.pdf) · [TeX](docs/paper.tex) · [Standalone Palomar source](submission/source.tar.gz)

This model compares common ancestry with independent equilibrium draws using the sequence likelihood and fixed categorical annotation observations. A reversible transition process models category changes over a shared evolutionary distance. The annotation score uses spectral moments of the sequence-only posterior on distance. It leaves the homology score unchanged when only one annotation is observed and supplies a predictive distribution for the other label conditional on shared ancestry.

Calibration and expected evidence statements hold for the specified independent observation model. Labels themselves produced from the sequence being scored need an appropriate conditional observation law. The draft studies categorical observations, with no empirical benchmark or sequence-dependent model of functional changes.

Run `python checks/verify.py` for 2,160 exact finite branch and spectral comparisons and 80 normalized joint likelihood checks. Seven unfinished Lean proofs state the finite calculation and information inequality. Lean compilation and Comparator were deferred. [Credits and proof scope](docs/CREDITS.md)
