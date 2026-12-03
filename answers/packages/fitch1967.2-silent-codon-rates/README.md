# Silent codon rates and the limits of minimum mutation distances

This draft answers [`fitch1967.2`](../../../questions/fitch1967.2.json). Fitch and Margoliash proposed correcting the scale of their cytochrome c tree from the frequencies of one-, two-, and three-change amino-acid pairs. The score in their construction uses the minimum Hamming distance over possible coding triplets. [Original paper, pp. 280 and 283](https://doi.org/10.1126/science.155.3760.279)

The sixteen third-position T/C codon switches can vary independently in an irreducible reversible model with positive rates on every one-nucleotide edge. All protein pattern probabilities on a tree stay the same at known elapsed times. All nonsynonymous rates stay fixed. In stationarity, the expected count for time \(t>0\) ranges over \((494t/61,\infty)\). The manuscript also gives the conditional mean from the four-class distance histogram given a calibrated codon model, using the published labelled-jump kernel. [Minin and Suchard, Eq. (2.3)](https://doi.org/10.1098/rstb.2008.0176)

- [Draft paper (PDF)](docs/paper.pdf) and [TeX source](docs/paper.tex)
- [Exact verifier](checks/verify.py) and [recorded results](checks/results.json). Run `python3 checks/verify.py` from the package directory. It checks 20 rate vectors over 54,900 quotient row entries, all 400 ordered amino-acid pairs, and 301 positive-probability histograms.
- [Lean definitions](lean/SilentCodonRates/Defs.lean) and [eight draft proof targets](lean/SilentCodonRates/Main.lean). Each theorem proof is unfinished. Lean and Comparator compilation were deferred.
- [Standalone Palomar source](palomar-source.zip) and [SHA-256](palomar-source.zip.sha256). The ZIP contains the manuscript, verifier, and self-contained Lake project. The Lean toolchain is `v4.37.0-rc1` and Mathlib is pinned to `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. Unpack at the ZIP root and use the `lean/` subdirectory as the Lake project.

The scope is fixed nucleotide substitutions represented by a single-hit codon process, with the standard genetic code. The unbounded interval uses a stationary uniform root. The calibrated histogram formula uses independent, identically distributed sites. Görnerup and Jacobi supply the aggregation background. Goldman and Yang and Miyazawa provide examples of codon-model calibration. [Görnerup and Jacobi](https://doi.org/10.1186/1471-2105-11-201) · [Goldman and Yang](https://doi.org/10.1093/oxfordjournals.molbev.a040153) · [Miyazawa](https://doi.org/10.1371/journal.pone.0017244)

The-Anh Vu-Le directed the research. OpenAI Codex drafted the proof, checks, and proposed formalization. Original question and background results are credited in the manuscript.
