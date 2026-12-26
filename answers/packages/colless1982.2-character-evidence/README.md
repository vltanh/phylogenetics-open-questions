# Six slight synapomorphies and one complex character

Colless compares several weak synapomorphies supporting one tree with a complex trait supporting another. In this model, known character transition rates give likelihood ratios, and a latent copying partition represents repeated coding of shared evidence. A sharp interval quantifies what the marginal likelihoods and a common pairwise correlation say about the comparison. [Colless, closing question 2, p. 103](https://doi.org/10.2307/2413420)

The 1981 Berkeley workshop report discusses splitting traits into component characters and choosing weights. It explains the initial equal-weight convention when information about relative change probabilities is unavailable. [Workshop report, pp. 363, 365 and 370 to 371](https://donoghuelab.yale.edu/sites/default/files/003_coombs_systbot81.pdf)

- [Manuscript](docs/paper.pdf) and [TeX source](docs/paper.tex)
- [Exact model implementation](checks/character_evidence.py), [spin and profile checks](checks/verify.py), and [labelled-partition oracle](checks/oracle.py)
- [Lean correspondence](LEAN.md), [standalone source archive](palomar-source.zip), and [checksum](palomar-source.zip.sha256)

Run `python3 checks/verify.py` and `python3 checks/oracle.py` from this directory. In `lean/`, run `lake build` and `lake env lean scripts/Audit.lean`.
