# Joint tree and alignment sampling with critical FID bridges

The model uses Metzler's conditional fragment insertion and deletion bridge on each edge. It fixes the observed leaf lengths and supplies a proper prior for internal lengths. The reversible substitution law is evaluated on components of the residue matching graph. Proposals that draw affected edge matchings from their respective conditional bridges cancel those factors from the Hastings ratio. [Metzler (2003), §§2.1–2.3 and 3.2, Table 1](https://doi.org/10.1093/bioinformatics/btg026).

The edgewise conditioning defines a different model from the globally anchored fixed-tree likelihood. The prior on internal lengths and joint mixing remain application choices. [Metzler et al. (2005), §3.6, Equation (18)](https://doi.org/10.1007/3-540-27110-4_11).

[Manuscript](docs/paper.pdf) · [TeX source](docs/paper.tex) · [Lean scope](LEAN.md) · [Standalone source](palomar-source.zip)

Run the checks from the package root.

```sh
python checks/verify.py
python checks/independent.py
```

The exact rational checks supply rational transition inputs. Separate decimal calculations use the exponential of the exposure at the stated numerical precision. Integer roulette samples rational weights exactly. The general mathematical traceback uses the actual real-valued transition law.

Use `python checks/package.py --check` in the repository package to reproduce the archive and check its digest.
