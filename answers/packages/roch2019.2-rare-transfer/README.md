# Long-branch attraction at positive rates of horizontal gene transfer

Sufficiently small positive transfer intensity preserves preference for the same incorrect CFN quartet in fully partitioned likelihood, the exact modal quartet summary, and exact-bootstrap filtered weighted statistical binning. A single dated quartet works for independent loci of arbitrary lengths up to a fixed bound. The intensity condition follows from an alignment-mixture radius and the Poisson probability of no transfer. The radius is sharp among arbitrary contaminating alignment laws and has a closed form for one-site loci.

Roch, Nute and Warnow prove the fixed-genealogy comparison and pose the extension in [their Discussion](https://doi.org/10.1093/sysbio/syy061). [Roch and Snir](https://doi.org/10.1089/cmb.2012.0234) give the dated replacement model.

- [Manuscript](docs/paper.pdf) and [TeX source](docs/paper.tex)
- [Exact CFN and contamination checks](checks/verify.py) and [independent oracle](checks/oracle.py)
- [Lean scope](LEAN.md), [source archive](palomar-source.zip) and [SHA-256](palomar-source.zip.sha256)

```sh
python3 -B checks/verify.py
python3 -B checks/oracle.py
python3 -B checks/build_archive.py
cd lean
lake build
lake env lean scripts/Audit.lean
```
