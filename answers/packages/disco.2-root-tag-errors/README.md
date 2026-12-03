# Quartet recovery after DISCO with rooting and tagging errors

This draft addresses [`disco.2`](../../../questions/disco.2.json). It gives population and finite-family quartet bounds that account for the multiple output trees a family may contribute. A four-taxon DISCO rerooting example attains the error thresholds for family-normalized scoring. For the ordinary score, overlap tagging with arbitrary rooting is strongly consistent under homogeneous duplication and sufficiently small positive loss when the input gene trees are exact.

- [Manuscript PDF](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Executable construction checks](checks/verify.py)
- [Lean statement inventory and remaining work](docs/REPORT.md)
- [Credits and sources](docs/CREDITS.md)
- [Standalone Palomar source archive](submission.zip)

Run the construction checks with `python3 checks/verify.py`. They check the four-taxon examples, raw-vote amplification and arbitrary rerooting of finitely many loss-free families. The manuscript supplies the proofs.

The draft Lean and Palomar sources pin Lean v4.37.0-rc1 and Mathlib commit `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. Six library proofs are unfinished. Lean and Comparator compilation were deferred.
