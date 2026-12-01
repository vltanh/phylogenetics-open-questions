# Quartet completion from local witnesses for missing supports

Research draft for **alon2014.4**, the missing-quartet extension question in
Alon, Snir and Yuster, *On the compatibility of quartet trees* (2014), Section 6,
p. 1506, [DOI](https://doi.org/10.1137/130941043).

## Result

For each missing four-set H, take the union N₂(H) of all missing supports
meeting H in at least two taxa. Suppose **N₂(H) omits a taxon for every H**.
On at least five taxa, compatibility is then equivalent to compatibility of
every three observed quartets, and the compatible binary tree is unique.

An exact **O(n⁵)** algorithm recognizes this support condition, reconstructs
the unique tree, or returns at most **three incompatible observed quartets
on at most six taxa**. The theorem strictly extends the earlier linear-hole
condition. It permits Θ(n⁴) holes, nonlinear patterns with no common omitted
taxon, and even connected overlap graphs spanning every taxon.

The original linear-hole theorem, the two-hole overlap-two counterexample,
and the m²-hole construction on 7m taxa remain included. The common-anchor
special case is established rooted-triple background; the new claim is the
general local-witness theorem. Classification of all missing patterns remains
open. Limited prior-art screening does not establish historical priority.

## Deliverables

- [Seven-page paper](docs/paper.pdf) and [LaTeX source](docs/paper.tex).
- [Lean proof development](lean/LinearQuartets), including the arbitrary-n
  local-witness patching proof and explicit finite certificates.
- [Independent Challenge](lean/palomar/LinearQuartets/Challenge.lean),
  [Solution](lean/palomar/LinearQuartets/Solution.lean),
  [Comparator](lean/palomar/LinearQuartets/comparator.json), and
  [v0.4 metadata](lean/palomar/LinearQuartets/formalization.yaml).
- [Exact solver](checks/solve.py), [new verification receipt](checks/witness_verification.json),
  [research record](RESEARCH.md), [review receipt](REVIEW.md), and [handoff](SUBMISSION.md).
- Deterministic `palomar-submission.zip`, payload checksums and immutable
  scoped Git coordinates in `PALOMAR.json`.

## Verification status and boundary

**Complete, source-reviewed, uncompiled Lean drafts.** All 20 Challenge targets
match their Solution statements and shared definitions. There are 47 Lean
files; the 20 intentional proof holes occur only in the independent Challenge.
No Lean compilation, kernel replay, executed axiom audit, Comparator/NanoDa run,
Palomar submission or human expert endorsement is claimed.

The new exact checks cover six anchored certificates, 3,150 forcing implications,
630 valid and 1,260 corrupted anchored-six cases, 72 larger reconstructions,
and a concrete second-stage rejection. Earlier receipts cover all 22 original
certificates, 405 one-hole five-table assignments, 1,575 valid and 3,150 corrupted
six-table cases, 286 counterexample triples, and 60 larger reconstructions.
Independent literal graph trees verify the five/six profile lists and the
single-hole claims. These checks support the finite steps and implementation;
the arbitrary-n theorem has a general patching proof.

Lean uses complete quartet tables with every five-restriction a literal binary
tree table. The classical equivalence to actual graph trees is explicit cited
background. Python extraction, Newick generation, runtime accounting and
rejection-certificate extraction are prose/implementation consequences rather
than formal machine-cost claims. Numbered combinatorial statements are mapped
to their exact source declarations in the manuscript and metadata.

## Run the checks and solver

```sh
python checks/verify.py
python checks/verify_witness.py
python lean/scripts/source_audit.py
python checks/check_submission.py
python checks/package_submission.py --check
python checks/solve.py examples/compatible-five.json
```

Python 3.11+ is used; mathematical checks use the standard library, while the
metadata checker also requires PyYAML and jsonschema. Taxa are 0 through n−1.
For sorted a<b<c<d, digits 0,1,2 encode ab|cd, ac|bd, ad|bc. Omitted supports
are missing. Inputs outside the witness class are reported without a
compatibility verdict. `generate.py` and `generate_anchors.py` reproduce the
finite certificates; checked-in certificates suffice for verification.

The-Anh Vu-Le directed the work. OpenAI agents drafted and cross-reviewed the
mathematics, source and manuscript. The package follows the repository's
Apache-2.0 license and reference layout. Legacy directory and namespace names
are retained for continuity with PR #198.
