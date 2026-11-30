# Quartet enumeration near a common taxon

**Question:** `bonet2012.1` (Bonet, Linz and St. John, 2012).  
**Status:** constructive partial answer; mathematically and source-reviewed, **uncompiled Lean draft**.

The package gives a concrete parameterized algorithm for arbitrary-size quartet compatibility instances where all but `k` distinct requested quartets contain one chosen taxon. It returns every compatible binary tree once, streams outputs, and uses polynomial space. The anchor minimizing `k` is selected automatically unless supplied.

- Compatibility: at most `2^k` classical BUILD calls, each with at most `m+2k` rooted triples.
- Enumeration: conservative delay `O(2^k n^3 (m+n^3))`, including the first output and termination.
- Uniqueness: stop after two outputs.
- Another solution: given `s` known trees, inspect at most `s+1` outputs or exhaustion.

The algorithm combines the two rooted forms of an exceptional quartet with canonical leaf insertion. Branch choices can overlap, so they are used only for feasibility; the insertion history makes enumeration duplicate-free.

## Files

- [Draft paper](docs/paper.pdf) and [LaTeX source](docs/paper.tex).
- [Executable solver](src/near_anchor.py) and [independent graph-based checks](checks/verify.py).
- [Proof map and boundaries](PROOF_MAP.md).
- [Source and attempt audit](RESEARCH.md).
- [Submission instructions](SUBMISSION.md).
- Pinned Lean project with independent Palomar Challenge/Solution and 19 targets under `lean/`.

## Run

```sh
python checks/verify.py
python lean/scripts/sync.py --check
python src/near_anchor.py checks/example.json --uniqueness
python src/near_anchor.py checks/example.json --limit 10
```

Input quartets are rows `[a,b,c,d]` requesting `ab|cd`, on taxa `0,...,n-1`. Output is a canonical rooted tree on all taxa except the reported anchor. Attach that anchor above the root to obtain the unrooted output. Outputs are JSON lines and can be consumed incrementally. The executable validates all original quartet labels; its BUILD routine requires proper distinct triples in its taxon set.

The exact checks include 4,096 rooted-triple systems, 1,085 all-output comparisons with independently generated graph trees and a four-point distance oracle, 1,085 uniqueness checks, and an 18-taxon example with one exceptional quartet. They do not replace the general proof.

## Formal status

No Lean compilation was performed. The library and Solution have no proof admissions or custom axioms; Challenge contains intentional target holes. Static synchronization verifies copied definitions and target statements, not elaboration or kernel acceptance.

The main finite composition theorem exposes two published background contracts: BUILD correctness **only on proper rooted triples**, and identification of a binary prefix by its full rooted triples and reverse insertion history. The new reduction and its use in the concrete enumerator are proved from these contracts. The asymptotic traversal/operation analysis and Python correspondence are reviewed prose and executable checks, not a formal machine-complexity proof. No Comparator/NanoDa run, Palomar acceptance, external submission or human endorsement is claimed.

Bryant–Steel already count and enumerate optimal trees; Gramm–Niedermeier already enumerate complete MQI optima. This package claims neither general all-tree enumeration nor dynamic-programming tie retention as new. The scoped literature search did not find this exact near-anchor parameterization, but historical priority remains unestablished. The unrestricted scaling question and the cBetweenness part of `bonet2012.1` remain open here.

## Reproducible handoff

`PALOMAR.json` records the immutable scoped source revision and exact submission
paths. `palomar-submission.zip` and `PAYLOAD.sha256` contain the source package;
`palomar-submission.zip.sha256` records its hash. Run
`python checks/check_submission.py` and
`python checks/package_submission.py --check` for static/package checks.
See `REVIEW.md` for independent checks and explicit verification limits.
