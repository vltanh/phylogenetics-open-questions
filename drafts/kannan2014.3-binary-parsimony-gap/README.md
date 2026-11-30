# Claimed — kannan2014.3 (prior literature resolution)

The requested unrestricted polynomial exact algorithm is excluded unless P=NP by Fischer et al. (2015), Theorem 4.3 (preprint 2013). This is a catalogue closure with attribution, not a new hardness result. We supplement it with a sharp all-r hardwired/softwired gap and a six-leaf adjusted-score counterexample. See [draft paper](docs/paper.md).

Layout follows drafts/fischer2025-perfect.3-fixing-taxon-extremum: docs, Lean project, independent Challenge/Solution, comparator configuration and metadata, and checks. Markdown manuscript rather than rendered PDF; no external submission or compilation.

## Reproduce
```sh
python3 checks/verify.py
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/BinaryGap/comparator.json
```
The last three Lean steps are proposed commands, not executed. Lean is a source-reviewed draft, not a kernel-verified proof; comparator configuration is supplied for review. No admissions intended outside Challenge. The formalization covers the score theorems, not the published NP-hardness proof or graph-admissibility bridge. See paper §4 and research/AUDIT.md.
