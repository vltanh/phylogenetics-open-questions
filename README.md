# Automatically generated bounded search trees beyond Cluster Editing

**Literature** for `gramm2003-consensus.40`. Červený and Suchý generated exact bounded search trees for deletion to destroy all paths on d vertices. Their published Table 1 reports improved bounds for six different fixed path orders, d = 3 through 8. Their Theorem 1 and §6.2 supply the correctness, exhaustiveness and runtime bridge. The separate historical examples in Hüffner’s Table 5.6 and Gramm et al.’s Table 6 predate this application.

[Paper](docs/paper.pdf) · [TeX](docs/paper.tex) · [Standalone Palomar archive](palomar-source.tar.gz) · [Source project](lean/)

The note replays one actual generated rule from the authors’ smaller 3-PVC export for target 1.8107. The script checked the compressed export hash, graph number 30, the four deletion branches, all 64 local subsets and the rational branching bound. Run `python3 checks/replay.py` for the self-contained mathematical checks. To compare the export as well, pass its downloaded path as the script’s sole argument. [Pinned data file](https://raw.githubusercontent.com/generating-algorithms/generating-dpvc-data/202d45a2dbbb7eb321f7d2597693421fc0aa9c90/3_1.8107_20/3_1.8107_20.proof_export/proof.branching_rules.jsonl.gz)

The library targets the rule’s validity in any host graph and its branching-factor inequality. Library proof bodies are written and uncompiled. Two deliberate Challenge placeholders remain. The full 1.708 solver and its million-rule export were not replayed or formalized. The note supplies no new global algorithm or bound.

Jens Gramm posed the question. Falk Hüffner, Jens Gramm, Jiong Guo and Rolf Niedermeier developed the earlier graph-modification examples. Radovan Červený and Ondřej Suchý developed the path-cover generator and produced its rule export. OpenAI Codex prepared the literature comparison, local replay and Lean draft for the Formal Phylogenetics catalogue. No human mathematical review is recorded.
