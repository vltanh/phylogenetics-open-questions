# Decoder-induced underalignment

A partial answer to **nute2019.1**. The residue-weighted column decoder shipped in BAli-Phy 2.3.8 can underalign even when the full posterior and the reference are correct. The synthetic example gives expansion 5/4, precision 1 and recall 6/7. Each posterior draw has the correct column count. The decoder combines singleton columns from different draws and leaves out the ambiguous homologous pair.

The observed point alignments admit worlds in which every missing reference pair has the same explanation, for each of the three proposed explanations. This is an identifiability result about point scores. It gives no empirical frequency for the mechanisms on the study's protein sets. The draft also gives signed recall and expansion decompositions that can be evaluated using the same retained draws as the published decoder.

- [Draft paper](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Exact finite checker](checks/verify.py)
- [Draft Lean statement map](docs/FORMALIZATION.md)
- [Standalone pinned Palomar source](submission/palomar-source.zip)

Run `python checks/verify.py` to enumerate the historical decoder's six compatible paths on the synthetic sample, verify the unique optimum and check the score decompositions. The checker implements the documented path objective. It does not rerun BAli-Phy on biological sequences. Dryad lists the benchmark and decoded alignments, but the public file endpoint returned HTTP 403 and the listed files do not document retained posterior draws.

Lean v4.37.0-rc1 and Mathlib commit 31ce06eaadf4a200c0e1407c5f10953cf606b8f8 are pinned. All six proof bodies are marked unfinished. Lean elaboration and Comparator execution were deferred.

Michael Nute, Ehsan Saleh, and Tandy Warnow posed the question. Benjamin Redelings and Marc Suchard developed BAli-Phy. The-Anh Vu-Le directed the current work. OpenAI Codex developed the arguments and drafted the paper, verification and Lean.
