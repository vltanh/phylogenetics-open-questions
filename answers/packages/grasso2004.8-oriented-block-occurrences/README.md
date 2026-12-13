# Signed block alignment and occurrence confidence

[PDF](docs/paper.pdf) · [TeX](docs/paper.tex) · [Standalone Palomar source](submission/source.tar.gz)

An ordinary directed partial-order alignment cannot identify every homologous occurrence through arbitrary inversions, order switches or duplicated blocks. The draft retains each occurrence separately and aligns it to an orientation-aware dictionary family. Given a fixed dictionary, bounded edit distance, and unknown boundaries, a prefix graph finds a maximum-coverage, minimum-edit decoding. A count distinguishes possible block occurrences from those present in every optimum.

The conditional class supports all five large edit types named by the question. The benchmark in this package is synthetic over an artificial alphabet. It does not infer an unknown dictionary or resolve orthology among copies. The linked published evidence includes ABA's cyclic graphs for shuffled and repeated domains, Cactus whole-genome alignment and the Alignathon evaluations.

Run `python checks/verify.py` for 381 exhaustive decoding comparisons and 200 five-edit tests. Four draft Lean proofs remain unfinished. Lean compilation and Comparator were deferred. [Credits and proof scope](docs/CREDITS.md)
