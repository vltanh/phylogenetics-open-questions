# Maximum compatible subset is hard with one binary input

This draft resolves `ganapathysaravanabavan2001.3`. Exact Cover by 3-Sets reduces to maximum compatible subset for two trees on identical leaf labels. One input is binary, and the other has at most one vertex of unrestricted degree. The proof covers rooted and unrooted compatibility.

The reduction replaces each source set by a private baseline and three occurrence lists. Local conflicts cap the benefit of partially represented sets, and full representations form a disjoint packing. The appendix gives a concrete false positive to the threshold in the earlier published construction.

Read the [paper](docs/paper.pdf), [TeX source](docs/paper.tex), and [research record](docs/RESEARCH.md). Run `python -B checks/verify.py` from this directory to check the synthetic examples. The [submission notes](SUBMISSION.md) describe the pinned standalone source archive and Lean draft.

Ganeshkumar Ganapathysaravanabavan and Tandy Warnow posed the question. The threshold audit and new construction use ideas from Jotun Hein, Tao Jiang, Lusheng Wang and Kaizhong Zhang. OpenAI Codex assisted with proof development, source review, exact checks and Lean statements under The-Anh Vu-Le's direction.
