# Joint tree and alignment sampling with critical FID bridges

This draft addresses [`metzler2003.4`](../../../questions/metzler2003.4.json), Metzler's §6 proposal to use the critical fragment insertion–deletion model for joint tree and alignment inference. It retains the exact Table 1 pair bridge, conditional on both lengths and homologous flanks. Symmetry of the gap generating function makes the conditioned edge model independent of orientation. A separate proper prior specifies internal lengths, and pruning computes the observed-letter likelihood on the residue forest.

A nearest-neighbor interchange redraws only the changed bridges. Their probability factors cancel in the Hastings ratio. The same mechanism supports updates of internal lengths. The internal-length prior is a choice of this model alongside the globally anchored construction in Metzler et al. (2005), §3.6. The subcritical TKF2 likelihood used by Fleißner et al. (2005) and StatAlign is a distinct branch law. The catalogue's `hein2003.3` asks more broadly for a computable model with longer indels. Biological fit and elapsed-time performance of the new sampler remain open.

- [Manuscript PDF](docs/paper.pdf) and [TeX source](docs/paper.tex)
- [Lean statement inventory](LEAN.md) and [standalone Palomar draft](palomar-source.zip) with [SHA-256 checksum](palomar-source.zip.sha256)
- [Reference implementation](checks/critical_fid.py) and [exact finite checks](checks/verify.py)

Run `python3 checks/verify.py` from this package. The reference checks bridge sums and traceback, arbitrary-root likelihood on small trees, and NNI reversal and factor cancellation. Exact rational checks use supplied survival surrogates to exercise the algebra. A separate 60-digit check uses the exponential values from Table 1. The reference code checks the model and update components on small cases.

The-Anh Vu-Le directed the research. OpenAI Codex wrote the mathematical argument, reference checks and Lean draft. A separate Codex agent reviewed the reversal, pruning and NNI proofs. Metzler and the earlier tree-construction authors are credited in the manuscript.
