# When joint pairwise counts retain the entire phylogenetic alignment

Roch defines a distance-based procedure by its access to the complete collection of exact empirical pair-state tables from the same alignment. The draft gives a finite logarithmic lower bound even for one homogeneous balanced family. It also shows that under a uniform terminal-emission bound, the exact joint tables reconstruct the unordered site patterns, with exponentially small failure at sublinear sequence length. For CFN, exact Hamming counts suffice to recover the sign-complement orbit, which has the same phylogenetic information because the model is sign-symmetric.

The exact decoder enumerates sign directions in a rank-\(k\) Gram span, so its running time is polynomial in taxon count for \(k=O(\log n)\). The result covers finite alphabets and varying internal parameters. It does not apply to independently estimated, rounded, or truncated distances. Larger sequence lengths beyond the stated finite error bound is outside the equivalence proof.

Roch's later Theorem 3 proves a matching logarithmic upper bound on sufficiently short discretized trees. The column-enumeration algorithm uses the binary subspace method of Slawski, Hein and Lutsik. The new lemma gives a uniform guarantee with independent signs whose biases need not be identical, and the cross-state tables recover the full alphabet. [Original question and Definition 7](https://doi.org/10.1109/FOCS.2008.77) · [Roch, 2013](https://arxiv.org/abs/1108.5781) · [Slawski, Hein and Lutsik](https://arxiv.org/abs/1401.6024)

- [TeX manuscript](docs/paper.tex) and [PDF](docs/paper.pdf).
- [Exact Python implementation](checks/decode.py) accepts complete integer pairwise tables, including diagonal tables formed from the marginals. Run `python3 checks/verify.py` for 64 exact alignment recoveries and the Hamming and rejection checks.
- [Lean definitions](lean/PairwiseAlignment/Model.lean) and [five draft statements](lean/PairwiseAlignment/Results.lean) cover rigidity, the decoder, the Hamming orbit and the finite counting inequality. Five proof bodies are unfinished.
- [Pinned standalone Palomar archive](submission/palomar-submission.tar.gz) and [SHA-256](submission/SHA256SUMS). Lean v4.37.0-rc1 and Mathlib `31ce06eaadf4a200c0e1407c5f10953cf606b8f8` are pinned. Lean compilation and Comparator were deferred.

Sébastien Roch posed the original question. The-Anh Vu-Le directed the investigation. OpenAI Codex derived the result and prepared the draft and implementation.
