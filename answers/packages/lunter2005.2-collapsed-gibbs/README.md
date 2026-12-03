# Collapsed Gibbs windows for TKF91 leaf homologies

An exact Gibbs update samples the unordered homology structure on the observed leaves at fixed tree and model parameters. Choose a window using positions in the observed words, then lock every complete class touching its exterior. The sampler marginalizes all compatible evolutionary histories and draws only batches of observable homology classes. It uses no sampled ancestral sequence, ancestral alignment, or hidden state path. State-independent mixtures of these windows are reversible. Single-residue windows give irreducibility under positive model factors, and a full window gives a posterior refresh on general positive support.

A crucial detail is that one canonical TKF91 event can emit several distinct classes. The implementation cuts independent `N` events away from homologous `H` components, then checks each emitted block against the locked classes. It uses the event path weights from the positive HMM and their projection to homology structures.

## Source and prior work

- Lunter et al. pose the Gibbs question just before introducing their Metropolized independence move, pp. 2 and 4. Their state is the leaf residue equivalence relation. [Lunter et al. (2005)](https://doi.org/10.1186/1471-2105-6-83)
- Sections 7–8 and Appendices A and C of Lunter, Miklós, Song and Hein prove the canonical history representation and supply the normalized positive event model. Their one-state recurrence has signed cancellation factors, while Appendix C gives a positive path model from which exact conditional weights can be summed. [Lunter et al. (2003)](https://doi.org/10.1089/106652703322756122)
- Holmes and Bruno and Jensen and Hein sample ancestor or branch alignments as part of their Gibbs methods. PR #1070 documents the later Metropolis–Hastings solution to a different question about combining fixed-tree alignment moves with TKF91 phylogeny and parameter moves. Exact-ID and semantic searches of the repository and all-state PRs found no existing package for the collapsed Gibbs question. [Holmes and Bruno](https://doi.org/10.1093/bioinformatics/17.9.803) · [Jensen and Hein](https://www3.stat.sinica.edu.tw/statistica/J15N4/J15N43/J15N43.html) · [PR #1070](https://github.com/vltanh/phylogenetics-open-questions/pull/1070)

## Files and verification

- [Draft paper in TeX](docs/paper.tex) and [PDF](docs/paper.pdf).
- [Rational TKF91 compiler](checks/tkf91.py) and [collapsed window sampler](checks/sampler.py). The reference interface takes rational TKF91 event factors and stationary substitution matrices on an ordered binary tree. The proof uses the exact real probabilities of the model. Exponential dependence on taxa and the reachable prefix lattice limits larger instances.
- [Executable verification](checks/verify.py) runs with `python3 checks/verify.py`. It compiles a genuine rational three-leaf TKF91 example, checks exact normalization and a multi-class event, and compares the total to the independent one-state recurrence. It compares constrained fibers to unconditional filtering and checks local-window connectivity.
- [Lean definitions](lean/CollapsedHomology/Defs.lean) and [eight uncompiled statements](lean/CollapsedHomology/Main.lean) cover the lock condition, canonical projection, silent closure, batch probabilities, detailed balance, prefix count encoding and local connectivity. The paper and Python compiler give the biological-model bridge to the cited event HMM. All eight theorem proof bodies are unfinished.
- [Standalone Palomar archive](submission/palomar-submission.tar.gz) and [SHA-256 checksum](submission/SHA256SUMS). Lean v4.37.0-rc1 and Mathlib `31ce06eaadf4a200c0e1407c5f10953cf606b8f8` are pinned. Lean elaboration, kernel verification and Comparator are deferred.

Gerton Lunter, István Miklós, Alexei Drummond, Jens Ledet Jensen and Jotun Hein posed the question. Lunter, Miklós, Yun S. Song and Hein devised the source event model. The-Anh Vu-Le directed the investigation. OpenAI Codex developed the collapsed update, proof, checker and draft Lean statements.
