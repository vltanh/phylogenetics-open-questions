# Collapsed Gibbs windows for TKF91 leaf homologies

An exact Gibbs update samples the homology partition of observed leaf residues at fixed tree and model parameters. Choose a window using positions in the observed words, then lock every complete class touching its exterior. The sampler marginalizes compatible evolutionary histories and draws batches of observable homology classes. State-independent mixtures of these windows are reversible. Windows containing at most one residue per row give irreducibility under strictly positive model factors, and a full window draws from the entire posterior.

A crucial detail is that one canonical TKF91 event can emit several distinct classes. The implementation cuts independent `N` events away from homologous `H` components, then checks each emitted block against the locked classes. It uses the event path weights from the positive HMM and their projection to homology structures.

## Source and prior work

- Lunter et al. pose the Gibbs question just before introducing their Metropolized independence move, pp. 2 and 4. Their state is the leaf residue equivalence relation. [Lunter et al. (2005)](https://doi.org/10.1186/1471-2105-6-83)
- Sections 7–8 and Appendices A and C of Lunter, Miklós, Song and Hein prove the canonical history representation and supply the normalized positive event model. Their one-state recurrence has signed cancellation factors, while Appendix C gives a positive path model from which exact conditional weights can be summed. [Lunter et al. (2003)](https://doi.org/10.1089/106652703322756122)
- Holmes and Bruno and Jensen and Hein sample ancestral sequences or branch alignments as part of their Gibbs methods. [Holmes and Bruno](https://doi.org/10.1093/bioinformatics/17.9.803) · [Jensen and Hein](https://www3.stat.sinica.edu.tw/statistica/J15N4/J15N43/J15N43.html)

## Files and verification

- [Manuscript in TeX](docs/paper.tex) and [PDF](docs/paper.pdf).
- [Rational TKF91 compiler](checks/tkf91.py) and [collapsed window sampler](checks/sampler.py). The reference interface takes rational TKF91 event factors and stationary substitution matrices on an ordered binary tree. The proof uses the exact real probabilities of the model. Exponential dependence on taxa and the reachable prefix lattice limits larger instances.
- [Executable verification](checks/verify.py) runs with `python3 checks/verify.py`. It compiles a genuine rational three-leaf TKF91 example, checks exact normalization and a multi-class event, and compares the total to the independent one-state recurrence. It compares constrained fibers to unconditional filtering and checks local-window connectivity.
- [Lean proofs](lean/CollapsedHomology/Main.lean) cover the lock condition, summation under an event-history equivalence, silent matrix closure, batch probabilities, detailed balance, prefix encoding and connectivity of legal partitions. The manuscript applies these statements to the canonical TKF91 model and proves positivity of the required histories.
- [Comparator](lean/palomar/CollapsedHomology/comparator.json), [Palomar metadata](lean/palomar/CollapsedHomology/formalization.yaml), [standalone source archive](submission/palomar-submission.tar.gz) and [SHA-256 checksum](submission/SHA256SUMS). From `lean/`, run `lake build` and `lake env lean scripts/Audit.lean`.

Gerton Lunter, István Miklós, Alexei Drummond, Jens Ledet Jensen and Jotun Hein posed the question. Lunter, Miklós, Yun S. Song and Hein devised the canonical event model. The-Anh Vu-Le directed the investigation.
