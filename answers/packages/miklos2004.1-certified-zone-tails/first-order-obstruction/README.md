# A first-order state bound for the reversible Long Indel model

[Miklós, Lunter and Holmes](https://doi.org/10.1093/molbev/msh043) ask for a quadratic-time single-character pair HMM approximation. For one reversible Long Indel law allowed by the source, the whole-window deletion rate at ancestral length \(n\) is \(1/n\). Its short-time joint empty-descendant probabilities have a scaled Hilbert Hankel matrix. A fixed-state HMM has bounded Hankel rank on that slice.

For every fixed state bound \(S\), all sufficiently short positive branch times require a probability error of at least \(c_S t\) at one of the first \(2S+1\) ancestral lengths. The constant is explicit in the determinant and trace of a finite matrix. The same lower bound applies to total variation of the joint word-pair laws. A positive geometric mixture with infinitely many support points gives the same obstruction. A separate corollary establishes a finite witness for arbitrary nonrational rate laws, with a witness length that can depend on the law.

The result concerns first-order short-time accuracy. Finite-state approximations with first-order error, state counts chosen as a function of accuracy, and the finite chop-zone certificate in [PR #1250](https://github.com/vltanh/phylogenetics-open-questions/pull/1250) remain compatible with the lower bound.

    python checks/verify.py
    python checks/package.py

The exact checks reproduce the whole-window tail, Hilbert determinants, explicit positive constants and finite-mixture ranks. Lean v4.37.0-rc1 and Mathlib 31ce06eaadf4a200c0e1407c5f10953cf606b8f8 are pinned. The Palomar schema is v0.4 at 99c678e569c7c4c0772db297c5ddd5e4c9b6322e with SHA-256 25ff6b25ca4511635aff4443cf20480c15e59dddf19591c730950b442ea54fce.

[TeX](docs/paper.tex) · [PDF](docs/paper.pdf) · [Theorem map](docs/theorem-map.tsv) · [Palomar source](submission/palomar-source.zip)

Five draft Lean proofs remain unfinished. The matrix-bound Lean statement takes the proved continuous-time derivative as input. The joint total variation consequence and the formal power series corollary appear in the manuscript. Lean and Comparator execution were deferred.

István Miklós, Gerton Lunter and Ian Holmes posed the question and supplied the model. The-Anh Vu-Le directed this work for Formal Phylogenetics. OpenAI Codex derived the lower bound and prepared the manuscript, checks, and draft Lean.
