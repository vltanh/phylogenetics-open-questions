# Independent switching in tree-child networks

[Paper](docs/paper.pdf) · [TeX](docs/paper.tex) · [Formalization map](docs/FORMALIZATION.md) · [Verification](checks/VERIFICATION.md) · [Local checks](SUBMISSION.md)

**Claimed** for [francis2018-identifiability.3](../../../questions/francis2018-identifiability.3.json) on the binary tree-child class of [Francis and Moulton](https://doi.org/10.1016/j.jtbi.2018.03.011) with neither root child a reticulation. Every edge of a resolution contributes a mutation step. The initial parent choices are independent and uniform. Rates may lie anywhere in the closed unit interval.

For at least two leaves and unknown mutation fidelity in the open unit interval, a one-site marginal at each leaf pair identifies the graph and fidelity outside a finite algebraic set. A deterministic pair across the root calibrates the mutation on any supplied graph. Landmark pairs then recover the rate at each named reticulation from the distribution at adjacent sites.

At every admissible fidelity a model without half rates is identified against every competitor. The mutation parameter and the number of reticulations may differ between fits. The symmetric hidden Markov argument includes frozen and periodic chains.

A bit with switching probability one half is fresh at every site. The other bits are persistent. For fits with `r,s` persistent bits, a block of length `2^r + 2^s - 1` determines whether the full word laws agree. It identifies the persistent transition and averaged emission rows up to relabelling. On alphabets with at least three letters, a centered triple moment distinguishes pure rows from averages over fresh choices. The binary argument uses integer path lengths and a four-leaf identity.

An adjacent-site law admits at most one fit per graph. A separate [finite certificate](checks/verify_six.py) proves that one-site pairs distinguish every pair of labelled graphs through six leaves, even with different fidelities and half rates on both graphs. It uses exact polynomial comparisons outside Lean. The existence of a collision on larger graphs with half rates on both sides remains open.

For each fixed leaf set and alphabet, the [collision procedure](checks/collisions.py) describes all coincidences of full laws without comparing word blocks. It enumerates the finite algebraic candidates for the two fidelities. For specified fresh subsets, a collision at some remaining rates occurs exactly when the sets of averaged rows agree. Freezing all persistent coordinates gives a witness. The unique matching of rows determines which Walsh characters overlap. Their bias products give a parity system for the signs and a homogeneous linear system for the negative logarithms of the absolute biases. These systems describe every matching rate pair, including endpoint rates.

The results describe population laws and give no guarantee for a single realized alignment.

The [companion variant](https://github.com/vltanh/phylogenetics-open-questions/tree/main/answers/packages/francis2018-identifiability.3-independent-switching/variants/francis2018-identifiability.3-finite-block-switching) treats known mutation, including exact rational inversion and a small-switch argument. The parent package is self-contained. Its [exception certificates](checks/exceptions.py), [graph tests](checks/verify_profiles.py) and [conditional emission tests](checks/verify_conditioned.py) use exact arithmetic.

The mathematical review is AI assisted. Lean, verified Con-Ron and NanoDa check the formal targets. The [formalization map](docs/FORMALIZATION.md) specifies the finite channel hypotheses. The paper constructs the witnesses on directed networks.
