# A rigid-core test for reconstruction from two leaf cards

**Question:** `vaniersel2018-leafreconstructibility.7`, *Induced subtrees and decks*.

**Status: Partial.** The finite criterion, its broad decoration class, and the exact finite counting results below are claimed, pending independent mathematical review. The catalogue's almost-all statement is **not** claimed solved. The Lean proofs are source-reviewed drafts; compilation, elaboration, kernel checking, the axiom audit, and Comparator were not run.

## Main result

Two simple leaf cards determine a unique common reconstruction when their double-deleted common core is rigid and the two recorded missing-leaf insertion edges are distinct. The proof applies even to simple nonbinary competitors of a different vertex count. It uses the actual raw leaf-deletion operation, retaining parallel edges under suppression.

This gives an effective certificate: compute the two common cores, identify them by their unique labelled isomorphism, test rigidity, and compare the two suppression edges. For binary-network inputs these tests reduce to bounded-valence graph isomorphism; the polynomial-time consequence uses [Luks's algorithm](https://doi.org/10.1016/0022-0000(82)90009-5). The included finite checker uses exact backtracking and is not an optimized implementation of that algorithm.

The criterion yields a broad class. Start from **any simple asymmetric graph** and attach the labelled leaves by subdividing distinct edges. Then every pair of leaf cards determines the decorated graph among simple graphs with the same raw cards. If the base has more edges than leaves, each single card has a nonisomorphic simple completion on **exactly the same vertex set**. The source proves rigidity of all decorated subcores, the actual deletion identities, and the competitor classification; these are not hypotheses disguised as a graph representation.

For a three-connected cubic base these constructions give binary phylogenetic-network examples. The formal model does not define connectedness or the original blob-contraction condition. Its exact lower-bound conclusion is a second **simple graph**; the network-membership interpretation is explained in prose and is outside the submitted endpoints.

## Exact counting progress

The source constructs a bijection from original leaf/cubic-stub pairings, on the event of distinct nonadjacent leaf parents, to parent choices, pendant-stub choices, and a reduced cubic pairing with distinct oriented marked edges. For $q$ internal vertices, $\ell$ leaves and $m=q-\ell$, it proves

$$
|E|=(q)_\ell\,3^\ell\,|\mathcal P_{3m}|\,
       (\lfloor3m/2\rfloor)_\ell\,2^\ell.
$$

The reduced pairing has exactly constant fibres. The source also proves the finite marking bound $\Pr(\text{hit }D)\le\ell|D|/M$ and its average over actual pairings, and the exact finite orbit identity

$$
\Pr_{\Omega/\Gamma}(B/\Gamma)
=\frac{\mathbb E[|\Gamma_\omega|\mathbf1_B]}{\mathbb E[|\Gamma_\omega|]}
\le\Pr_\Omega(B)+\mathbb E[|\Gamma_\omega|-1].
$$

The final pairing cardinality remains explicit in the submitted count; the usual double-factorial formula is not a separately submitted theorem.

## Why the question remains Partial

The proposed limit fixes the leaf set and lets reticulation number tend to infinity, with the uniform law on network isomorphism classes. The finite results suggest that the reconstruction number should be exactly two with probability tending to one. Completing that application still requires:

- defining the precise network class and proving membership of the generated graphs;
- assembling the graph-event, defect-expectation, and conditioning estimates;
- constructing the actual relabelling action and proving that its quotient and stabilizers are the intended network classes and leaf-fixing automorphisms.

The generic orbit result is not a substitute for these identifications. Classical cubic simplicity, connectivity, and expected-automorphism results are recorded in the [candidate research note](docs/asymptotic-research-note.md), with the unfinished steps explicit. No hypothesis simply saying that almost all labelled networks are reconstructible is used.

## Literature and repository audit

The original question is in [van Iersel and Moulton (2018), Section 10](https://ueaeprints.uea.ac.uk/id/eprint/67326/1/leaf_reconstructible_SIDMA.pdf). Their fixed-level, growing-leaf result uses another asymptotic regime. The [2019 nonreconstructible-network construction](https://doi.org/10.1007/s00285-019-01405-9) disproves a universal conjecture, not the almost-all question. The search did not locate a published solution of this question or an earlier repository attempt at this row. These are search findings, not a guarantee of exhaustive novelty.

See [literature audit](docs/literature.md) and [repository audit](docs/repository-audit.md). Older work on a different induced-subtree row was explicitly excluded before this question was selected.

## Deliverables

- [Paper PDF](docs/paper.pdf) and [LaTeX source](docs/paper.tex).
- [Finite Lean development](lean/TwoCard/Main.lean), with the full operation, isomorphism, pairing, and finite-probability modules under `lean/TwoCard/`.
- [Independent Palomar Challenge](lean/palomar/RigidCoreTwoCards/Challenge.lean), [Solution](lean/palomar/RigidCoreTwoCards/Solution.lean), [metadata](lean/palomar/RigidCoreTwoCards/formalization.yaml), and [Comparator configuration](lean/palomar/RigidCoreTwoCards/comparator.json).
- [Independent exact checker](checks/verify.py), [recorded results](checks/results.json), and [source review](docs/source-review.md).
- [Submission archive](submission.zip), [SHA-256 manifest](SHA256SUMS), and [submission instructions](SUBMISSION.md).

## Checks performed

The independent standard-library checker verifies all ten pairs of five leaves on an asymmetric cubic example, all 420 binary/direct-attachment inverse candidates, five alternative one-card completions on the identical vertex set, the four same-edge collision classes in that example, and retention of parallel edges after suppression. It enumerates 136,080 original pairings at two parameter values and verifies all 39,690 regular-event round trips and their exact constant fibres.

```sh
python3 checks/verify.py
python3 lean/scripts/sync_package.py --check
python3 lean/scripts/check_package.py
python3 checks/build_submission.py --check
```

These checks do not invoke Lean. The 22 Challenge statements are copied exactly from the library, with independent primitive definitions and only the supporting proofs needed to make those definitions well formed. The library and Solution contain no intended proof holes or added axioms; Challenge holes are deliberate targets. The pinned toolchain is Lean `v4.37.0-rc1` with Mathlib commit `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`.

Research and writing were assisted by OpenAI Codex agents. Human mathematical endorsement and Palomar acceptance are not claimed.
