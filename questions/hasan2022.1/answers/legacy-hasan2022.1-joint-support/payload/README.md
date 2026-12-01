# Joint covariance sampling for phylogenetic placement

**Status: Partial.** Question `hasan2022.1` asks for joint parametric resampling of a
query's distances instead of independent distance draws. This package supplies an
explicit sampler with exactly the covariance of a finite tree Markov model.
Empirical support calibration and model estimation remain open.

For `r` states and `C` classes after conditioning on the query nucleotide, the
sampler takes **O(C r² N)** arithmetic operations per draw for at most `N` vertices
per class and `m ≤ N` reference scores. With arbitrary repeated outputs the general
bound is O(sum_c r² N_c + C r m). It avoids an `m × m` covariance matrix and Cholesky decomposition.
For `K` supplied categories one can use `C = K r`, including zero-weight classes
in the preprocessing bound; the implementation skips their factor draws.
The finite-source proof permits arbitrary stochastic edge matrices, nonbinary
and non-clock trees, zero transition probabilities, real site scores, and supplied
mixtures with different topologies, vertex counts, or attachment positions.

The key distinction is between covariance and distribution: the sampled vector is
Gaussian. Its mean/covariance match the stated site-score model; its finite-sample
sampling distribution is generally different. JC distance correction is available
as an explicitly first-order linearization.

## Exact source-to-factor construction

1. Start with a categorical root law.
2. Add each child through the actual joint source law
   `p'(history, child) = p(history) P(parent_state, child)`.
3. Propagate a centered state vector by `G_child = Pᵀ G_parent + ε`.
4. For each parent-state/child-state pair, independent innovations have coefficient
   `sqrt(π_parent[a] P[a,b]) (e_b − P[a,:])`.
5. Project onto the reference site scores and add the between-class mean component.

The complete covariance factor is proved inductively from the finite nucleotide
law, without assuming that the desired final covariance is correct. The local
innovation is applied in O(r²), using row sums, rather than separately summing r²
vector contributions for every state.

## Mixture scope matters

- **Site classes:** each site draws its own category; all covariance scales by `1/L`.
- **Alignment classes:** a supplied category is chosen once for the whole alignment;
  within-category covariance scales by `1/L`, and between-category covariance does
  not. Query nucleotides still vary independently per site.

The two scopes have separate executable modes and literal finite-product proof
statements. A two-rate JC example has one-site cross-covariance `1/128` despite
unshared query-to-reference paths. For three sites it becomes `1/384` in site mode
and remains `1/128` in alignment mode.

## Run

```sh
python checks/verify.py
python checks/joint_sampler.py checks/example.json --sites 1000 --replicates 5
python checks/joint_sampler.py checks/example.json --sites 1000 --class-scope alignment
python checks/joint_sampler.py checks/example.json --jc-linearization --exact-moments
python checks/source_audit.py
```

The input JSON supplies a parent-before-child tree, reference-node indices and
finite model categories. Each category supplies a root state distribution and a
stochastic transition matrix for every edge. Optional category-specific `parents`
and `references` permit different source trees. Optional `scores` have shape
`output_reference × query_state × reference_state`; the default is mismatch.
Weights and entries accept rational strings. The dense exact-moment option is a
small-instance reference calculation, not the scalable sampling path.

## Paper and formal draft

- [Paper](docs/paper.pdf), [LaTeX](docs/paper.tex): eleven numbered results.
- `lean/JointSupport/`: actual finite laws, source moments, factor induction,
  mixtures, independent-site products and JC finite-state checks.
- `lean/palomar/JointSupport/`: independent Challenge, matching Solution,
  Comparator configuration and formalization metadata.
- [Submission instructions](SUBMISSION.md): pinned dependencies and review gates.
- [Status](STATUS.md), [selection/literature audit](SELECTION.md),
  [verification](VERIFICATION.md).

**Lean is a source-reviewed, uncompiled draft.** No Lean elaboration, kernel check,
executed axiom audit, Comparator, NanoDa, or external Palomar submission is claimed.
The formal scope consists of the precise finite-source algebraic statements and
independent-product identities. The Gaussian/CLT facts, operation counts, model
estimation, a typed tree fold, padding/reindexing bookkeeping and Python implementation are not claimed
as extracted or kernel-verified results.

## Prior work and attribution

Bulmer's 1989 JC covariance, Gil's 2014 covariance work, linear latent-tree moment
methods, total covariance, and normal linear transformations are established
mathematics. Aliatimis et al. (2026) already use Gaussian covariance sampling for
METAL support. The proposed contribution is the explicit sparse construction and
placement application, not those underlying identities; priority remains
uncertified. The source question and all these references are identified in the
paper and SELECTION.md. PARNAS's earlier solution of an operational representative
count question is also recorded there.

AI-assisted research and writing: GPT-6 Astra Pro in ChatGPT Work/OpenAI Codex.
No human has checked this draft line by line.
