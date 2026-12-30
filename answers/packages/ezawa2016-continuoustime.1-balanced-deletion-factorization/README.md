# Nonlocal deletion rates with factorable pairwise alignment probabilities for every ancestor

**Proposed resolution** of [ezawa2016-continuoustime.1](../../../questions/ezawa2016-continuoustime.1.json). See [Theorem 6.1](docs/paper.pdf) and the [source](docs/paper.tex).

A length-dependent deletion model violates rate locality while preserving the exact product of isolated-history factors for every ancestor and duration. Each active region admits alternative deletion lengths. Opposite changes in their rates cancel in the sum over event orders for each alignment. The exit rate drops by one at every event. A separate balance criterion characterizes single-site deletion generators with the independent rate-one law from a fixed full ancestor.

## Example

Start with a word of length 11. The left deletion removes one or two sites immediately after the first site. The right deletion removes three or six sites immediately before the last site. Each region acts at most once. A preserved site separates the regions.

The initial rate of each choice is $1/2$. After a right deletion, the corresponding left choice has rate $(1+\epsilon)/2$. In the opposite order, the corresponding right choice has rate $(1-\epsilon)/2$. The other choices have the complementary rates. For $0<|\epsilon|<1$ these are positive and depend on the remote event. Each pair of choices has probability $(1-e^{-t})^2/4$ by time $t$. The remaining length encodes the available events.

For conditional pairwise alignment probabilities in Ezawa R6, the conjunction of conditions (i) and (ii) is sufficient but unnecessary. The counterexample violates (i) and retains (ii). The factors are evaluated on each actual ancestor. This does not establish invariance of isolated factors across different ancestors or address marginal likelihoods on trees.

## Verification

Lean checks the layout encoding, rate dependence, exit increments, forward equations and uniqueness for every initial layout, positivity of allowed rates, normalization and the isolated-history product for sets of deletion runs, including impossible positions and inert lengths. It also proves the single-site balance criterion and the smaller-ancestor failure formula. The paper interprets the finite states as sequences and uses the finite Markov chain correspondence.

The pinned Lake build and axiom audit pass for the library and Solution. Local Comparator accepts the Solution against the independent Challenge with Lean, NanoDa and verified Con-Ron.

See the [theorem map](THEOREM_MAP.md), [source correspondence](RESEARCH.md), [checks](VERIFICATION.md) and [local verification instructions](SUBMISSION.md).
