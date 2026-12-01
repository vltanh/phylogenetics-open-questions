# Selection and source audit

Date: 2026-11-29. Scope: the catalogue family **Tree characterization,
compatibility and reconstruction**. Base: `0960bcc`.

The repository history, branches, and PRs were searched, including earlier
unmerged work. Existing MinRS/MinIS, decisiveness-probability, triplet-cover,
bi-rooted-quartet, and Leclerc fitting results were excluded.

| Candidate | Decision | Evidence or remaining obstacle |
|---|---|---|
| `bandelt1992.1` | Excluded | Earlier audit identified Berry–Bryant (1999) as prior solution. |
| `leclerc1995.5` | Excluded | Existing commit `3a72333` and PR #41 already study prescribed-MST fitting. |
| `leclerc1995.4` | Excluded | Choi et al. (2011), Lemma 8, and Kalaghatgi–Lengauer (2017) treat the MST/representing-tree relation and ties. |
| `king2003.1` | Checkpoint; no result PR | Clock-tree partial coverage reduces to selecting largest threshold components. The finite threshold dual is classical. A coalescent-point-process limiting curve was derived on paper, but novelty and complete formal coverage were not established. General random-tree behavior remains open in this work. |
| `huber2013.1` | Separate agent/package | Graph-only root-branching characterization; do not duplicate it here. |
| `kleinman2012.1` | Separate agent/package | Safety-radius conjecture; do not duplicate it here. |
| `parvini2020.4` | Selected | A direct elimination of omitted-color variables gives `O*(4^k)`, answering the precise locus-parameter improvement question. |

## Parvini sources checked

1. [ISBRA 2020 paper / public preprint](https://arxiv.org/abs/2002.09722):
   Proposition 1 connects the original locus hypergraph to non-decisiveness;
   Theorem 6 states the doubly exponential bound; Section 7 already uses
   absent-color variables in the ILP; Section 8 asks for improvement.
2. [2021 exact-algorithm preprint](https://arxiv.org/abs/2104.02103):
   improves the taxon-parameter exponent for uniform hypergraphs. It does not
   state the locus-parameter bound developed here.
3. [2022 journal record](https://doi.org/10.1109/TCBB.2021.3128381):
   abstract and bibliographic record checked. Full publisher text was not
   accessible in this session; this is a remaining priority-check limitation.
4. [Fischer–Pott 2025](https://doi.org/10.1007/s11538-025-01457-7):
   later discussion of the coNP-completeness and locus-parameter FPT results.
5. Targeted searches for single-exponential decisiveness, missing colors,
   and no-rainbow coloring parameterized by the number of edges found no
   matching published bound. Search absence is not proof of priority.

## Parked clock-tree calculation

For threshold-component sizes `L_i`, define `E_s = sum_i max(L_i-s,0)`.
The maximum number of leaves covered by `b` component-balls is
`min_s (b*s + E_s)`, the classical top-order-statistic dual. For a planar
clock tree, `E_s` also counts uncut windows of `s` consecutive gaps. Under
independent Bernoulli cuts with probability `p`, this suggests the limiting
minimum ball density for covered fraction `alpha`:

`c_p(alpha) = max_{s>=1} (alpha - (1-p)^s)/s`.

The first two identities have elementary deterministic proofs. A draft
stochastic proof uses finite-dependent strong laws and control of the
threshold tail, but this was not promoted to a new theorem package because
its bibliographic priority and stochastic formalization were not settled.
This checkpoint does not resolve `king2003.1` and does not claim a new
top-k optimization theorem.
