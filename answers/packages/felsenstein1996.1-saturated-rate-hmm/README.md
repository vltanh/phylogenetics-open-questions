# Saturating fixed and regional phylogenetic rates

The [manuscript](docs/paper.pdf) ([TeX](docs/paper.tex)) implements both saturation functions proposed by Felsenstein and Churchill on p. 100, Eqs. (31)–(32). A nonnegative parameter makes the rate product the boundary case and controls the finite cap away from that boundary. Prune the tree at the saturated rate, then run the original refresh HMM in `O(nK)` arithmetic for `n` columns and `K` hidden states. Both links compress the ratio between different codon-position rates as the regional rate grows.

For two rate states, a known Jukes–Cantor pair distance and two distinct positive multipliers in a periodic design, two same-phase triple distributions identify the saturation parameter, the two rates, and the hidden-chain parameters. These are population distributions. With only one multiplier the cap is underidentified. If the pair distance is left free, the recovered cap parameter and rates are expressed in its units.

A saturated model has a strictly positive finite-block distance from the two-rate product family under this design. If one multiplier is twice the other and both hidden rates are positive, the two bounded links also have distinct observable laws away from their common product boundary.

## Run the reference implementation

`python code/rate_hmm.py likelihood input.json` computes a scaled log likelihood for match and mismatch observations. An impossible observation sequence reports `null`. Provide `mismatches`, the repeating `multipliers`, regional `rates`, their `stationary` frequencies, the `persistence`, calibrated `distance`, cap parameter `gamma`, and `link` (`rational` or `exponential`).

```json
{
  "mismatches": [0, 1, 0, 1, 0, 0],
  "multipliers": [0.5, 0.7, 1.0],
  "rates": [0.3, 1.6],
  "stationary": [0.65, 0.35],
  "persistence": 0.8,
  "distance": 0.4,
  "gamma": 0.5,
  "link": "rational"
}
```

`python code/rate_hmm.py recover input.json` takes `period`, `distance`, `multiplier_p`, `multiplier_q`, `law_p`, `law_q`, and `link`. Each law lists probabilities of binary triples in lexicographic order from `000` to `111`, taken at the named phase one period apart. The inverse uses floating-point arithmetic and can be ill-conditioned with negligible persistence or almost equal emissions. The generic `forward_loglik` function accepts per-column pruning likelihoods from a larger tree.

`python checks/verify.py` compares forward likelihoods with direct enumeration and checks recovery from enumerated triple-law pairs, including zero saturation and a zero-rate class.

## Prior work and formalization

The original paper states both links and the HMM. The DNAML manual and the pinned DNAML and DNAMLK rate-table lines form the product of site and regional rates. PR #736 records the broader hot-spot and observed codon-category combination. Abraham, Gassiat and Naulet provide a general two-state HMM inversion from three observations, specialized here to periodic match indicators before recovering the bounded rate parameters. [Original paper](https://doi.org/10.1093/oxfordjournals.molbev.a025575) · [DNAML manual](https://phylipweb.github.io/phylip/doc/dnaml.html) · [DNAML source](https://github.com/felsenst/phylip/blob/bc7a67f7b525baf74b488085043996e1b45e1782/dnaml.c#L829) · [DNAMLK source](https://github.com/felsenst/phylip/blob/bc7a67f7b525baf74b488085043996e1b45e1782/dnamlk.c#L755) · [PR #736](https://github.com/vltanh/phylogenetics-open-questions/pull/736) · [Two-state HMM inversion](https://doi.org/10.1109/TIT.2022.3213429)

The [Lean project](lean/) proves the forward likelihood identity, bounded rate
properties and mismatch and phase inversion. It proves exact rational recovery,
constant-phase ambiguity, calibration scaling and the common product boundary
when distinct positive rates are compared at doubled phases. The manuscript
and checks cover full-block projection, the general exponential identification
argument and quantitative separation.

[Standalone Palomar source](palomar-source.zip) and
[SHA-256](palomar-source.zip.sha256).
