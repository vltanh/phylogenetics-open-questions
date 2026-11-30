# Finite-lineage limits and exact likelihood reduction for locus-varying introgression

**Catalogue question:** `flouri2020.5`, [Flouri et al. (2020)](https://doi.org/10.1093/molbev/msz296), Discussion, “Variable Introgression Probability across the Genome,” p. 1218.

**Status: partial progress.** The package proves an exact reduction for an arbitrary distribution of inheritance probabilities at one pulse, supplies a two-call likelihood wrapper, and identifies the information available from an explicit two-lineage observation model. It does not implement the proposed extension in BPP or settle general network/sequence identifiability.

## Results

Let $P\sim\mu$ be the inheritance probability drawn independently for each locus. At a fixed pulse, conditional on $P=p$, each arriving lineage independently chooses its parent with probabilities $(p,1-p)$. Other demographic and observation mechanisms are independent of $p$.

1. **A sharp information statement for complete routing counts.** The mixture of the full $\operatorname{Binomial}(n,P)$ count distribution determines exactly the first $n$ moments of $\mu$. This holds for every probability measure on $[0,1]$, including continuous and singular laws.
2. **A likelihood reduction with a continuous genealogy bridge.** Every finite complete-history likelihood with at most $n$ parent choices depends only on these moments. The same statement holds for an arbitrary measurable complete-genealogy space, with coalescence times included, when its density factors into a $p$-independent coefficient times $p^a(1-p)^b$ and is jointly integrable. Fubini and the genuine probability-measure integrals are checked in Lean.
3. **An exact practical rule for two lineages.** Write $m=\mathbb E[P]$, $s=\mathbb E[P^2]$. For $m>0$, the law with weight $w=m^2/s$ at $x=s/m$ and weight $1-w$ at zero has the same first two moments. Thus every modeled two-lineage observation likelihood takes at most two fixed-$p$ evaluations. If $s=m^2$, one evaluation at $m$ suffices. For $m^2<s<m$, a second explicit rule has both nodes and both weights strictly inside $(0,1)$, avoiding endpoint networks.
4. **An actual coalescence-observation result.** A hybrid–donor early-coalescence probability and a hybrid–hybrid early-coalescence probability identify $(m,s)$ when the demographic parameters are known and informative. The excess within-hybrid probability over the fixed-mean model is exactly $(1-c)(a+b)\operatorname{Var}(P)$.
5. **A concrete information limit.** The distinct laws
   
   $$
   \tfrac12\delta_{1/4}+\tfrac12\delta_{3/4},\qquad
   \tfrac4{13}\delta_{1/8}+\tfrac9{13}\delta_{2/3}
   $$
   
   have the same first two moments and give the same likelihood under every modeled two-lineage observation kernel, for any finite number of independent loci. All their nodes and weights are strictly interior. They are unequal as probability measures, certified by their different third moments.

The count–moment criterion is classical binomial-mixture mathematics. The contribution here is the explicit coalescent observation interface, its constructive likelihood rules and information limits, and the formal verification. The literature review does not establish priority for these application-level observations.

## Model fidelity and remaining work

The six-history model includes both possibilities: the hybrid-descendant lineages may coalesce before the pulse and make one choice, or survive separately and make two choices. It is normalized and nonnegative, and it can be composed with any finite stochastic observation channel. The conditional likelihood may include subsequent coalescence and sequence evolution if it is independent of $p$. An additional theorem treats the full continuous genealogy integral with explicit product-integrability assumptions.

The **count converse** applies to complete latent routing counts. The **observable converse** applies to two stated coalescence-time events with known demographic probabilities. Neither asserts that routes are directly observed in DNA, that finite alignments recover coalescence times exactly, or that demographic parameters and the mixing distribution are jointly identifiable.

The formalization starts at the stated routing/conditional-density interface. The connection to the general MSci likelihood follows the published factorization; constructing the full network coalescent, substitution model and software likelihood from first principles remains outside this package. The endpoint rule requires a likelihood evaluator defined at zero or its continuous boundary extension. The strictly interior rule avoids that condition when the moment inequalities are strict.

Other open parts of the original question include production BPP integration, empirical evaluation, general network likelihood implementations, correlated inheritance probabilities at several pulses, dependence of demography or substitution rates on $P$, and sequence-level joint identifiability. The results concern independent locus-specific draws, not a single random parameter shared across all loci.

## Why this question

The older `jin2006.3` question was screened first. Its displayed-tree mixture motivates the one-choice affine case, but simply replacing a random probability by its mean would be too small a result and can be wrong if several choices share that probability. `snir2009.1` asks for broad NET-HMM optimization; no concrete improved algorithm was established in this pass. The selected Flouri question admits a stronger within-reach result involving multiple lineages, arbitrary laws, continuous genealogies, exact evaluation, and a sampling limit.

Later work was checked. [Flouri et al. (2026)](https://doi.org/10.1038/s41467-026-71057-z) already exploits beta conjugacy for a shared introgression parameter. That is different from drawing a new inheritance probability at each locus; this package makes no claim to introduce beta integration. Classical moment identifiability is discussed by [Holzmann, Munk and Zucchini (2006)](https://doi.org/10.1111/j.1541-0420.2006.00637_1.x). The MSci routing and coalescence-observation interpretation uses [Thawornwattana et al. (2023)](https://doi.org/10.1093/molbev/msad178).

## Contents

| Path | Purpose |
|---|---|
| `docs/paper.tex`, `docs/paper.pdf` | Draft paper, with every numbered mathematical statement mapped to Lean |
| `lean/InheritanceMoments/Defs.lean`, `ExtendedDefs.lean` | Shared theorem-free probability, routing, genealogy and quadrature definitions |
| `lean/InheritanceMoments/Moments.lean` | Arbitrary-law count characterization, integrability and moment bounds |
| `lean/InheritanceMoments/Genealogy.lean` | Continuous complete-genealogy reduction with Fubini |
| `lean/InheritanceMoments/Pulse.lean` | Six-history model, observation laws, moment recovery and variance effect |
| `lean/InheritanceMoments/Compression.lean`, `Interior.lean` | Exact quadrature and genuine indistinguishable probability laws |
| `lean/palomar/InheritanceMoments/` | Independent Challenge, proved Solution, Comparator configuration and metadata |
| `lean/scripts/Audit.lean` | Axiom checks for all public obligations and the substantive bridge lemmas |
| `lean/scripts/sync_challenge_defs.py` | Enforces identical public signatures and theorem-free shared-definition closure |
| `checks/likelihood_wrapper.py` | Exact rational nodes/weights and at-most-two-call evaluator wrapper |
| `checks/verify.py` | Independent rational checks of the executable interface |

## Reproduce

The toolchain and Mathlib revision are pinned in `lean/lean-toolchain` and `lean/lake-manifest.json`.

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
python3 scripts/sync_challenge_defs.py --check
cd ..
python3 checks/verify.py
```

The rational check covers 714 moment/rule cases, all six basis observation channels, call counts, normalization, observable inversion, variance effects, and the two indistinguishable laws. It uses only the Python standard library. It supplements the universal Lean proofs.

To use the wrapper, add `checks/` to Python's import path and supply a compatible fixed-inheritance locus likelihood:

```python
from fractions import Fraction as F
from likelihood_wrapper import evaluate_locus

value = evaluate_locus(F(1, 2), F(5, 16), fixed_p_likelihood,
                       strictly_interior=True)
```

Here `fixed_p_likelihood(p)` must satisfy the model interface above. The wrapper does not check biological assumptions or implement that evaluator.

The Palomar configuration names 35 independently stated obligations. Challenge imports only `ExtendedDefs`, whose local dependency closure is `Defs`; neither module contains local theorems or axioms. Solution imports the proved library and does not import Challenge. Placeholders occur only in Challenge. `definition_names` is empty because both sides use the same theorem-free definitions. The permitted foundational axioms are `propext`, `Quot.sound` and `Classical.choice`.

## Verification and authorship

Local native Lean compilation, statement-boundary checks, and exact-rational checks have been run. See the [verification record](docs/verification.md) and [axiom audit](docs/axiom-audit.txt); the enclosing PR records the current sandboxed Comparator outcome. No Palomar submission has been made.

This is an AI-assisted research draft prepared with GPT-6 Astra Pro/OpenAI Codex at the maintainer's request. It has not received external mathematical or biological review. Lean checks the formal statements; the explicit modeling boundary remains part of interpreting them.
