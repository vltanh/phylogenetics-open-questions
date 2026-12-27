# Clade counts under exchangeable multiple mergers

**Question:** `allman2011-clades.1` (2011), extending clade results to exchangeability-preserving variants of the multispecies coalescent, including Lambda coalescents.

**Status:** a verified arbitrary-taxon result for an explicit finite merger model; the full continuous-time multispecies extension remains open in this package.

## Result

For a genealogy, count the clades containing each pair of sampled leaves. At a species triple cut with resolved pair `ab`, let `δ` be the mass of histories in which an actual clade containing `a,b` but excluding `c` formed below the cut. The finite model proves

\[
S(a,b)-S(a,c)\ge\delta,\qquad S(a,c)=S(b,c).
\]

Positive `δ` therefore reads the rooted triple from the expected clade-count matrix. Clade marginals determine this matrix by summing the probabilities of clades containing the pair.

The proof does not assume the desired expected-score inequality. It verifies that:

- legal partition mergers produce a laminar genealogy and never create the same nonempty clade twice;
- event rewards equal actual clade counts;
- per-subset weights depending on active lineage count and merger arity give a permutation-equivariant path law;
- delayed lineage arrivals preserve the symmetry, represented by activation of dormant singleton tokens;
- expanding lineage tokens into disjoint descendant leaf blocks preserves the tagged score, even when those blocks have different sizes;
- a real pre-cut resolved clade gives a deterministic advantage of at least one.

The companion Lambda result sums rates over **actual merger subsets containing two tagged lineages**. For any real linear functional `L` on polynomials, that total is `L(1)`, independent of the number of other lineages. The finite atomic case gives the total mass of the atomic Lambda measure, with nonnegative subset rates for nonnegative weights and locations in `[0,1]`.

## Scope relative to the original question

The 2013 STAR paper already proves the ordinary Kingman result and the clade-count interpretation. Those are prior work. This package handles genuine multifurcating merger histories and verifies the model-to-score argument at arbitrary cardinality.

The Lean model is finite. It permits arbitrary finite activation schedules and per-subset path weights. A probability interpretation additionally requires nonnegative weights and normalization; the algebraic identities hold without normalization. The main inequality uses nonnegative resolved-component weights and structural resolved-clade witnesses.

The following are **not claimed as formally completed**:

- the construction and disintegration of an arbitrary continuous-time, branch-specific Lambda multispecies process into these finite cut laws;
- the continuous-time identity `δ = 1 − exp(−Σₑ Λₑ([0,1]) ℓₑ)`;
- a verified whole-tree algorithm or statistical concentration theorem;
- every invariant and parameter-identifiability extension requested in the 2011 article.

The paper states exactly this boundary. The original catalogue question should remain open, with this directory recorded as partial progress.

## Files

| Path | Purpose |
|---|---|
| `docs/paper.tex`, `docs/paper.pdf` | Draft paper; all numbered results match the Lean theorem chain |
| `lean/ExchangeableClades/Defs.lean` | Merger histories, activation schedules, path weights and scores |
| `lean/ExchangeableClades/ModelDefs.lean` | Leaf-block expansion, clade marginals and cut mixtures |
| `lean/ExchangeableClades/LambdaDefs.lean` | Polynomial and atomic Lambda kernels |
| `lean/ExchangeableClades/Hierarchy.lean` | Forest preservation and deterministic resolved-clade advantage |
| `lean/ExchangeableClades/Histories.lean` | Legal histories yield genuine, nonduplicated clades |
| `lean/ExchangeableClades/Exchangeability.lean` | Derived covariance and unresolved-triple score equality |
| `lean/ExchangeableClades/Model.lean` | Actual leaf-genealogy bridge and clade-marginal formula |
| `lean/ExchangeableClades/Main.lean` | Quantitative cut gap and strict triple recovery |
| `lean/ExchangeableClades/LambdaRates.lean` | Actual-subset tagged-pair rate identities |
| `lean/palomar/ExchangeableClades/` | Independent Challenge, forwarding Solution, comparator configuration and v0.4 metadata |
| `checks/verify.py` | Exact rational checks on genuine small multiple-merger laws |
| `notes/research-status.md` | Source audit, established results, and parked extensions |

## Reproduce

The project pins Lean `v4.37.0-rc1`; `lake-manifest.json` pins the matching Mathlib commit.

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
python scripts/sync_challenge_defs.py --check
cd ..
python checks/verify.py
```

The fidelity script checks a theorem-free shared definition closure, proof-independent Challenge imports, exact Challenge/Solution statement identity, and absence of project proof placeholders. Challenge placeholders are intentional Palomar goals; the solution and proof modules contain none. The axiom audit permits only `propext`, `Quot.sound`, and `Classical.choice`.

The independent Python check uses exact fractions throughout. It checks eight four-taxon Lambda laws, tagged-pair rates for 2–10 active blocks, delayed activation, unequal descendant-block expansion, and the clade-marginal identities.

For the actual sandboxed Palomar comparison with the pinned toolchain:

```sh
cd lean
lake comparator --config=palomar/ExchangeableClades/comparator.json --json
```

Put the pinned Lean toolchain's `bin` directory on `PATH` so that its bundled NanoDa executable is found. The configuration enables NanoDa. Sandbox availability and comparison success must be reported from the actual comparator run, separately from a successful `lake build`.

## Primary sources

- Allman, Degnan and Rhodes (2011), [Determining species tree topologies from clade probabilities under the coalescent](https://doi.org/10.1016/j.jtbi.2011.08.006), especially the exchangeability extension proposed on page 97.
- Allman, Degnan and Rhodes (2013), [Species tree inference by the STAR method and its generalizations](https://doi.org/10.1089/cmb.2012.0101), especially Theorem 3.2 and Proposition 5.1.
- Pitman (1999), [Coalescents with multiple collisions](https://doi.org/10.1214/aop/1022874819), for the per-subset Lambda rate convention.
- Eldon and Degnan (2012), [Multiple merger gene genealogies in two species](https://doi.org/10.1016/j.tpb.2012.05.001).
- Zhu, Degnan, Goldstien and Eldon (2015), [Hybrid-Lambda](https://doi.org/10.1186/s12859-015-0721-y).

This is an AI-assisted research draft. Lean checks the formal statements; no human expert review or journal acceptance is implied.
