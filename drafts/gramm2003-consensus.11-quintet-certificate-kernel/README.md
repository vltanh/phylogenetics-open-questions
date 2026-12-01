# Certifying quintet votes for minimum quartet inconsistency

**Claimed theoretical solution for gramm2003-consensus.11.** This package
gives a polynomial kernel for complete unweighted Minimum Quartet
Inconsistency and safe per-quartet resolution domains for every error
budget. The linear-taxon size guarantee was already implied by published
quartet cleaning and is credited as prior work. The contribution is the
certifying vote-domain preprocessor. Comparative practical performance
is unmeasured. [Original question](https://d-nb.info/973911271/34#page=120) ·
[Source and scope review](RESEARCH.md) · [Paper](docs/paper.pdf).

For each quartet q and fifth taxon x, omit q from the quintet and look up
the missing resolution from the other four. A quintet with no completion
abstains. A resolution a survives exactly when

$$
(n-4)+\mathbf{1}[a\ne Q(q)]\le V_q(a)+k.
$$

Every feasible tree survives these domains. For n>=2k+4, all domains of
a yes-instance are singletons, enabling validated decoding. Every
unresolved instance has at most 2k+3 taxa. The source-format adapter
`reduceMQI(n,Q,k)` in [checks/reduce.mjs](checks/reduce.mjs) returns an
actual MQI instance, using fixed four-taxon YES and five-taxon NO outputs
with budget zero. Thus the global bound is max(5,2k+3) taxa and
O((k+1)^4) implicitly indexed quartet entries. The original vote routine
is unchanged.

The domain test becomes vacuous when k>=n-3: all three resolutions pass
for every quartet. The theoretical kernel remains valid because such an
input is already bounded in terms of k. No improvement of the prior size
bound, weighted/sparse input result, or empirical speedup is claimed.

## Verification and reproduction

All seven original targets pass the pinned Lean 4.37.0-rc1 build,
exact-target axiom audit and Comparator using NanoDa and Lean default
kernels. The enforcing audits check all 20 declarations independently in
the canonical and standalone Solution environments, including generated
helpers; their source/proofs are identical. Only the standard logical
axioms occur. The original definitions, seven signatures and Challenge/
Comparator configuration are preserved.

```sh
node checks/check.mjs
node checks/check_reduction.mjs
python3 checks/audit.py
python3 checks/build_submission.py --check
cd lean
lake build
lake env lean scripts/FullAudit.lean
lake env lean scripts/SolutionAudit.lean
lake env lake comparator --config=palomar/QuintetKernel/comparator.json
```

The source-format adapter passes 738 finite equivalence/size/parameter
checks against independent five-taxon feasibility enumeration, including
243 high-budget full-domain cases and the fixed zero-budget NO instance.
The original checker verifies the 15 quintet words, 105 six-taxon trees,
3,255 zero/one-error decodings and 729 five-taxon budget cases. Node and
Python’s standard library suffice for the algorithm/archive checks;
PyYAML and jsonschema are required by the static metadata checker.

The formal targets verify the finite table and abstract domain counting.
The tree realization, the clean-vote hypothesis for the implemented votes,
five-local consistency, tree reconstruction, kernel packaging and runtime
are manuscript arguments using cited background. The JavaScript refinement
to Lean is not proved. See [verification boundary](docs/VERIFICATION.md),
[standalone checks](SUBMISSION.md) and [credits](docs/CREDITS.md).
