# Research ledger: holder2008.1

## Selection

The question is a 2008 theoretical gene-tree postprocessing problem. It admits a broad complexity boundary with actual posterior trees, making it a higher-impact target than a small model-specific example. Two alternatives were screened but not developed: `xie2011.1` on stepping-stone schedules/bias, where thermodynamic-integration followups require a careful novelty audit; and `lemmon2002.2` on metaGA limiting distributions, which requires recovering the exact stochastic algorithm before a meaningful theorem can be stated.

## Original question and prior results

Holder, Sukumaran, and Lewis, *A justification for reporting the majority-rule consensus tree in Bayesian phylogenetics*, Systematic Biology 57(5):814–821 (2008), DOI 10.1080/10635150802422308, asks about power-emphasizing losses at alpha at most one half. Its expected-risk identity and majority rule are already known. The paper also identifies alpha zero with an NP-hard maximum-support/asymmetric-median problem.

Phillips and Warnow (1996), DOI 10.1016/S0166-218X(96)00071-6, gives asymmetric median hardness and a binary-input hardness result. Page 315 also discusses the Nelson basis objective W(C)-|C| and its hardness; normalization by the profile size k gives alpha=1/k. Generic shifted-support optimization is therefore prior work too. A reduction with a freely shrinking penalty would not adequately distinguish new work from these results. The author's primary PDF is https://tandy.cs.illinois.edu/asmt-phillips-warnow.pdf.

Hamada et al. (2011), DOI 10.1371/journal.pone.0016450, and Hamada–Asai (2012), DOI 10.1089/cmb.2011.0197, supply the gamma-centroid connection. The latter explicitly identifies the lack of an efficient method in the gamma-greater-than-one regime. The present objective equivalence transfers the fixed-positive-penalty hardness to every fixed rational gamma greater than one.

The literature screening found no prior source proving the exact fixed-positive-alpha, empirical-binary-input statement used here. This is a scoped research finding, not a guarantee of exhaustive bibliographic novelty.

## Routes and improvements

1. **Arbitrary support weights:** rejected as insufficient. Prescribed split marginals need not be jointly realizable by tree distributions.
2. **Graph-as-clades plus singleton posterior states:** realizable, but each split's support shrinks with graph size; does not settle a fixed positive penalty.
3. **Single odd subdivision plus cyclic cover:** gives regular support arbitrarily close to one half, but the pulled-back independent sets need not dominate at original vertices. A binary refinement can introduce an absent candidate split.
4. **Perturbative binary dilution:** would preserve the optimal cardinality if all accidental candidate supports were sufficiently small. This requires an unnecessary gap/size estimate.
5. **Doubled oppositely oriented odd paths:** retained. Every vertex sees both neighbor colors, so all pulled-back cycle covers dominate. Missing candidates are forbidden in every refinement, and support remains exact.
6. **Cyclic caterpillar refinements:** retained. A common shift across all nodes uses only a polynomial number of trees. Every extra clade belongs to one cyclic residue class at one coarse node. The rigorous bound is floor(M/k)+1 hits and consequently frequency at most 2/K.

The precise universe contains K+1 dummy taxa, K private taxa per graph vertex, and all ordered vertex pairs as potential markers. Dummy 0 is the outgroup. Nonedge markers are ordinary root leaves. This quadratic representation matches Lean literally and keeps every child count at least K.

## Mathematical strengthening

Starting from planar cubic independent set gives a planar positive-split incompatibility graph of maximum degree six. Every original edge supplies a cycle of length 4*ell+2; other cycles are longer. Increasing the fixed ell gives any fixed desired girth. Thus restricted local conflict and lack of short cycles do not remove exact hardness.

The main question is settled as an exact complexity dichotomy for the stated empirical-posterior input. Practical heuristics, parameterized algorithms, approximation of the gain, and generative-model posterior restrictions remain meaningful directions.

## Formalization boundary and review

The source draft proves the actual expected-loss decomposition, graph-to-clade equivalence, domination under arbitrary hierarchy refinements, support-gap optimization/extraction, odd-path upper bounds, doubled-path endpoint-score cleanup, explicit cycle-cover regularity/independence/domination, cyclic interval counting and mixing, and centroid objective equivalence. Challenge and Solution state the same targets and import canonical theorem-free definitions.

Still not bundled into a Lean construction theorem: the concrete doubled-subdivision graph and color map; graph-path lower-bound witness assembly; a binary tree datatype with refinement-to-clade extraction; the NP-completeness encoding and polynomial-time bounds. Those arguments are fully supplied in the paper and independently exercised by exact finite implementations. They are not custom axioms or omitted Lean theorem bodies. The metadata describes the limited formal scope.

No Lean compilation was requested or performed. The proof source may contain elaboration/API errors. Automated exact checks and static source checks are evidence of mathematical/source review, not kernel verification. A second agent reviewed every step of the paper reduction, including the planar/girth strengthening, and found no mathematical defect.
