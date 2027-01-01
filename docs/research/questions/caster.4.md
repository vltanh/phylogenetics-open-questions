# CASTER under general time reversibility

Zhang, Nielsen and Mirarab ask in the [Discussion, p. 7](https://doi.org/10.1126/science.adk9688) whether single sites or site pairs can yield consistent weights without grouping nucleotides. Two independent columns conditional on one genealogy and substitution process suffice. The rates may vary by population and time. Each locus supplies its equilibrium frequencies, or one common equilibrium law can be estimated from the alignment.

For the proposed split $ab\mid cd$, compare $a,b$ in one column to $c,d$ in the other. A double match receives the reciprocal of the product of the matched letter frequencies. Average over orientations. The mean on a gene tree decreases as the sum of the two path lengths grows. The displayed split avoids crossing the internal edge twice.

A hidden multiplier with different probabilities on the same speeds can make the single-column distributions of all three quartets identical. For a fixed irreducible generator, a universal fixed single-site table exists exactly at a repeated eigenvalue. With independent population rate functions a fitted table works for any common generator and equilibrium law.

[Paper](../../../answers/packages/caster.4-reversible-quartets/docs/paper.pdf) · [Proof guide](../../../answers/packages/caster.4-reversible-quartets/CLAIM_MAP.md) · [Source and checks](../../../answers/packages/caster.4-reversible-quartets/README.md) · [Source audit](../../../answers/packages/caster.4-reversible-quartets/SOURCE_AUDIT.md)

The [standalone package](https://github.com/vltanh/phylogenetics-open-questions/tree/29b786226e463350f5bdd1ec8aa5d6cc90795995) has Lake project path `lean`. The [comparator](https://github.com/vltanh/phylogenetics-open-questions/blob/29b786226e463350f5bdd1ec8aa5d6cc90795995/lean/palomar/CasterGTR/comparator.json) sits beside the Challenge, Solution and formalization metadata.
