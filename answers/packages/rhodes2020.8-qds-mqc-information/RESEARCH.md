# Status and next questions

The sharp randomized score of 17/2 applies to the specified six-taxon pair. A general complete-input bound remains open.

The original question asks broadly whether QDS is better or worse than maximum quartet consistency. The results here establish that the fixed QDS summary cannot support universally exact MQC optimization, even with unlimited time or a redesigned distance method. This settles a concrete comparison of the information available to the two frameworks.

The following remain open in this package:

1. A sharp worst-case approximation guarantee for matrix-only decoders over all complete inputs and arbitrary taxon counts. The `k`-block extension is sparse and does not settle this.
2. Statistical risk comparisons under realistic quartet estimation errors, missingness and biological generative models. The adversarial complete examples are not claimed to be typical MSC samples.
3. A minimal additional statistic that repairs MQC decision information while retaining a useful computational advantage. Keeping all quartet identities trivially repairs it, but may defeat the motivation.
4. A complete characterization of distance-summary fibers for larger taxon sets, and a generating set for all summary-preserving trades. The three-quartet trade is one explicit family, not a full kernel theorem.
