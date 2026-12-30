# Choosing the distribution

At fixed $X$ and $r$, fixing the internal names would weight each class by $q!/|\mathrm{Aut}_X|$. The orbit sum in [the manuscript](paper.pdf) removes this weight. The expected automorphism estimate is applied to the entire labelled degree class. Its leaf-preserving orbits bound the number of networks from above. The distinct-edge construction gives the matching lower bound with no restriction or independence assumption on a conditioned pairing.

## Why growth of the leaf set requires another estimate

The distinct-edge argument runs out of positions for large leaf sets. Ordered lists permit arbitrarily many leaves per edge. On an asymmetric simple generator, nonconsecutive entries give different insertion edges after the deletions, including on a common path. Every generator with repeated edges needs at least one occupied position on a chosen parallel pair. That event has probability at most $2\ell/(M+\ell-1)$ under uniform list systems.

Counting decomposable networks with a chosen cherry increases the lower bound by a factor $1+\binom{\ell}{2}/(M+\ell-1)$. Dividing by this factor makes the preceding error at most $2/\sqrt M$ uniformly in $\ell$. Bounded reticulation numbers use a fixed generator with every list nonempty, or cyclic orders in the unicyclic case.
