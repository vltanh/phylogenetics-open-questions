# Sources and scope

Hein (1990) defines between-sequence graphs in equations 2–4 and proposes near-optimum comparison of two sequence sets on p. 644. His introductory unit edit cost is the cost used here. [Original chapter](https://doi.org/10.1016/0076-6879(90)83041-7).

Schwikowski and Vingron (2003) provide the historical weighted graph method. Section 6 introduces regular forks for the suboptimal construction. A regular center column has at least one corresponding input symbol. The unrestricted unit-edit language in this paper includes every possible center word. [Article](https://doi.org/10.1016/S0166-218X(02)00288-3).

Ng, Rappaport and Salomaa (2015), Proposition 2.2, give the standard layered NFA for edit neighbourhoods. Our unary-base, binary-alphabet example attains its rectangular state count for every radius and source length. The lower bound uses the accepting-path cut argument of Glaister and Shallit (1996). [Ng, Rappaport and Salomaa](https://people.cs.uchicago.edu/~timng/papers/neighbourhoods-dlt2015.pdf).

The literature search covered detour graphs and fork alignments, near-optimum sequence graph comparison, Levenshtein neighbourhood automata, and lower bounds on the number of NFA states for edit balls. The repository directories and historical PR titles were also checked. We located prior results for regular forks and the layered upper bound. We found no earlier source giving the insertion characterization, the sharp one-unit threshold, or the matching exact state lower bound for this family.

The research agent wrote the mathematical arguments, Lean draft, graph builder and independent finite checks. The coordinating agent compared the paper and challenge statement scopes before publication. No human peer review is recorded.
