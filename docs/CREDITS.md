# Literature and provenance

Hein defined between strings for two input sequence sets in equations 2–4 and on p. 644 asked for a simultaneous comparison of more than two graphs. The paper extends his unit-cost model through the local star objective. [Hein (1990)](https://doi.org/10.1016/0076-6879(90)83041-7).

Nicolas and Rivals established exact median-string hardness already for binary singleton inputs. Han, Ko, Ng and Salomaa constructed a synchronized weighted automaton for regular-language consensus with a maximum-distance objective. Their fixed-k tractability uses the same product principle exploited in this additive-score algorithm. [Nicolas and Rivals (2005)](https://doi.org/10.1016/j.jda.2004.08.015), [Han et al. (2017)](https://people.cs.uchicago.edu/~timng/papers/consensus-lata2017.pdf).

Wehar's Proposition 4 reduces 3-SAT to intersection of binary tree-shaped automata representing the satisfying assignments of each clause. It gives the historical zero-score feasibility result on restricted automata. Our graphs use two Boolean states per layer and the sum of unit edit distances recovers every assignment's precise violation count. Replication and two opposite unit clauses extend the hardness to every constant approximation factor even after requiring positive optimum. [Wehar, Proposition 4](https://michaelwehar.com/documents/TreeShaped.pdf).

Searches covered the original paper, graph-to-graph alignment, generalized tree alignment, median/consensus over multiple languages, weighted automata and binary finite-automaton intersection. Repository draft directories and prior PR titles were checked. We found prior work for pairwise near-optimal centers, binary single-string median hardness, minimax multi-language consensus and zero-score intersection. We did not locate the stated assignment-cost-preserving edit-distance reduction or the positive-optimum gap for this width-two graph family.

The research agent wrote the mathematical arguments, executable dynamic program, oracle tests, paper and Lean package. The coordinating agent reviewed the mathematical problem and theorem scopes. Human peer review and independent external-kernel comparison are pending.
