# Source audit

Colbourn and Kumar, PDF p. 5, under “Weighted selection of 3-way alignments,”
ask which `(v,3,1)`-packing delivers a strong SP lower bound at low cost.
They assign each triple its exact excess over the three pair optima. Reusing
a pair would double-count its contribution. The two hillclimbing methods
in Methods either choose a maximal-size packing before evaluating any of
its chosen triples or compute all triples to approximate the strongest
weighted packing. The running example has 816 triples, an all-triple
average gain of 23, and a reported heuristic packing gain of 47. Conclusion
reports that tested pairwise alignment features were comparable to random
selection. The present result uses certified pair-conditioned scores
rather than a predictor trained on sequence features.
[Colbourn and Kumar](https://doi.org/10.1186/1471-2105-8-140).

Hohwald, Thayer and Korf, IJCAI 2003 §3 and Fig. 2, partition the pairs
into singles and edge-disjoint triples for suffix lower bounds in
best-first search. Kececioglu §2 formalizes ordered trace compatibility
and Miller §§2–3 treats merging pair alignments under consistency.
The weak-order rule computes the exact excess pair cost for each relation
by forward/suffix distance grids. The pivot upper bound preserves both
fixed projections and optionally minimizes the remaining pair within
each pivot interval. [Hohwald et al.](https://ijcai.org/proceedings/2003/176),
[Kececioglu](https://www2.cs.arizona.edu/~kece/Research/papers/K93a.pdf),
[Miller](https://doi.org/10.1093/bioinformatics/9.2.169).

The exact computational selection problem with arbitrary triangle
weights is already hard. Holyer’s triangle edge-partition special
case is recovered by assigning unit weights to graph triangles, zero to
the other triples, and asking for gain equal to one third of the edge
count. This gives no assertion about realizability by strings. Erlebach,
Hoffmann and Kammer study exact queries for general feasible-set
optimization under interval uncertainty. The draft makes the input
intervals from alignment costs and uses a pair-capacity packing
comparison to choose which full dynamic programs to run.
[Holyer](https://doi.org/10.1137/0210054) and
[Erlebach et al.](https://www.sciencedirect.com/science/article/pii/S0304397515010865).

Rosenberg (original reference 23), Methods and Results, compares reference
alignment accuracy and evolutionary distances across simulated
three-sequence trees. The present target is a cost bound under a fixed
SP objective. The repository audit checked the exact question ID, live
and closed pull requests, and related triple-packing and SP-bound
formulations. [Rosenberg](https://doi.org/10.1186/1471-2105-6-278).

The guarantee uses finite strings, additive column pair scores, and
linear gaps. The included prototype uses unit mismatch and gap costs.
Runtime savings and interval tightness for the native benchmark sizes
remain to be measured. General supplied-weight packing hardness and a
guarantee of few queries are different issues.
