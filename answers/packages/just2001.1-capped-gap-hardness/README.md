# Hardness for gap penalties that rise and then level off

Fix the Just and Della Vedova alphabet \(\{A,C,T\}\) and cost one for the mismatches \(A,T\) and \(T,A\), with zero cost for every other letter pair. Compute the sum-of-pairs score over induced alignments by deleting double-gap columns for each pair. A nonempty gap run of length \(r\) costs \(h(r)\), whether internal or terminal. Assume \(h\) is a fixed, exactly polynomial-time evaluable rational tariff with \(h(1)=2\) and \(h(r)\ge 2\) for positive \(r\). For this fixed scoring scheme, the score-threshold problem is NP-complete for unrestricted and gap-0 alignment, and the optimization problem in either variant has no polynomial-time approximation scheme unless \(\mathrm{P}=\mathrm{NP}\). Gap-0 aligns words by shifting them without internal gaps. [Original question, §2](https://doi.org/10.1089/106652701753307511) · [Just and Della Vedova, Theorem 3](https://doi.org/10.1287/ijoc.1040.0093) · [Cubic Max-Cut, Theorem 4.2](https://doi.org/10.1016/S0304-3975(98)00158-3)

The claim includes \(h(r)=2+\min(r-1,H)\) for any fixed positive integer cap parameter \(H\). It also implies hardness when an input tariff family contains one such fixed choice, by restricting all reduction instances to that tariff. The letter costs and tariff can be scaled together by a positive rational. The argument uses charged terminal runs and the specified nonmetric table. With all letter costs zero and equal input lengths, the gapless alignment instead has cost zero.

## Cubic graph construction

Let \(G\) be a simple cubic graph on \(k\ge 12\) vertices and let \(B=\lfloor k/6\rfloor\). Use one word and one mirror word for each vertex. All words have the same length. For each edge, allocate a block of \(B\) even positions. Place \(A\) in one endpoint word and \(T\) in the other at every position in its block. For each vertex, allocate another block of \(k^3\) even positions with \(A\) in its word and \(T\) in its mirror. Fill all other positions with \(C\). The word length is polynomial in \(k\). This is the edge and mirror construction of Just and Della Vedova with integer block sizes. [Author manuscript, §4](https://citeseerx.ist.psu.edu/document?doi=0bf1c0e2d374a6baa2fd904c9281138d7836ce31&repid=rep1&type=pdf#page=8)

For a cut with \(U\) uncut edges, shift the vertex word according to its side of the cut and put its mirror on the opposite side. The shifts put one leading or one trailing gap in each row. The two shift classes each have \(k\) rows. In a pair with the same shift, projection removes the shared gap and leaves no run. Different shifts give one single-position run in each row, for a pair charge of four. The one-position offset places every non-\(C\) letter opposite \(C\) or a gap. The same-shift vertex pairs contribute \(B U\) in mismatches, and no mirror block contributes mismatches. Thus the benchmark score is exactly \(4k^2+B U\) under either the constant charge two or \(h\). The benchmark is feasible in both variants.

## Exact decoder bound

Take an alignment of score below \(k^3\), and group rows by the set of columns occupied by letters. Rows in the same class retain their original alignment when projected to the pair. A vertex row and its mirror must lie in different classes, since their mirror block would contribute \(k^3\) mismatches if their supports were identical. Every class consequently has size at most \(k\). Each pair of rows in different classes incurs at least one gap run in each row, since their supports have the same cardinality and are distinct. If the class sizes are \(s_i\), the number of cross-class pairs equals

```math
P=k^2+\tfrac12\sum_i s_i(k-s_i).
```

Let \(T\) be the number of rows outside the largest two classes, taking one of the classes arbitrarily first in case of a tie. Every other class has size at most \(2k/3\), since its size occurs at least three times as a lower bound among the class sizes. The terms from the two largest classes are nonnegative, so \(4P\ge 4k^2+(2/3)kT\).

Let \(Z\) be the number of edges with both endpoint words in the same class. Such edges contribute \(BZ\) mismatches. Decode a cut by putting the vertices whose words lie in the largest class on one side and all other vertices on the other. An uncut edge between distinct classes must have an endpoint word outside the two largest classes. Each of those endpoint words has degree three. If the decoded cut has \(W\) uncut edges, then \(W\le Z+3T\). Since \(3B\le 2k/3\), the total score is at least

```math
4P+BZ \;\ge\; 4k^2+BZ+3BT \;\ge\; 4k^2+BW.
```

## Complexity consequences

A benchmark always has score at most \((17/4)k^2<k^3\), since \(|E|=3k/2\) and \(B\le k/6\). The optimum in either variant therefore equals \(4k^2+B U_*\), where \(U_*\) is the minimum number of uncut edges. The map with threshold \(4k^2+B u\) reduces cubic Max-Cut with at most \(u\) uncut edges to the decision problem. Graphs with \(k<12\) can be decided directly and mapped to fixed yes or no instances. A legal alignment is a polynomial-size certificate because every column contains a letter and there are only as many such columns as input letters. Pair projection and rational tariff evaluation give a polynomial-time score verifier.

For \(0<\delta\le 1\), an alignment within factor \(1+\delta\) of the optimum also scores below \(k^3\). Applying the decoder bounds \(W-U_*\) by \(\delta(4k^2/B+U_*)\), which is at most \(50\delta k\) since \(B\ge k/12\). Cubic Max-Cut is APX-hard and its maximum cut is at least \(3k/4\), by averaging a random partition. Choosing \(\delta\) proportional to the requested relative cut accuracy would therefore turn an alignment PTAS into a cubic Max-Cut PTAS.

## Reproduction

Run `python -B checks/verify.py` for exact checks of projected runs, graph benchmarks, support classes and decoded cut costs on synthetic instances. The [Lean claim map](CLAIM_MAP.md) records the verified model and arithmetic. The [standalone archive](palomar-source.zip) includes the Lean project and Comparator.

Just and Della Vedova supplied the cubic graph construction. The-Anh Vu-Le directed the research. OpenAI Codex derived the tariff transfer and exact decoder bound.
