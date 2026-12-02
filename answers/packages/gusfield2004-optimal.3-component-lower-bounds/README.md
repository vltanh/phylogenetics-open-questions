# Component lower bounds with intersecting recombination cycles

Gusfield, Eddhu and Langley announce this result as future work in
§11, p. 211 of their 2004 journal article. The request is to bound the
number of recombination nodes in any network deriving the binary matrix
$M$, allowing its cycles to intersect. The author-hosted technical report
uses §12 for the same passage. Its original model specifies the
ancestral binary sequence and allows at most one mutation per site.
The 2004 exposition uses the all-zero root and explains how to recode
columns for any prescribed binary root.
[2004 journal article](https://doi.org/10.1142/S0219720004000521) · [Technical report, §12](https://csiflabs.cs.ucdavis.edu/~gusfield/exfinalrec.pdf#page=27)

Gusfield, Hickerson and Eddhu give the announced bounds in
*Discrete Applied Mathematics* **155** (2007), 806–830.
Section 3 of the author manuscript states the two bounds.

- **Theorem 3.1** applies when the root is unknown. Build the
  incompatibility graph with one vertex per site and a pairwise edge
  exactly when all four binary states occur in the two corresponding
  columns of $M$. If $c(M)$ is the number of its connected components
  containing an edge, then every network deriving $M$ has at least
  $c(M)$ recombination nodes.
- **Theorem 3.2** applies to the prescribed root $R$ of the original
  question. The conflict graph has an edge for a site pair if all three
  binary states other than the pair in $R$ occur in $M$. Equivalently
  this is the incompatibility graph for $M$ with $R$ adjoined as a row.
  The number $c_R(M)$ of connected components containing an edge
  lower-bounds the number of recombination nodes in every network
  deriving $M$ with ancestral sequence $R$. The paper also points out
  that $c(M)$ is still valid with a prescribed root, so one can take
  $\max\{c(M),c_R(M)\}$. Both counts can be computed in $O(nm^2)$
  time for $n$ rows and $m$ columns by scanning each site pair and
  finding the connected components.

[Published article](https://doi.org/10.1016/j.dam.2005.05.044) · [Author manuscript, §3](https://csiflabs.cs.ucdavis.edu/~gusfield/cclowerbound.pdf#page=5)

The source uses the binary single-mutation-per-site model and permits
each recombinant to inherit its value at each site from either parent.
That includes the original single-crossover case and leaves the
intersection pattern of cycles unrestricted. The quantities bound the
number of recombination **nodes**, rather than counting all crossover
breakpoints inside a multi-crossover event. These statements quantify
over all networks in their respective root regimes, which is the scope
of the original request. [Model and bounds, §§1–3](https://csiflabs.cs.ucdavis.edu/~gusfield/cclowerbound.pdf#page=3)

The 2007 paper credits an earlier announcement at CSB 2003 and
independent work of Bafna and Bansal. In their §3, Theorem 2,
Bafna and Bansal prove the corresponding root-unknown bound from
the number of nontrivial conflict-graph components, using their
four-gamete edge definition. Searches by stable ID and by the paper
and theorem terms did not find a dedicated catalogue outcome or pull
request for this question. [Bafna–Bansal (2004)](https://cseweb.ucsd.edu/~vibansal/RecBounds/tcbb04.pdf)
