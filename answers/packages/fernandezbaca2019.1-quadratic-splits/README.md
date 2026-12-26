# Sharp worst-case totals of smaller forest trees

In the single-level HDT(0) implementations of BuildNT and PPSS, charge a tree-edge deletion the vertex count of the smaller tree immediately after the edge is cut. The charge is incurred even when a replacement edge is available. The total charge has a sharp quadratic worst case in sparse input size over the processing orders allowed by the specifications. It measures temporary forest sizes. A successful replacement search can visit fewer vertices. [The question and the search model, §§2.2.3, 4, 7 and 8](https://doi.org/10.3390/a12030053)

## Upper bounds

Let \(N\ge 1\), \(m\) and \(c\) be the initial vertex, edge and connected-component counts of the maintained graph. Each original edge can be deleted at most once, and cutting a spanning tree produces at most \(\lfloor N/2\rfloor\) vertices on the smaller side. The total is therefore at most \(m\lfloor N/2\rfloor\).

For a real graph disconnection, charge the vertices in its smaller side one unit each. Each vertex's component at least halves on a charged step and never grows, so the total charge on genuine splits is at most \(N\lfloor\log_2 N\rfloor\). The 2019 BuildNT analysis uses this halving argument for maintaining semi-universal data. A successful replacement is a non-bridge deletion and decreases the cycle rank \(r=m-N+c\) by one. Deleting a non-tree edge also decreases it by one. Bridge deletions preserve the rank, as do removals of isolated vertices. The total number of successful replacements is at most the initial rank. This gives the upper bound

```math
N\lfloor\log_2 N\rfloor + r\lfloor N/2\rfloor.
```

For a sparse graph the first bound is quadratic in the graph size. BuildNT's display graph has size linear in the source profile size. In PPSS, the graph after trivial-column filtering has a vertex for each taxon and retained character, and an edge for each known one. An explicit matrix has at least as many cells as the maintained edge count. The original specifications supply the graph constructions and preprocessing. [Genuine split charges and input models](../fernandezbaca2019.1-component-split-bounds/README.md) · [Source, §§3 and 4](https://doi.org/10.3390/a12030053)

## BuildNT on binary profiles

For \(k\ge 2\), use the rooted triples \((a,(b,x_i))\) with distinct private taxa \(x_i\). Their display graph contains internally disjoint paths \(a-r_i-s_i-b\), with a private tip \(x_i\) at each \(s_i\). Include a binary input tree on \(a\) and \(k\) new private taxa, and another on \(b\) and \(k\) other private taxa. Each private tree meets the rest of the display graph only at its attachment taxon. A compatible supertree has root subtrees consisting of the private tree on \(a\), and the private tree on \(b\) combined with a binary tree on the \(x_i\). Restricting it to each source taxon set gives the stated input tree. The display graph has \(7k+2\) vertices and \(8k\) edges, and the profile has size \(\Theta(k)\).

Every input-tree root is semi-universal at the root position. In the successor batch, defer the two private roots. While a connector remains, the spanning-tree path from \(a\) to \(b\) uses one intact connector. Remove that connector's root \(r_i\), starting with either child edge of \(r_i\). The first deletion cuts the forest path, leaving all vertices of one private tree on each side. Each side has at least \(2k+1\) vertices. A replacement exists exactly when another intact connector remains. Finish deleting the root's other edge and the isolated root before choosing the next connector. The deleted roots prevent processed connectors from joining \(a\) to \(b\), so the construction forces a first-cut charge of at least \(2k+1\) for each of the \(k\) connector roots. The order is legal for every starting forest and each replacement choice because it can follow the current forest path. [BuildNT successor order, §4.1](https://doi.org/10.3390/a12030053)

## PPSS on constant-row matrices

Use five taxa \(a,a',b,b',o\). Take \(k\) characters of each of three types, with ones on \(\{a,a'\}\), \(\{a,b\}\), or \(\{b,b'\}\), respectively. Each column has zero on \(o\) and unknown entries elsewhere. Each column has two ones and a zero, so it survives the trivial-column filter. Completing all unknown entries on the four taxa other than \(o\) to one gives the same four-taxon clade for every character. The explicit matrix has \(15k\) cells. [Trivial columns and duplicate input characters, §§3.3 and 6.1](https://doi.org/10.3390/a12030053)

In the PPSS ones graph, \(o\) is isolated. In the component containing \(a,b\), each character is semi-universal because its zero set is disjoint from the component's taxon set. Defer the characters of the flanking types. The left group meets the rest of the graph only at \(a\) and the right group only at \(b\), so the entire groups remain on the respective sides of any cut on the forest path between \(a\) and \(b\). That path uses one unprocessed middle character. Delete its incident edges, starting with either one. The first cut gives a smaller tree of at least \(k+2\) vertices. Repeating over the \(k\) middle characters gives a total of at least \(k(k+2)\) in a graph with \(3k+5\) vertices and \(6k\) edges. [PPSS, §4.2](https://doi.org/10.3390/a12030053) · [Pe’er et al., Algorithm A](https://doi.org/10.1137/S0097539702406510)

The constant-row family retains repeated columns, as in the reported experiments. If distinct columns are required, use \(\lceil\log_2 k\rceil\) additional isolated taxa and differentiate copies by zero versus unknown on those rows. Completing unknowns on those taxa to zero preserves the same four-taxon clade. The maintained graph has the same edges and the charge remains quadratic in its size. The expanded explicit matrices have \(\Theta(k\log k)\) cells, giving \(\Omega(L^2/\log^2 L)\) on that family for matrix size \(L\).

## Reproduction and scope

The lower bounds quantify over legal orders that may depend on the forest. Expected totals require a distribution over inputs or choices. Actual replacement probes and the running time of a particular HDT(0) implementation use a different cost. The later linear-time IDPP algorithm works on an explicitly supplied matrix using batched character deactivation and genuine component-split charges. [Published scope](../fernandezbaca2019.1-component-split-bounds/README.md)

Run `python -B checks/verify.py` for exact forest traces, component charges, and checks of both input constructions. The [Lean claim map](CLAIM_MAP.md) gives the verified numerical scope. The [standalone package](palomar-source.zip) contains the Lean project and its Comparator.

David Fernández-Baca and Lei Liu posed the smaller-tree question. The-Anh Vu-Le directed the research. OpenAI Codex developed the lower-bound constructions, cycle-rank argument and verification package.
