# Unweighted directed Fitch arc completion

This package addresses the **arc-addition** part of catalogue question
**gei2017.1** (Geiß et al., 2018). It proves a concrete reduction showing
NP-completeness even when the input graph is a tournament, with a tunable
approximation transfer. Arc deletion and unrestricted editing remain open here.

## Main result

Let T be a tournament on n original vertices, and let p be its minimum feedback
vertex set size. Add M new vertices forming a transitive tournament, and direct
every original vertex towards every new vertex. The resulting graph A_M(T) is
still a tournament, on exactly n+M distinct vertices.

For every M > 0, its minimum unweighted Fitch arc-addition cost satisfies

\[
Mp \le \operatorname{OPT}(A_M(T)) \le Mp+n^2.
\]

The lower bound comes from **every** Fitch completion: choose an anchor with the
fewest added arcs to original vertices. The originals it does not reach admit
a strict increasing rank along all source arcs, and thus form a transitive
subset. If the returned feedback vertex set has size d and completion cost is C,
then M d ≤ C.

The upper bound constructs a literal marked rooted tree from any transitive
source subset. Its anchor-to-original additions are exactly the excluded
originals, repeated M times; all other additions lie inside the n original
vertices.

Choosing M=n²+1 gives the exact decision equivalence, for 0≤k≤n,

\[
T\text{ has a transitive subset of size at least }k
\iff
A_M(T)\text{ has a completion of cost at most }M(n-k)+n^2.
\]

The target has O(n²) vertices and O(n⁴) explicit adjacency entries. Standard
tournament feedback vertex set hardness and published Fitch recognition give
the NP-completeness consequence.

## Approximation strength

The formalization also proves an integer-scaled transfer. If p>0, M>0,
t n²≤M and q C≤a(M p+n²), it extracts a feedback vertex set of size d satisfying

\[
tq\,d \le a(tp+1)\le a(t+1)p.
\]

For positive q,t, a completion approximation of ratio a/q therefore transfers
with loss at most 1+1/t. Choosing fixed t arbitrarily large and M=t n²+1 yields
a polynomial-size approximation-scheme reduction.

With the cited tournament-FVS source hardness, this implies APX-hardness under
approximation-scheme reductions, no PTAS unless P=NP, and Unique-Games hardness
for every fixed ratio below two. These complexity consequences are external
corollaries of the verified finite inequalities. **No L-reduction with
size-independent scaling constants is claimed.**

## Exact tree semantics

A marked tree is represented by prefix-free leaf addresses and a finite list of
marked entering edges. An arc x→y holds exactly when some marked prefix belongs
to y's path but not x's: equivalently, a 1-edge occurs between lca(x,y) and y.

The reverse proof finds each leaf's deepest marked ancestor. The cut nodes of
all leaves not reached by one anchor lie on that anchor's root path; their
depths strictly increase along every arc between those leaves. This applies to
arbitrary witnesses, without assuming that an unknown completion has the
constructed caterpillar form.

The formal target quantifies a graph, an actual marked-tree witness, preservation
of every input arc, and a count of new ordered pairs. Vertex enumeration is
proved complete and duplicate-free.

## Files

- [Draft paper PDF](docs/paper.pdf) and [LaTeX source](docs/paper.tex).
- [Lean proof project](lean/), pinned to Lean 4.37.0-rc1, core library only.
- [Independent Challenge](lean/palomar/FitchCompletion/Challenge.lean),
  [Solution](lean/palomar/FitchCompletion/Solution.lean),
  [comparator configuration](lean/palomar/FitchCompletion/comparator.json), and
  [formalization metadata](lean/palomar/FitchCompletion/formalization.yaml).
- [Independent marked-tree audit](checks/independent_audit.py).
- [Research record](docs/research-checkpoint.md), including the earlier metric
  alignment attempts and their unresolved obstructions.

## Mathematical statements and Lean

All proof declarations are in namespace FitchCompletion.

| Statement | Representative declarations |
| --- | --- |
| Deepest marked ancestor and exact arc semantics | deepest_mark, arc_deepest |
| Acyclic set below every anchor | anchor_rank, anchor_ranked |
| Extraction from any completion | completion_extract |
| Explicit tree realizing the forward graph | witnessTree, constructed_fitch |
| Preservation and upper cost bound | constructed_preserves, constructed_cost_bound |
| Exact decision for M>n² and M=n²+1 | reduction_iff, quadratic_reduction |
| Tournament preservation and distinct complete vertex enumeration | amplify_tournament, vertex_certificate |
| Integer-scaled approximation transfer | approximation_transfer, approximation_ratio |

RankedOn uses an explicit natural-valued rank increasing on every retained arc.
Its usual equivalence to acyclicity supplies the connection to the standard
tournament feedback vertex set problem. The classical source hardness,
complexity classes, recognition algorithm and runtime model are not formalized
as Lean axioms. The bounded topological ranks needed for the polynomial-size
encoder are a conventional algorithmic choice; the finite forward lemma permits
arbitrary valid ranks.

## Reproduce

From lean/:

~~~sh
lake build
lake env lean scripts/Audit.lean
python3 scripts/check_definitions.py
lake env lake comparator --config=palomar/FitchCompletion/comparator.json
~~~

From this directory:

~~~sh
python3 checks/independent_audit.py
cd docs
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
~~~

| Validation | Observed result |
| --- | --- |
| Complete Lake build | Passed, 25 jobs; seven modules and eight Challenge/Solution claims |
| Whole-library/Solution axiom audit | Passed, 191 declarations; standard Lean axioms only |
| Independent statement definitions and theorem headers | All eight claims match |
| Independent marked-tree enumeration | 27,893 marked trees; 3,266 distinct Fitch graphs |
| Anchor and amplification checks | 7,035 anchor checks; 90 amplified instances, including all eligible completions |
| Manuscript PDF | Six pages; two successful final LaTeX passes with no warnings; every rendered page visually inspected |

Only the Challenge contains intentional proof placeholders. The proof library
and Solution contain no proof holes.

### Palomar execution status

The normal sandboxed comparator was attempted and stopped before comparison:
this host denies creation of its NETLINK_ROUTE socket during network-namespace
initialization. The exact output is saved in
[comparator-log.txt](docs/comparator-log.txt). No sandbox relaxation was used,
and no comparator/NanoDa acceptance or Palomar submission is claimed. The
Challenge/Solution, metadata and configuration are ready to rerun on a compatible
host.

## Literature and scope

The original [Geiß et al. question](https://doi.org/10.1007/s00285-018-1260-8)
concerns directed Fitch modification. The later
[Fitch Graph Completion paper](https://arxiv.org/abs/2306.06878) proves weighted
confidence optimization hard; its result does not establish this unit-cost,
addition-only restriction. The [tournament FVS primary
source](https://theory.stanford.edu/~virgi/fvsapprox.pdf) records the NP/APX
hardness and Unique-Games approximation barrier used here.

The result is a partial answer to the catalogue's combined question: only
directed arc addition is settled. Publication priority still requires
independent review. The-Anh Vu-Le directed the project; OpenAI ChatGPT developed
and cross-reviewed the reduction, proofs, checks and manuscript. No independent
human review or author endorsement is claimed.
