# Imperfect-phylogeny haplotyping with a small recurrence budget

Gusfield's input is an unphased binary diploid genotype matrix.
Section 2, p. 167 assumes a common ancestor and at most one
mutation per site. Section 4, p. 174 separately asks how to
accommodate small departures from this assumption. The
published extension counts extra mutations on a common tree
over haplotypes that explain the original genotypes.
[Gusfield (2002), §§1.3, 2 and 4](https://doi.org/10.1145/565196.565218)

## One recurrent or back mutation

Song, Wu and Gusfield define an H-1 tree in which one site may
change twice and other sites change at most once. For each candidate
exceptional site, their algorithm removes it, phases the remaining
genotypes under perfect phylogeny, and checks whether the omitted
column can be placed using two changes. At a pair of prospective
mutation locations it tests a two-color extension of component
labels. Homozygotes fix the color and heterozygotes require opposite
colors for the two mapped haplotype rows. The polynomial analysis
uses a unique residual perfect-phylogeny phasing. If there are
multiple phases, §2.2 describes enumeration. Section 2.3, Tables 1–2
reports the implementation and empirical recovery rates under
its simulated single-homoplasy model.
[Song, Wu and Gusfield (2005), §§1–2, pp. 154–161](https://people.eecs.berkeley.edu/~yss/Pub/WABI05-152.pdf)

Vijaya Satya et al. give another exact test for each retained core
in §2.2.1 and Fig. 8, with the published time bound
$O(m^2(n+m))$ for the one-homoplasy analysis under their unique
residual perfect-phylogeny assumption. Multiple residual solutions
must be tried. Section 2.2.3 allows $q$ extra changes all at one
site. Section 2.2.4 discusses multiple exceptional sites.
[Vijaya Satya et al. (2006), §§2.2.1–2.2.4, pp. e519–e521](https://doi.org/10.1093/bioinformatics/btl262)

## Any fixed total budget

Sridhar, Blelloch, Ravi and Schwartz define length by the number
of single-site edges and penalty by length minus the number
$m$ of variable sites. They optimize over the phasing and the
tree. They guess the recurrent sites and certain projected state
patterns, solve the perfect-phylogeny core, and complete the
exceptional columns subject to genotype constraints.
Theorems 3.1–3.3 establish the exact search and
$n m^{O$q$}$ time for a budget $q$ in the unique-core analysis.
Section 4 explicitly says to enumerate alternative PPH core
solutions for exactness, increasing time proportionally. This
is still polynomial for fixed $q$ when there are polynomially
many core solutions. The paper analyzes conditions under which
the phase count is likely small. The deterministic worst-case
core count can be exponential. The fixed-budget result gives a
precise extension of single-site homoplasy to departures spread
over several loci.
[Sridhar, Blelloch, Ravi and Schwartz (2006), Definitions 2.1–2.2, Fig. 1, Theorems 3.1–3.3 and §4](https://www.cs.cmu.edu/~blelloch/papers/SBRS06.pdf)

## Exact known-root formulation without a uniqueness condition

The 2007 direct flow ILP minimizes the length of a tree jointly
with the chosen explaining haplotype pairs. Constraints (2)–(4)
require every genotype to have an explaining pair of selected
haplotypes. Constraints (5)–(7) connect the selected haplotypes
to a required all-zero haplotype. To match Gusfield's known
ancestor, recode the supplied ancestor as all zero and include
it in the set of mandatory terminals, including when it is
absent from the sample. An unrooted tree spanning this terminal
can be rooted at that vertex, without changing its objective.
If a phased haplotype must be a labelled leaf, attach a copy
with no additional mutation. Count a site in the baseline
whenever both states are present among the sampled chromosomes
and the mandatory root.

The ILP can use the full binary hypercube or the article's
Buneman reduction including the ancestor. Subtract the baseline
from its optimum to decide whether a specified budget suffices.
This gives an exact formulation regardless of residual phase
multiplicity, with exponential worst-case size. The polynomial
time bound quoted above belongs to the bounded-budget core
procedure. The model addresses recurrent or back mutation on a
tree. Recombination and genotype observation errors are
different departures and have separate formulations.
[Sridhar, Blelloch, Ravi and Schwartz (2007), Definition 3, Theorem 1 and Methods, “Direct Integer Linear Programming Approach”, Eqs. (2)–(7)](https://doi.org/10.1186/1471-2105-8-472)

The cited authors supplied the algorithms and experimental
results. The-Anh Vu-Le directed this catalogue review. OpenAI
Codex checked the assumptions and prepared the record.
