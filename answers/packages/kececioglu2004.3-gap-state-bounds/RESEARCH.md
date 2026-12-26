# Research and independent audit

## Scope and status

The catalogue question is **`kececioglu2004.3`**, from Kececioglu and Starrett,
*Aligning Alignments Exactly* (RECOMB 2004), Section 8, p. 95. It asks for an
explanation of the observed ceiling in shape-list length, particularly through
an expected-length analysis with dominance pruning.

**Partial** is the appropriate status. Exact counts before pruning, a sharp
constant cap for bounded gap runs, and stochastic upper bounds address a
substantial part of the question. They do not establish the observed numerical
ceiling after pruning for arbitrary biological data. In particular, a raw cap
of 1,683 shapes is not a prediction of the approximately two or three shapes
reported after pruning.

## Repository eligibility

The audit on 29 November 2026 (America/Chicago) examined the fresh repository checkout with all
available remote branch refs, an inventory of root directories across those
refs, and GitHub pull requests in all states.

- No root directory for `kececioglu2004.3` appeared in the all-ref inventory.
- A `git grep` over every remote ref, excluding the catalogue itself, found no
  occurrences of `kececioglu2004.3` or `ceiling phenomenon`.
- All-state PR searches for the exact question ID and for `ceiling` returned
  no matches. A broader search for `shape` and `alignment` was also inspected.
- Related work in `macse.1-ghost-memory-boundary`/PR #128 discusses established
  ordinary timestamp shapes while studying ghost erasure. Its PR explicitly
  distinguishes unrestricted continuation-state size from reachability at a
  fixed profile-prefix cell. It does not report the present raw-cell count or
  bounded-gap/stochastic bounds.

This is an evidence-based repository screen, not a guarantee that no unindexed
or unavailable work exists.

### Older candidates excluded before selecting this question

| Candidate | Reason not selected |
| --- | --- |
| `gusfield1993.1` | Existing `gusfield1993.1-mst-diameter-certificates` directory on `research/alignment-estimation-20261129`; branch inventory caught it when an exact-ID PR search did not. |
| `carrillo1988.1`, `.3` | Higher-dimensional projection bounds and pruning have substantial later literature; the repository already contains `kobayashi1998.2-metric-projection-bounds`. A generic projection LP would overlap that work. |
| `altschul1989-stars.3` | The original paper already classifies half-integral star vertices. Pevzner's 1992 publisher abstract explicitly develops matching-based dynamic bounds, and catalogue question `pevzner1992.5` refers to their implementation. The tentative matching reduction was retired rather than presented as new. |
| `altschul1989-stars.5` | Higher-dimensional distance bounds overlap the Kobayashi and later projection-bound literature and the repository package above. |
| `carrillo1988.6` | A tentative forest-compatibility characterization overlaps established tree merging and later compositional alignment theory; it was not developed into a new-result claim. |

The old-candidate audit used these primary sources:

- Altschul and Lipman, *Trees, Stars, and Multiple Biological Sequence
  Alignment*, SIAM J. Appl. Math. 49 (1989), 197–209,
  [DOI](https://doi.org/10.1137/0149012). Full author-uploaded text was inspected
  on [ResearchGate](https://www.researchgate.net/publication/27297940_Trees_Stars_and_Multiple_Biological_Sequence_Alignment),
  particularly Sections 5–9.
- Pevzner, *Multiple Alignment, Communication Cost, and Graph Matching*,
  SIAM J. Appl. Math. 52 (1992), 1763–1779,
  [publisher abstract](https://epubs.siam.org/doi/10.1137/0152101).
  The full 1992 article was not obtained; the abstract alone was sufficient
  to reject a novelty claim for a generic matching-bound approach.
- Gusfield, *Efficient Methods for Multiple Sequence Alignment with Guaranteed
  Error Bounds*, [author preprint](https://csiflabs.cs.ucdavis.edu/~gusfield/multmaster.pdf).
- Berkemer, Höner zu Siederdissen and Stadler, *Compositional Properties of
  Alignments*, Mathematics in Computer Science 15 (2021), 609–630,
  [DOI](https://doi.org/10.1007/s11786-020-00496-8), especially Section 8.

## Primary-source model and attribution

1. **Kececioglu and Starrett (2004).**
   [Paper](https://www2.cs.arizona.edu/~kece/Research/papers/KS04.pdf),
   [DOI](https://doi.org/10.1145/974614.974626).
   Section 3 defines a shape as an ordered partition of rows according to
   their final letter positions. Section 4 gives the exact worst-case count
   `D(min(a,i), min(b,j))`, where `D` is the ordinary Delannoy recurrence.
   Section 5 proves dominance pruning correct. Sections 7.1.2 and 8 report
   the ceiling and pose its analysis as further work.

2. **Dean Matthew Starrett (2008).**
   *Optimal Alignment of Multiple Sequence Alignments*, doctoral dissertation,
   University of Arizona,
   [full dissertation](https://www2.cs.arizona.edu/~kece/papers/KS03.pdf).
   Despite the URL's `KS03` filename, the title page identifies this as the
   2008 dissertation, not a 2003 technical report.

   Section 5.1, printed p. 43, treats rows with no letters as flush. The
   worst-case construction proof in Section 5.3, printed p. 51, explicitly
   puts all-spacer rows into the first block. Thus assigning them the shared
   initial timestamp zero, then counting only positive anchor timestamps,
   matches the source's boundary convention.

   Chapter 5 proves the worst-case Delannoy formula. Section 8.2.3,
   printed pp. 84–85, already observes that restricting a shape to either
   input profile gives fixed block contents and order, and uses this to
   speed up dominance testing. That structural observation is credited;
   it is not presented as a new theorem here. The exact per-input count
   in terms of occupied final columns and the bounded-gap or probabilistic
   consequences were not found in the inspected text.

   Section 10.2, printed p. 110, still asks for probabilistic shape-list
   analysis and for a useful parameterization by input gap structure.

3. **Wheeler and Kececioglu (2007).**
   *Multiple alignment by aligning alignments*, Bioinformatics 23, i559–i568,
   [article](https://academic.oup.com/bioinformatics/article/23/13/i559/237539).
   Section 3 distinguishes exact merging from pessimistic gap counting and
   describes empirical efficiency. It does not supply the present expected
   shape-count or bounded-gap analysis.

4. **Official software description.**
   [AlignAlign](https://sandmark.cs.arizona.edu/) documents the original exact
   implementation and its successor Opal. Historical generator code was
   not downloaded or executed. No author notification or other external
   communication was sent.

The 2004 paper and dissertation print an asymptotic base `3 + sqrt(2)` while
defining the ordinary Delannoy recurrence. This package uses its own proved
bounds for that recurrence and does not rely on that printed asymptotic or
the associated `O(5^k)` simplification.

## What the historical random generator specifies

Both the 2004 paper, Section 7.1.1, and the dissertation, Section 9.1.2,
define startup density through actual starts of spacer runs. They then
describe generated profiles with prescribed spacer and startup densities,
an equal number of gaps in each row, and gap lengths differing by at most
one. At the reported 35% spacer density and 10% startup density, this
specification gives gap lengths three or four.

Read literally, these are maximal gap runs: allowing adjacent placed blocks
to coalesce would change the prescribed startup density. The source's prose
therefore supports applying a bounded-run result to the generator **as
specified**. The historical placement code was not inspected, so this is
not a verification of what every archived executable actually generated.
The source also states that null columns were retained in simulated data.

Independent Bernoulli entries are a separate mathematical model, not the
historical generator. Sampling independent columns conditioned to be
nonempty gives valid input profiles. It removes independence among rows
within a column, so a binomial identity for the number of long-gap rows
must not be asserted under that conditioned model. The subset expansion
gives the required moment *inequality* instead: for any specified `j` rows,
the probability that all are gaps in one nonempty column is

`(q^j - q^k) / (1 - q^k) <= q^j`.

Independence across columns then controls a full window. The argument does
not condition an entire finite matrix on having no null columns with an
unexplained independence assumption, nor choose an adaptive trimmed prefix
and treat it as a deterministic Bernoulli window.

## Literature search and remaining limits

Searches used both available web search engines and inspected the source
paper, the dissertation's shape-count, dominance, experiment and future-work
sections, and the 2007 Opal article. Queries included:

- `"Aligning Alignments" "shape" "expected"`
- `"shape-list" "expected" alignment`
- `"Aligning Alignments" "average-case"`
- `"Aligning Alignments" "parameterized"`
- `"Aligning Alignments" "bounded" "gap"`
- `"aligning alignments" "longest gap"`
- `"shape" "Kececioglu" "Delannoy"`
- `"profile alignment" "shapes" "expected"`

These searches did not identify an earlier theorem giving the exact
occupied-anchor count, a bounded-run cap, or the finite nonempty-column
moment bound in this application. This is a limited novelty audit, not an
exhaustive priority certification. Delannoy counting, the ordered-partition
representation, and elementary occupancy/moment methods are established
background. The proposed contribution is their precise application to
literal profile-prefix states and the resulting tractable gap-structure
classes.

Still open are a quantitative explanation of the observed small surviving
lists, a general constant expected bound under dominance pruning, and an
analysis for realistic dependent evolutionary gap models. Bounds before
pruning imply valid upper bounds after pruning but do not quantify the
additional benefit of pruning.

## Independent finite verification

[`checks/verify_shapes.py`](checks/verify_shapes.py) enumerates **8,256**
literal profile pairs and **364,480** literal column merges. It updates
row timestamps directly and forms their ordered partition, then compares
the number of distinct partitions with the binomial closed form for
`D(r,s)`. The enumeration includes null columns and unseen rows; it does
not use the proposed compressed-state recurrence to generate the answers.

Additional checks cover explicit sentinel cases, every prefix of small
profiles for the gap and window bounds, and the sharp one-letter-per-row
construction for every pair of gap caps from zero through five. In
particular `D(5,5) = 1683` is checked exactly. The checker prints a JSON
report and can save it with `--report PATH`.

Finite checks support the implementation and catch boundary mistakes. They
do not prove the general statements, certify Lean elaboration, or test the
historical generator or its empirical pruning behavior.


## Additional old-question audit and literature corrections



1. Ukkonen (1985), Algorithms for Approximate String Matching, https://www.cs.helsinki.fi/u/ukkonen/InfCont85.PDF . Arbitrary operation normalization remains much broader than simple edit/swap cost criteria.
2. Waterman (1984), Efficient sequence alignment algorithms, DOI https://doi.org/10.1016/S0022-5193(84)80037-5 . Search-indexed p.336 separates historical S(i) from later removal/suspension refinement.
3. Miller and Myers (1988), Sequence comparison with concave weighting functions, https://publications.mpi-cbg.de/Miller_1988_5426.pdf , DOI https://doi.org/10.1007/BF02459948 . Page98 explicitly reports frequent cubic empirical behavior of Waterman's method and proves improved O(N^2 log N), with quadratic special cases. Thus cubic behavior is old prior knowledge.
4. Waterman, Smith and Beyer (1976), Some biological sequence metrics, https://dornsife.usc.edu/msw/wp-content/uploads/sites/236/2023/09/msw-014.pdf . Section6 p380 states missing location costs; section7 permits quasimetrics. Generic state-dependent shortest-path metrics alone would be routine, not a source-faithful new solution of Reichert--Cohen--Wong location-cost algorithmics.
5. Kececioglu/Starrett full draft https://www2.cs.arizona.edu/~kece/papers/KS03.pdf : Chapter5 explicitly uses ordered partitions of rows by latest nongap column to encode affine histories. This stops a tempting rediscovery.
6. Just and Della Vedova (2004), Multiple Sequence Alignment as a Facility-Location Problem, INFORMS Journal on Computing 16(4):430--440, https://doi.org/10.1287/ijoc.1040.0093 . Primary abstract confirms fixed-gap SP alignment MAX SNP-hard. Preprint search-indexed at https://citeseerx.ist.psu.edu/document?doi=0bf1c0e2d374a6baa2fd904c9281138d7836ce31&repid=rep1&type=pdf (direct open failed403). Preprint Theorem3: existence of a fixed scoring scheme with (a) Space-L MAX SNP-hard for every L>0, (b) Gap-0 MAX SNP-hard, (c) unrestricted SP MAX SNP-hard. Scheme: alphabet {A,C,T}, gap opening g=2, zero extension, only A--T and T--A mismatch costs1; all other entries0. This is existential, not classification of all fixed-gap schemes.
7. Author's explanatory slides (April6,2005): https://sites.ohio.edu/just/TALKS/MSA.pdf . Slides10/11 explicitly connect the previous nonmetric hardness and 2004 fixed-gap result; slides15--18 state metric Switchboard Location with fixed region size P has a PTAS and metric Gap-0-1 alignment inherits it. Slides19--21 explain that Space-L domains grow with string length, so the direct reduction does NOT prove an unrestricted-spread Space-L PTAS. A bounded-spread version has a PTAS.
8. Nicolas/Rivals (2005), Hardness results for center and median string problems under weighted/unweighted edit distances, https://doi.org/10.1016/j.jda.2004.08.015 . Binary Levenshtein median string NP-complete and W[1]-hard parameterized by number of strings; this does NOT give metric APX-hardness requested by Wang1994.1.
9. Ma/Wang/Li (2007), Near Optimal Multiple Alignment Within a Band in Polynomial Time, JCSS73:997--1011. Source https://citeseerx.ist.psu.edu/document?doi=cb0ff8640bbcafd84a28c47be7462d8a39ce3dc8&repid=rep1&type=pdf . The PTAS compares to band-restricted optimum; do NOT cite as a PTAS for unrestricted star/metric SP alignment.

## Consequences for selection

- `just2001.1`: partially answered by published fixed-gap MAX SNP-hardness; universal scoring classification and eventually capped functions not closed by the explicit existential theorem. Should be recorded in final PR literature ledger.
- `just2001.2`: metric Gap-0-1 branch has a published PTAS, so not a promising metric hardness target (unless P=NP); full unrestricted/gap0 questions remain distinct.
- `wang1994.1`, `bonizzoni2001.3/.4/.5`: broad metric approximability remains difficult; known binary NP-hardness and band/constant-gap PTAS do not settle requested unrestricted questions. No new result established.
- Do not spend more effort turning generic shortest-path, finite-state, or sampled-cost observations into disconnected partial formal lemmas. These routes were parked after identifying overlap/prior results and lack of a substantive closure.
