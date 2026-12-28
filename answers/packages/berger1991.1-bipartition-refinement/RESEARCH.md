# Research record: berger1991.1

## Selection and freshness

The original row asks how Berger–Munson randomized iterative alignment behaves for more than three sequences, in particular whether it reaches the optimum. It is a precise theoretical question from 1991. Repository main contained no directory for this row. A repository PR search for `berger1991` returned no matches; the integration agent also checked all 104 then-existing PR bodies. Corpet convergence, Kececioglu greedy traces, Pevzner star guides, Ravi small-subset medians and the other prior alignment attempts were excluded.

## Source alignment

- Berger and Munson (1991), DOI [10.1093/bioinformatics/7.4.479](https://doi.org/10.1093/bioinformatics/7.4.479), abstract and catalogue Results p. 483: randomized split into two groups, optimal Needleman–Wunsch style group alignment, and unresolved behavior beyond three sequences. The public abstract was retrieved; the full original PDF could not be accessed (publisher returned 403). We do not claim to have inspected the inaccessible pages.
- Gotoh (1993), DOI [10.1093/bioinformatics/9.3.361](https://doi.org/10.1093/bioinformatics/9.3.361), pp. 361–363, retrieved full PDF: formal profile columns and exact SP scoring; explicitly distinguishes Berger–Munson's approximation at pre-existing gaps from exact SP gap accounting.
- Gotoh's [PRRN source documentation](https://github.com/ogotoh/prrn_aln/blob/master/readme_prrn.md), Overview, acknowledges that hill climbing can miss the optimum. Consequently generic nonoptimality is credited background.

The formal theorem uses an explicit configurable symmetric score, zero gap cost, and literal profile preservation. The zero-gap choice removes the internal-gap accounting issue. The additional constant-gap identity is a theorem about the precisely defined proportional SP model, not a retroactive identification of the original implementation.

## Established

1. Complete ordered-profile neighborhood of `ab|cd`: 27 successors and 13 patterns.
2. Exact twelve-inequality strict closed-basin criterion for all six pair rewards.
3. Exact global optimum as the largest of the three matching scores inside that cone.
4. Arbitrary adaptive/randomized nondecreasing trace closure, independent of ties.
5. Parameter family with sharp infimum ratio 1/2; exact first-exit loss and attaining path.
6. Full six-dimensional robust neighborhood of the integer witness; sharp radius 1/3.
7. Exact transfer to any constant nonnegative proportional gap cost by substitution shifting.

## Routes parked and remaining open

- **Original MUSEQAL configuration and initialization:** require the actual original scoring, gap and start-state rules and preferably an implementation trace. The supplied witness starts in a stated alignment and does not prove the default initialization enters it.
- **Standard fixed protein matrices:** not settled. A customizable four-symbol scoring counterexample must not be advertised as a result for BLOSUM/PAM defaults.
- **Nontrivial sequence lengths and fixed DNA alphabet:** no claim. Neutral-row padding or custom delimiters would need a separate projection argument and stronger source relevance before being called progress.
- **General approximation ratio:** the factor 1/2 is exact for this characterized four-singleton basin class only. It is not an approximation guarantee for general iterative alignment.
- **Minimality in number of rows:** not claimed or formally developed here.
- **Publication priority:** the finite geometry and exact cone appear useful, but novelty has not been established by an exhaustive specialist review. The author-intended general program remains open.

## Verification boundaries

Mathematical and source-level proof review, exact Python enumeration, interface synchronization, metadata and archive checks were completed. Lean compilation, Comparator/NanoDa, actual axiom audit and external submission remain to be run. No inaccessible source material or computational outcome is represented as verified.
