# Partial — finite mutation-collapse analysis

## Established in the draft

1. The actual latent-uniform likelihood gives an exact all-match probability, a positive recurrence, and finite bounds retaining the inverse-length factor.
2. The independent Boolean indicator law gives exact heterogeneous-locus collapse probabilities and exposure bounds.
3. Survival gains decrease. An explicit recursive greedy allocation uses every requested site and globally minimizes the defined pairwise collapse risk for arbitrary finite locus collections and budgets.
4. Identical loci have balanced optimal designs. An exact rational implementation returns a sufficient optimality certificate.

## Verification

Independent exact checks passed; their counts and arithmetic are recorded in `checks/results.json`. Canonical definition and theorem-header comparison, complete standalone Solution replay, source-hole checks and dependency pinning are recorded in `checks/source-audit.json`. Mathematical and Lean source review were performed by collaborating AI agents.

Lean compilation/elaboration, kernel checking, executed axiom extraction, Comparator and NanoDa have not been run. No human peer review, exhaustive novelty certification, Palomar submission or acceptance is claimed.

## Model boundary

The formal model is the actual integrated channel `b+c U^lambda` and finite independent locus-indicator experiment. The standard MSC–JC pair interpretation is given in the paper; a complete multispecies genealogy process is not constructed in Lean. The implementation is exact on rational channel inputs. Python refinement, priority-queue cost semantics, and bit complexity are outside the formal statements.

## Remaining original question

Other distance summaries, multiple sampled alleles, arbitrary gene-tree inference errors, dependent loci, joint multi-pair risk, uncertain parameters, and species-tree topology accuracy remain open in this package. The number of loci is fixed, so this is not an optimization of loci versus sites.

## Parked extension

A full joint locus-count/sequence-length large-deviation limit for minimum Hamming distance was considered. The endpoint mixture suggests a binomial relative-entropy curve and a zero floor. Its rigorous critical-window analysis and corresponding formalization are unfinished and are not claimed in the paper or target inventory. The finite exact bounds and allocation result were completed first.
