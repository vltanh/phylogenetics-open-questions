# Source and prior-work audit

Initial audit: November 29, 2026. Substantive continuation: November 30, 2026.

## Original question and existing repository work

- Catalogue identifier: `delucchi2020.3`.
- Family: Tree characterization, compatibility and reconstruction.
- Original paper: Delucchi, Hoessly and Paolini (2020), *Impossibility Results
  on Stability of Phylogenetic Consensus Methods*, Systematic Biology 69:557–565.
  DOI: https://doi.org/10.1093/sysbio/syz071
- Primary accepted manuscript:
  https://cris.unibo.it/retrieve/12cc82cf-8909-4481-b373-51cb9ebf3858/Consensus_methods.pdf
- Section 3, direction 3 proposes probabilistic Pareto/stability analogues without
  fixing their definitions. Lemma 2.9 gives the deterministic obstruction for
  five or more taxa; Definition 2.6 is the one-state associative update rule.
- An exact-ID GitHub PR search for `delucchi2020.3` returned no matches at the
  initial audit. The prior local repository tree contained only its catalogue row.
- `delucchi2020.1` is already approached in PR #214 and is excluded. That work
  addresses deterministic **split** Pareto consensus. The present target concerns
  stochastic operations and rooted-triple Pareto, and reuses no result from #214.

## Primary literature checked

1. D. Bryant, A. Francis and M. Steel (2017), *Can We “Future-Proof” Consensus
   Trees?* https://doi.org/10.1093/sysbio/syx030
   This is the source of the stability questions subsequently studied by DHP.
2. S. Markovski and L. Goračinova-Ilieva (2024), *Probabilistic groupoids*.
   https://doi.org/10.56415/qrs.v32.07
   Indexed primary PDF sections 6.2–6.4 give the same finite probability-table
   notions of idempotence, commutativity, and composite stochastic products.
   Full-PDF retrieval timed out/returned 503; indexed primary extracts were
   accessible. No claim is made to have audited every theorem in that paper.
3. A. Sokolova and H. Woracek (2025), *Cancellative Convex Semilattices*.
   https://doi.org/10.4230/LIPIcs.CALCO.2025.12
   https://drops.dagstuhl.de/storage/00lipics/lipics-vol342-calco2025/LIPIcs.CALCO.2025.12/LIPIcs.CALCO.2025.12.pdf
   Its convex-semilattice distributivity is different from bilinear independent
   stochastic composition. Its representation theorem is not used here.
4. J. S. Vitter (1985), *Random sampling with a reservoir*.
   https://doi.org/10.1145/3147.3165
   https://dsf.berkeley.edu/cs286/papers/reservoirsampling-toms1985.pdf
   Reservoir sampling is established prior art. The empirical-selector and
   count-aware positive construction are explicitly credited as familiar.
5. *Genetic Algebras Associated with ξ(a)-Quadratic Stochastic Operators* (2023),
   primary open article https://pmc.ncbi.nlm.nih.gov/articles/PMC10297585/
   The associativity study covers particular three-state genetic algebras; its
   hypotheses/results do not give the general finite-state theorem used here.

## Search phrases and outcome

Both web search systems were used, including:

- `Delucchi 2020 phylogenetic consensus probabilistic stability Pareto`
- `"probabilistic consensus" phylogenetic stability`
- `"randomized" "consensus" "phylogenetic" stability`
- `"stochastic semilattice"`
- `"probabilistic" "semilattice" "deterministic"`
- `"associative" "idempotent" "stochastic" "basis"`
- `"commutative" "idempotent" "probabilistic groupoid"`
- `"stochastic algebra" associative idempotent`

No exact prior phylogenetic answer was located. The algebraic observation could
be known under another terminology; independent publication-priority review is
still required. The package does **not** claim the source question has a unique
canonical probabilistic interpretation or that every such interpretation is
settled. Its catalogue status is Partial.

Final remote-name recheck: 331 branch heads were listed before publication. No branch name identified this exact question; the Pachter parametric-reconstruction branch and Delucchi split-consensus branch address different catalogue questions. Exact question-ID PR searches were repeated before publishing. This final name check supplements the earlier content/PR audit; it is not a claim that all 331 branch trees were re-read.


## Continuation audit: shared randomness and exact restriction

This is an extension of the same question directory and PR #333, not a second
attempt on a new branch or a duplicate question. The independent-call theorem
is retained. The continuation adds a faithful positive shared-seed interpretation
and a separate four-taxon restriction obstruction.

- Re-read the primary DHP manuscript, especially the refinement order in
  Section 1.1, Definition 2.1, Definition 2.6 and concluding direction 3.
  Extension stability is the inequality that the full consensus, restricted
  to old taxa, refines the smaller-profile consensus. The new obstruction
  explicitly uses the stronger equality of probability marginals. Its direction
  must not be reversed to claim an obstruction for the weaker axiom.
- A. Z. Broder, M. Charikar, A. M. Frieze and M. Mitzenmacher (2000),
  *Min-Wise Independent Permutations*, JCSS 60(3):630–659.
  DOI: https://doi.org/10.1006/jcss.1999.1690
  Primary author PDF: https://www.math.cmu.edu/~af1p/Texfiles/mw0.pdf
  Primary publisher: https://www.sciencedirect.com/science/article/pii/S0022000099916902
  This is the classical minwise-permutation context. Uniform random priority
  and uniform selection from a distinct-input set are not claimed as new.
- Repeated full-PDF retrieval attempts for *Probabilistic groupoids*, including
  the alternate `mfoi2017.math.md` host, again timed out. Primary indexed sections
  6.2–6.5 were consulted, including the stochastic composite-law setup. This does
  not close the previously disclosed full-text priority-audit gap.
- Targeted searches combined probabilistic/phylogenetic consensus with
  shared randomness, random priorities, random dictatorship, repetition or
  replication invariance, restriction naturality and stochastic semilattices.
  No exact earlier four-taxon `5/6` obstruction or corresponding `1/12`
  restriction-error theorem was located. A negative search is not proof of
  novelty; the theorems remain Claimed.

An exploratory finite LP led to the three-tree witness, but neither LP output
nor numerical infeasibility is used as a mathematical hypothesis. The finished
proof uses explicit restrictions, profile permutations, incompatibility of
rooted triples and one cluster-cover implication. The Lean development derives
all of these from literal finite objects.

Author metadata was corrected to **Linard Hoessly**, as stated on the primary
paper, replacing an erroneous expansion of the initial in the earlier metadata.
