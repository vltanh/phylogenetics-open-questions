# Selection, prior attempts, and parked routes

Research session: November 29, 2026 (America/Chicago). Initial repository main:
`0960bcc7ac47dc7e28b8be676aaefecac5665507`.

The selection source was the repository's
[questions.tsv](https://github.com/vltanh/phylogenetics-open-questions/blob/main/questions.tsv).
The coordinator inspected the existing question directories and all 104 pull
requests available in the initial audit, and checked the exact selected question
identifiers again before publication. The selected identifiers had no earlier
directory or PR in that audit. This is a repository-work freshness check, not a
claim that related mathematics has never been studied.

## Priority and completed directions

| Priority | Question | Reason to pursue | Established direction and boundary |
| --- | --- | --- | --- |
| 1 | `gotoh1993.1` (1993) | A concrete worst-case question for a published exact pruning algorithm, with a testable explicit family. | Analytic resistance to all four extremal tests and the stronger published dominance test; at least `3^k` reachable retained states for fixed binary scores. Earlier one-hot constructions and empirical growth are credited. Additional bound pruning is outside the result. |
| 2 | `shibuya1997.1` (1997) | A broad characterization can yield an exact algorithm and independently checkable certificates. | Integer-time real-spectral PAM instances admit a finite prefix and an eventual period of at most two; sparse Bellman margins characterize every optimal path. Continuous distance, rounded scores, and general scalability remain open. |
| 3 | `berger1991.1` (1991) | A small literal alignment model permits a complete characterization rather than a single numerical counterexample. | Exact four-singleton refinement-neighborhood and scoring-cone characterization, sharp reward ratio, escape loss and robustness. Original MUSEQAL defaults and initialization remain outside the result. |

Three agents worked on separate directions in parallel. When an agent finished
its main construction, it helped with another package's manuscript or independent
proof review. The publication order reflects readiness, not the research priority
above. Each selected question has a separate directory and draft PR.

## Excluded because work already existed

Earlier repository work covered Corpet convergence, Kececioglu greedy traces,
Pevzner guide choices, Ravi subset medians, Ukkonen/Waterman/Gusfield alignment
topics, consensus routes, and SATe-II-related questions. These were not reopened.
The existing `vinzant2009.1` package concerns counts of parametric alignment
summaries; it is distinct from integer-time PAM matrix powers and their optimizer
tails, but that distinction is documented in the PAM package.

Two attractive older directions were also deprioritized after finding substantive
later primary work:

- `lipman1989.1`: incremental Carrillo–Lipman bounds were treated by Konagurthu
  and Stuckey (2006), [doi:10.1089/cmb.2006.13.668](https://doi.org/10.1089/cmb.2006.13.668).
- The examined `tonges1996` divide-and-conquer extensions were substantially
  addressed by Stoye (1998), including more sequences and richer gap models,
  [doi:10.1016/S0378-1119(98)00097-3](https://doi.org/10.1016/S0378-1119(98)00097-3).
  [Primary full text](https://noah.nrw/ubbihs/download/pdf/5105040).

## Parked source-dependent routes

### `hogeweg1984.2`: parsimony guide construction

The catalogue and bibliographic material identify a guide-construction question,
but the exact original algorithm and its assumptions could not be recovered from
the accessible primary text. The author's PDF endpoint was unavailable during the
audit: [Hogeweg84.pdf](https://bioinformatics.bio.uu.nl/pdf/Hogeweg84.pdf).

Established: the source-fidelity obstacle and the need to distinguish the actual
construction from familiar clustering substitutes. No theorem or counterexample
about the original algorithm is claimed. Remaining work: obtain its full rule,
objective, initialization and tie handling before choosing a formal model. The
agent moved to the source-accessible Gotoh question rather than substitute UPGMA
or another method.

### `cao2005.1`: beam-search alignment dependence

The available descriptions did not determine the original beam-through procedure
well enough to decide which state-merging, ordering and tie rules the proposed
invariance question uses. The original IEEE full text was unavailable; later
descriptions were incomplete or treated a different variant.

Established: possible models must be separated before any claimed invariance or
counterexample can be meaningful. No source-specific impossibility result is
claimed. Remaining work: recover the original algorithm and precisely identify
its state, pruning order and output definition. The agent moved to exact integer
PAM analysis once that access problem became the limiting factor.

## Review boundary

The packages record mathematical arguments, executable checks and source-level
Lean review. No Lean compilation, kernel verification, Comparator/NanoDa run,
external Palomar submission, or specialist publication-priority review is claimed.
The source restrictions and the scope of every partial answer are stated in the
respective papers and review records.
