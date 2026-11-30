# Hardness research, second round

Selection baseline: `main` at `0960bcc7ac47dc7e28b8be676aaefecac5665507`.
The catalogue and the requested Fischer reference package are at the repository
root; `random-notes/` is their former repository location.

## Priority and results

Three agents developed separate questions, with a fourth agent checking source
conventions, mathematics, paper correspondence, and packaging. The older
alignment question was examined first. The maximization question offered a short
explicit hardness reduction; the network question offered a broader tractability
result. Existing open PRs, including hardness PR #22, were checked before selection.

| Priority | Question | Result | Boundary |
| --- | --- | --- | --- |
| 1 | [kececioglu1993.5](kececioglu1993.5-greedy-trace-obstruction/) | A three-sequence family has exact optimum `max(a+b, sum(p)+max(a,b))`. The specified minimum-immediate-cut policy obtains only `a+b`. With weights 1 and 2 this is 4 against `n+2`, and taking the better of forward and reverse runs does not repair it. | The source-component convention and choice policy are stated precisely. Arbitrary policies under literal immediate precedence, other simple variants, and the general approximation problem remain open. |
| 2 | [chang2013.1](chang2013.1-maximization-hardness/) | Complementing each input rooted triplet gives exact duplication score `m+C(T)` and RF score `2(m+C(T))`. This transfers NP-hardness and APX-hardness, with three-taxon gene trees, common-taxon and fixed-caterpillar promises, and positive combinations of the two costs. | Loss, duplication-loss, deep coalescence, and a common complete taxon set for every gene tree remain open. Published source hardness is credited, not re-proved in Lean. |
| 3 | [docker2019.1](docker2019.1-common-level-one-trees/) | Three-taxon restrictions of recursive two-frame substitution networks depend on one Boolean switch. Equality of their displayed trees reduces to parity constraints, giving a polynomial common-tree algorithm for any finite family of rooted binary level-one networks. | The draft formalizes concrete substitution and restriction, not the raw-DAG block conversion or a machine-cost model for the implementation. These boundaries are explicit in the manuscript. |

These are research drafts. Lean sources have been manually inspected, and their
Challenge/Solution statement texts are checked separately. **No Lean compilation,
kernel verification, axiom audit, or Comparator run was requested or performed in
this round.** Source completeness is not a substitute for elaboration. No Palomar
submission or acceptance is claimed.

## Decisions made during review

### Alignment conventions

Kececioglu's 1993 definition uses immediate sequence succession, while
Fauster's later implementation describes order to the right of the frontier.
The two conventions give different component graphs. The initial family
without spacers was not a valid
counterexample to every literal implementation. It was replaced by a family with
isolated spacers. The final statement distinguishes the two conventions and does
not assert failure of every source-component selection policy. This correction
is part of the result, not an omitted qualification.

### Reconciliation semantics

The duplication score is computed from LCA addresses in actual binary species
trees. The RF score uses the induced three-leaf tree and its cluster symmetric
difference. The reduction preserves the species tree itself, including any
pre-existing constraint on its shape. Missing taxa can change path-based loss and
deep-coalescence costs; the two-score calculation is not extrapolated to them.
The original Chang publisher PDF was not accessible in this session; the
catalogue's question, the source abstract, and primary references for the precise
scoring and hardness conventions were checked. This limits claims of exhaustive
source and publication-priority review.

### Network observations

The one-switch restriction property is proved from a recursive tree-substitution
model; it is not supplied as an input assumption. Rooted trees are compared up to
child swaps, and switch visibility is defined by an observable restriction, not
by syntactic inequality between ordered tree constructors. Level-one block
decomposition and rooted-triple determination are explicitly cited background.

## Parked approaches

| Question or route | What was established | Why it was parked / what remains |
| --- | --- | --- |
| `wang1994.1`, `bonizzoni2001.4`, `just2001.2` metric alignment | The distinction between weighted SP and the fixed unweighted metric SP problem matters. Existing weighted hardness is not a solution to the latter. | No valid new approximation-preserving reduction was completed. The earlier round's metric-star attempt is not relabeled as a proof. |
| `chindelevitch2006.1` binary unit-cost indel parsimony | The earlier hardness round recorded the missing degree-reduction argument. | No degree gadget with the required score preservation was found here; work was redirected to the older trace question. |
| `gramm2001.1` quartet approximation via an anchor taxon | A rooted-triplet approximation would be a useful intermediate target, but general sparse and complete dense triplet problems have different approximation behavior. | No constant approximation for the required complete rooted-triplet problem was established. No quartet approximation claim or package is made. |
| `gramm2003-consensus.20` breakpoint-center shortcut | Bulteau et al. (2021), *Sorting by Multi-Cut Rearrangements*, proves hardness for a directed unsigned permutation model, already with two inputs. | Gramm's thesis defines signed, orientation-aware adjacency. The published unsigned result cannot be silently transferred to that question; the catalogue row is unchanged. |
| `chang2013.1` remaining costs | Triplet complementation fully preserves the two scores in the package. | Unsuppressed species-tree paths can contribute nonconstant offsets to loss and deep coalescence; a separate reduction is needed. |

## Reproduction and submission

Each question directory contains a manuscript/PDF, a pinned Lean project,
independent Challenge and Solution modules, Comparator configuration,
`formalization.yaml`, source checks, and a deterministic source archive.
See [PALOMAR_HARDNESS_ROUND2.md](PALOMAR_HARDNESS_ROUND2.md) for project paths and
pending verification commands.

The repository-wide source checker deliberately labels its output as static:

```sh
python3 scripts/check_hardness_round2.py --archives
```

Rebuild source archives after any package edit:

```sh
python3 scripts/package_hardness_round2.py
```

The checker does not call Lean. It compares submitted statement text, checks the
local theorem-free Challenge import closure, scans proof sources for admissions
and added axioms, and checks archive contents and SHA-256 manifests. Independent
mathematical checks and their limits are documented inside each package.

## Sources consulted for parked routes

- Kececioglu (1993), [Maximum Weight Trace](https://doi.org/10.1007/BFb0029800),
  Sections 2 and 4.1-4.2; Fauster (2004),
  [TU Wien thesis](https://ac.tuwien.ac.at/files/pub/fauster_03.pdf), Section 4.1.
- Byrka, Guillemot and Jansson (2010),
  [New results on optimizing rooted triplets consistency](https://dflund.se/~jj/Publications/MaxRTC6_DAM_2010.pdf),
  including the distinction between dense and sparse approximation.
- Gramm (2003), [dissertation](https://d-nb.info/973911271/34),
  Definitions 7.1.1-7.1.4 and Section 7.5.
- Bulteau, Fertin, Jean and Komusiewicz (2021),
  [Sorting by Multi-Cut Rearrangements](https://doi.org/10.3390/a14060169),
  Section 1.1 and the breakpoint-center corollary.
