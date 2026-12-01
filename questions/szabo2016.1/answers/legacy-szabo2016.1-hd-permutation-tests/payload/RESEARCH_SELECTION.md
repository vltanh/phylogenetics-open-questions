# Selection and prior-work audit

Research date: 29 November 2026 (America/Chicago). Catalogue and branch base:
`0960bcc7ac47dc7e28b8be676aaefecac5665507`.

## Why this question

The catalogue has 143 **General and specialized alignment** questions, including
63 marked theoretical. We screened the older, concrete algorithmic and
complexity questions first. Three agents investigated separate candidates;
after exclusions, the available agents independently reviewed the selected
model, reduction, implementation, and formal statements.

The selected question is `szabo2016.1`, which asks for an automated statistical
assessment of HD-dyad prevalence in selected phylogenetic subtrees. Its useful
deliverable is an exact conditional distribution algorithm and a calibrated
Monte Carlo test, with a precise boundary on exact computation. The source
question remains **Partial**: the result requires a supplied alignment and a
valid common or stratified column-randomization null. Known ancestral residues
and fixed site classes give one concrete evolutionary null satisfying that
condition. Unknown ancestral tags, alignment estimation, and the entire
upstream protein-selection pipeline are not silently treated as fixed inputs.

## Earlier candidates and decisions

| Question | Decision | Evidence or remaining issue |
| --- | --- | --- |
| `sankoff1985.1` and `.2` | Substantial published progress; not chosen | Dynalign II permits base-pair openings, stem extensions, and inserted domains. This does not prove elimination of every accessible/external-pair constraint or arbitrary merging of corresponding loops. A faithful residual model is needed before another theorem. |
| `sankoff1985.3` | Broad relaxation request substantially answered in literature | Dynalign II explicitly allows structural differences. Its optimum is relative to its structural rules; unrestricted optimality is not claimed here. |
| `darling2004.1` | Excluded: previously approached in this repository | [PR 126](https://github.com/vltanh/phylogenetics-open-questions/pull/126) develops endpoint-compressed noncollinear anchoring. |
| `darling2004.5` | Published algorithm addresses the broad request | [progressiveMauve (2010)](https://doi.org/10.1371/journal.pone.0011147) introduces a sum-of-pairs breakpoint score and alignment with unequal gene content. We do not present this extension as new. |
| `raphael2004.3` and `.4` | Screened; no new theorem established | Generic iterative refinement or graph compaction would not establish a new guarantee for the literal ABA algorithm. No artificial substitute problem was packaged. |
| `contralign.2` and `.3` | Screened; lower priority | Multiple alignment already appears in CONTRAlign's software documentation; a generic structured-perceptron theorem would not establish the requested improvement in training performance. |
| `tabei2008.1` | Requested asymptotic argument already in the source | The MXSCARNA paper itself derives the quadratic dependence on sequence length after bounding base-pair span and effective consistency width. A software implementation audit remains separate. |
| `katoh2008-ncrna.2` | Published mathematical ingredients; integration unverified | Dirks-Pierce supplies pseudoknot base-pair probabilities. Four-way Consistency can consume those matrices without a global noncrossing restriction. That composition is an inference from the published formula, not a new folding algorithm or a verified X-INS-i feature. |
| `katoh2008-ncrna.3` | Implementation question; not a new complexity theorem | The authors already count the repeated per-sequence McCaskill calls and describe reuse. |
| `eddy2011.3` and `.5` | Screened; no new result established | Alignment envelopes and finite-score calibration have substantial earlier methods. We found no faithful, sufficiently strong new theorem in this pass. |
| `paten2011.1` | Excluded: previously attempted, including an unsuccessful route | PR 126's `RESEARCH_SELECTION.md` records the missing genome-thread realization needed for MSLC hardness. Fixed-cactus edge deletion does not model reconstruction after alignment refinement. |
| `macse.1` | Excluded: previously approached in this repository | [PR 128](https://github.com/vltanh/phylogenetics-open-questions/pull/128) develops a ghost-transparent gap-memory classification. |
| `szabo2016.1` | Selected | No previous repository treatment was found. Conditional HD-prevalence counting has a direct graph encoding, an exact multiplicity algorithm, and a usable sampled alternative. |

The other theoretical rows were not all subjected to an exhaustive literature
review. This record distinguishes concrete source checks from a general
screening decision; it is not a claim that every unselected question is solved.

### RNA sources checked

- Fu, Sharma and Mathews, **Dynalign II** (2014),
  <https://doi.org/10.1093/nar/gku1172>.
- Tabei et al., **A fast structural multiple alignment method for long RNA
  sequences** (2008), section *Time and memory*,
  <https://doi.org/10.1186/1471-2105-9-33>.
- Katoh and Toh, **Improved accuracy of multiple ncRNA alignment by incorporating
  structural information into a MAFFT-based framework** (2008), Methods and
  Implementation, <https://doi.org/10.1186/1471-2105-9-212>.
- Dirks and Pierce, **An algorithm for computing nucleic acid base-pairing
  probabilities including pseudoknots** (2004),
  <https://doi.org/10.1002/jcc.20057>.
- Gray et al., **CParty: hierarchically constrained partition function of RNA
  pseudoknots** (2025), <https://doi.org/10.1093/bioinformatics/btae748>.
  This concerns a restricted structure class, not all pseudoknots.

## Repository duplication audit

We inspected the current main tree, remote research branch names, all-state PR
searches, relevant PR descriptions and research-selection notes, and all
historical changed paths in the fetched repository:

```bash
git log --all --no-renames --format= --name-only
git log --all --oneline --regexp-ignore-case --grep='szabo\|HD.motif\|HD.dyad'
```

The first command yielded 15,076 distinct historical paths. Among this family's
question identifiers, the existing question directories were `darling2004.1`
and `macse.1`. The MSLC attempt was found in prose inside the Darling package,
so absence of a directory was not treated as evidence that it was untouched.
No Szabo/HD-motif path or matching commit message was found. GitHub's all-state
query `szabo2016 OR "HD motif" OR "HD dyad"` returned no PR. A broader
`alignment` PR search returned 76 records, whose descriptions were also
screened. These are dated negative search results, not a universal priority
certificate or a check of unpublished private work.

## Original source and implementation audit

Szabo's dissertation is identified by
<https://doi.org/10.15476/elte.2016.008>. The DOI host did not serve the full text
to this session. The source passages were read in the complete dissertation
transcription at
<https://doczz.net/doc/8033020/approaches-to-efficient-multiple-sequence-alignment-and-p...>:
original pages 101-102 (section 5.4), 104-106 (subtree filtering and section 5.6).
The transcription identifies the author, title, institution, year, and original
pagination; we do not represent it as an authoritative-host PDF download.

The original pipeline uses a minimum subtree size and a minimum percentage of
leaves containing HD. Its proposed neutral simulation changes uniformly chosen
sites according to a substitution matrix. Independent mutation alone does not
imply unconditional exchangeability for an arbitrary fixed ancestral word;
the known-ancestor stratification in this draft is material.

We also cloned and searched the author's three public repositories at these
revisions. Their checked code/configuration contains sequence filters,
clustering, subtree extraction, realignment, and visualization, but we found no
implemented conditional HD tail test or randomization test.

| Repository | Inspected revision |
| --- | --- |
| [APP-HD-pattern-runner](https://github.com/ador/APP-HD-pattern-runner) | `37166c1d86e8bfa9aeb8ae5e729d28e0600b4a77` |
| [PhyTreeSearch](https://github.com/ador/PhyTreeSearch) | `577e0a60db101ccee16705a28ca9177078fa4982` |
| [ProteinPatternSearch](https://github.com/ador/ProteinPatternSearch) | `9cf77d83575108141bafd3046ef9f1ccf7762e81` |

## What is prior mathematics and what this draft adds

The 2012 APP study already simulated neutral phylogenetic evolution to assess
HD prevalence: <https://doi.org/10.1371/journal.pcbi.1002356>. Thus neither the
biological question nor the existence of an HD significance calculation is new.
Shared-column shuffling, permutation ranks, the Monte Carlo plus-one correction,
and finite-automaton dynamic programming are established methods, credited in
the paper. We did not find the present exact HD-tail complexity classification
in the searched literature.

The proposed new finite contribution is the alignment-specific combination:
literal protein dyads after deleting gaps; an exact multiplicity recurrence
with fixed site strata; and a parsimonious equivalence between a supplied
high-prevalence threshold and directed Hamiltonian paths. The sparse hardness
subclass uses the published primary result of Bosboom et al. (2020), Theorem
3.2, <https://doi.org/10.2197/ipsjjip.28.987>. That classical complexity theorem
is credited, not reproved. The draft's reduction concerns the integer count at
a **supplied threshold**. It does not silently assert hardness for the special
case where the threshold must be the statistic of a supplied observed order.

## Remaining boundary

The principal open task is a valid procedure for the full, data-selected
alignment/tree/fragment pipeline with unknown ancestry and site heterogeneity.
Passing a subtree chosen because it already has a high HD fraction as though it
were fixed would invalidate a test. A fixed or randomization-invariant candidate
family can be handled by recomputing the whole scan; more general selection
must be included in each randomization or justified separately. Rejection of
the stated null is not a model-independent proof of motif-specific selection.

The result is therefore marked **Partial**, despite complete claims for its
explicit finite conditional model. The Lean sources are reviewed proof drafts;
no compilation, kernel checking, Comparator/NanoDa execution, or external
Palomar submission is asserted.
