# Research and novelty record

Question: `rivas2008.2`. Record date: 29 November 2026, user-local date.

## Selection and prior-attempt audit

The question asks for arbitrary substitution matrices, residue-dependent deletion rates, and arbitrary insertion distributions. A fresh all-state GitHub pull-request search for `rivas2008` in `vltanh/phylogenetics-open-questions` returned no matches. The supplied local PR audit also contained no matching attempt. No global catalogue files were changed.

Before claiming a new extension, we read the original article and its first three mathematical supplements. Appendix 1 already allows arbitrary reversible substitution matrices under constant deletion and stationary insertion. The main article explicitly discusses numerical exponentiation for further matrix generalizations. Bio++'s RE08 implementation likewise already wraps reversible substitution models. Those observations rule out presenting a larger matrix exponential as the new result.

## Primary sources audited

- Rivas and Eddy (2008), [article](https://journals.plos.org/ploscompbiol/article?id=10.1371/journal.pcbi.1000172), [printable PDF](https://journals.plos.org/ploscompbiol/article/file?id=10.1371/journal.pcbi.1000172&type=printable). Read equations (12), (25)–(29), discussion p. 18 and Appendices 1–3, supplied as supplements `.s002`, `.s003`, `.s004`.
- Lèbre and Michel (2010), [author PDF](https://dpt-info.di.unistra.fr/~c.michel/Michel_Article48.pdf), [DOI](https://doi.org/10.1016/j.compbiolchem.2010.09.001). Their criticism concerns coupling substitution and indel parameters. Remark 4 still assumes a common deletion rate and notes difficulty with residue-specific deletion. We did not find the hidden-placement correction or branching classification there.
- Rivas and Eddy (2015), [publisher article](https://link.springer.com/article/10.1186/s12859-015-0832-5), concerns explicit evolutionary parameterizations compatible with affine pair/profile models. No matching normalization result was located in the audited text.
- Holmes (2017), [full article](https://pmc.ncbi.nlm.nih.gov/articles/PMC5427538/), [DOI](https://doi.org/10.1186/s12859-017-1665-1), explicitly discusses lack of Chapman–Kolmogorov consistency for the Rivas–Eddy gap-augmented sequence models and records earlier criticism. We do not claim that issue as new.
- The later [F84-epsilon-relaxed application](https://pmc.ncbi.nlm.nih.gov/articles/PMC5080320/) still describes the extra-column term and ancestral all-gap marginalization. It changes the single-insertion-origin constraint, not the issue proved here.

The literature search is a bounded priority audit. Failure to find an earlier correction is not a guarantee of novelty, and no author endorsement is implied.

## Decisive convention check

The first finding was the pure-insertion two-tip ordered partition function: with `p=1/2` and both `xi=1/4`, the literal product over all column words has mass `9/7`; with both `xi=1/2`, it diverges. That observation alone has an important convention boundary. Independent insertion columns may be incomparable, and counting one canonical representative or a homology quotient changes the sample space.

We therefore sought an event without that ambiguity. With **no insertions**, geometric root parameter `1/2`, and independent deletion probability `1/2` on each pendant branch, one homologous visible column has exact probability `4/49`. The published single-denominator expression gives `1/14`. Its invisible ancestral residues can occur before or after the one surviving root residue, and these are distinct ordered root histories with the same observed homology. The six histories with at most three root residues already contribute `83/1024 > 1/14`.

The package leads with this robust discrepancy. The pure-insertion theorem retains the explicit ordered-sample-space qualifier.

## Complete results retained

1. Actual all-size ordered-word normalization and divergence.
2. A proved bijection between the actual erasure fibre and its `L+1` hidden runs.
3. Exact normalized marginal, exceptional cases in which a single factor suffices, and exact lost mass.
4. A proper generative column model for every finite nonnegative raw weight vector.
5. Explicit arbitrary-alphabet residue marginalization for every root length, independent-coin construction, exact one-homology counterexample and six actual finite witness histories.
6. Actual finite leaf-column recursions summed to their scalar masses, additive fork defect, and complete one-active-lineage classification.

Every new numbered mathematical result has a complete Lean proof draft. This is not the earlier style of a conditional certificate for an unproved model interface. No new normalization, erasure, or tree identity is assumed.

## Routes deliberately not claimed as completed

A genuine arbitrary-rate sequence CTMC can be approached using ordered multitype branching families. For a residue type `a` and a terminal word `w`, one expects a backward equation containing substitution, type-specific death, and ordered splitting convolutions. For a fixed observed target, its substring coefficients form a finite closed system of nonlinear/linear ODEs. A full result would still need the actual process construction, nonexplosion, exact kernel law, full tree likelihood assembly, and a priority audit against branching/automata methods.

We did not package that sketch as a solution, assume its conclusions, or add isolated formal helper targets for it. The normalized column repair here is not asserted to be that process. The original general arbitrary-rate question remains open beyond the precise formula obstruction established in this directory.

## Review correction

An initial scratch calculation omitted the root termination factor `1/2` when evaluating the one-homology numerical example. Independent review caught it. The final paper, Lean statements and exact checker consistently use `4/49`, `1/14`, and the six-history mass `83/1024`; the general formulas and structural proof were unaffected.

## Reuse boundary

The prior Fan package was parked with an explicit end-to-end checkpoint rather than continued with isolated proof components. This directory is a new question with its own concrete definitions, source, independent Challenge/Solution and verification record. No Fan theorem or assumed asymptotic bridge is imported.
