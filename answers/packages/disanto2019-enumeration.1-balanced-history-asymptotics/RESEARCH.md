# Selection and prior-work audit

Original research audit: 29 November 2026; source and verification review: 1 December 2026. Base main commit: `0960bcc7ac47dc7e28b8be676aaefecac5665507`. Selected question: `disanto2019-enumeration.1`, preserved verbatim in `question.json`.

The question asks: “What is the asymptotic growth of the number of coalescent histories for completely balanced trees βn, and can the generating tree and generating function approaches used here for compact histories be extended to coalescent histories?” The catalogue locates it in Section 6, p. 185, with the unknown growth first noted in Section 4, p. 168.

## Repository search

The coordinator refreshed the open/closed PR inventory to 365 entries. Fresh GitHub exact-ID and related-keyword searches covered balanced histories, weighted Dyck paths, last descent, nonequivalent ancestral configurations, and candidate question IDs. Local remotes were refreshed before a source scan over 405 refs. The exact-ID scan searched Markdown, TeX and Lean sources for `disanto2016.3`, `disanto2019-enumeration.1`, `disanto2019-local.2`, `disanto2019-local.3`, and `alimpiev2021.1`; it found no hits. The scan summary is retained in `checks/repository_audit.json`.

The related-keyword PR results were inspected. PR #319 concerns the maximum over matching trees and cites weighted Dyck paths as prior background. PR #151 concerns compact-history extremizers; it does not attempt ordinary balanced-tree asymptotics. Existing `himwich2020.1` caterpillar-spectrum work was also excluded. No previous attempt on the selected fixed-shape problem was found. This is an audit of available work, not a claim about every unpublished draft.

PR #319 supplies explicitly attributed generic tree/history definitions and the elementary hook lower-bound argument. Its earlier maximum theorem, growing-core/caterpillar-stem construction, and lodgepole comparison are not resubmitted as new results. No files in that published question directory were modified.

## Primary literature

| Source | Checked material and consequence |
|---|---|
| Disanto–Rosenberg, *Enumeration of compact coalescent histories for matching gene trees and species trees* (2019), [DOI](https://doi.org/10.1007/s00285-018-1271-5), [full author PDF](https://rosenberglab.stanford.edu/papers/DisantoRosenberg2019-JMathBiol.pdf) | Full primary paper, with focus on definitions, Section 4 and Section 6. The ordinary balanced-history asymptotic is explicitly unknown; compact balanced histories have finite exponential constant near 2.8565. |
| Rosenberg, *Counting coalescent histories* (2007), [author PDF](https://rosenberglab.stanford.edu/papers/Rosenberg2007-JCB.pdf) | Ordinary history definition and general extended-history recursion; the numerical evaluator is an implementation of this prior method. |
| Disanto–Rosenberg, *Asymptotic properties... caterpillar-like families* (2016), [DOI](https://doi.org/10.1109/TCBB.2015.2485217), [preprint](https://arxiv.org/abs/1503.05791) | Fixed-seed Catalan-order result. Its increasing-stem regime does not cover perfect balanced trees of increasing height. |
| Disanto–Rosenberg, *Coalescent histories for lodgepole species trees* (2015), [DOI](https://doi.org/10.1089/cmb.2015.0015) | Double-factorial comparison family; separate topology and growth scale. |
| Rosenberg–Degnan (2010), [DOI](https://doi.org/10.1016/j.tpb.2009.12.004) | Standard actual ancestry-map definition and matching/nonmatching distinction. |

Primary-source searches combined “coalescent histories”, “completely balanced”, “asymptotic”, “log”, the exact limiting constant `0.388386`, and relevant author/title terms. The returned material described compact-history exponential growth, fixed-seed families, ordinary-history recurrences, and lodgepoles. The coordinating agent independently searched the balanced asymptotic and constant. No located primary source states the finite sandwich or limiting constant claimed here. Expert review may identify further prior work.

## Other candidates considered

- `disanto2016.3`: count Wu-equivalence classes of ancestral configurations. The primary follow-up [Disanto–Rosenberg, DOI 10.1007/s11538-017-0342-x](https://doi.org/10.1007/s11538-017-0342-x) supplies bounds but not the exact general growth constants. A correct treatment needs the actual Wu equivalence, which cannot safely be replaced by a simple tree-automorphism orbit recurrence. Deferred.
- `disanto2019-local.2` and `.3`: weighted-Dyck last-descent and local-height asymptotics. The [primary paper](https://doi.org/10.1007/s42452-019-0564-7) offers secant/Meixner relations but marks the quadratic local-height estimates as heuristic. Potentially valuable, but analytic limit-law work was less immediately tractable than the complete balanced-tree sandwich. Deferred.
- `alimpiev2021.1`: extend caterpillar-species enumeration beyond two gene-tree cherries. The general Rosenberg counting recursion already exists, so a generic dynamic program alone would not settle the requested structural extension. Deferred rather than claiming a rediscovered algorithm.

## Claimed scope

The new result completely determines ordinary balanced-history growth to an explicit additive `O(n log log n/log n)` error in its logarithm, identifies the normalized nth-root constant, and proves the leaf-count ordinary generating function has radius zero. This answers the asymptotic-growth component at the scales used in the source. The separate generating-method extension is explicitly asked on printed page 185 and remains unresolved here; radius zero does not exclude every generating-tree or formal generating-function approach. The combined question therefore stays Partial, while the complete growth claim stays Claimed and its checked finite artifact is Verified. No stronger raw-count ratio or unspecified useful normalization is required for the growth answer. Nonmatching histories, compact-history extrema and hardness of probability calculations concern other problems.
