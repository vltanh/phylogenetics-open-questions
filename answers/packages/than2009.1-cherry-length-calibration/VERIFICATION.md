# Verification record

Checks repeated on 30 November 2026:

- Primary-source checks and prior-package screening; the solved MRP route was excluded and the known conditional monophyly bound was credited.
- Independent mathematical/source review by the coordinating agent, including staged outside arrivals and the distinction between topological reconciliation and realized lineages.
- Root continuation is an actual recursive first-merger computation, with a finite induction identifying its closed form.
- Exact independent checks: 100 root recursions, 84,375 admissible competitive kernels, 21,000 staggered inversions, 2,047 ordered collision strings and 336 binomial coverage laws.
- A separate labelled genealogy implementation, `checks/msc_verify.py`, checks 51 exact envelopes on three through six taxa, plus both positive balanced-quartet collision points. It integrates the labelled pure-death coalescent rather than using the new envelope in its calculation.
- All 21 Challenge/Solution signatures and copied definitions match. The proof library and Solution contain no proof admissions, custom axioms or native reduction trust shortcuts.
- Metadata validates against the official formalization.yaml v0.4 schema.
- Five-page paper compiled from LaTeX, all pages rendered and visually inspected. No unresolved references or overfull boxes.
- The illustrative exact-binomial CLI invocation with 8 taxa, 268 loci and 2 failed cherry clades gives a 95% coalescent-length interval approximately `[3.21776547, 6.90744007]`, under the stated independent exact-gene-tree model. This is not a raw-data reanalysis.

All 21 targets passed the pinned Lean build and sandboxed Comparator with
Lean's default kernel. The enforcing audit checked 125 library and Solution
declarations and reported only `propext`, `Quot.sound` and
`Classical.choice`. NanoDa was disabled locally.

Formal scope: the concrete finite first-event continuation model and its algebraic/likelihood consequences. The raw MSC probability-space construction, the genealogy-to-kernel semantic bridge and classical binomial coverage are explicit background outside Lean. The original question remains partial.
