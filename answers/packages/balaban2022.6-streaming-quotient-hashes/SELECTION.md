# Selection and repository audit

Audit date: November 29, 2026 (America/Chicago). Base commit:
`0960bcc7ac47dc7e28b8be676aaefecac5665507`.

The catalogue contains 34 theoretical questions in the exact family
`Alignment-free placement`. Selection began with the 2019 questions, then
considered newer questions with precise, reusable computational targets.
Three agents researched distinct tracks in parallel. These packages each
add one directory on a separate branch; no catalogue row is silently marked solved.

## Priority and decisions

| Track | Decision and reason |
| --- | --- |
| `rappas.3` (2019) | First research priority: retain reference positions and define exact, overlap-aware collinear evidence. Status is **Partial**: an exact optimization/certificate and a positive-profile information-loss obstruction, without a biological accuracy guarantee. Classical chaining algorithms are credited. |
| `balaban2022.6` (2022) | **Claimed** computational answer: all four literal NSB quotient Jaccards from unchanged input streams, including the source's strand convention. General alphabet hashing and radix codes are established tools. |
| `romashchenko2023.1` (2023) | **Claimed** algorithmic answer: share every reachable midpoint subproblem at its minimum context threshold. The original computational objective is preserved exactly; implementation integration and performance benchmarking remain future work. |
| `rappas.1`, `rappas.5` | Later IPK/EPIK addresses parallel placement, informative phylo-k-mer filtering, and efficient database construction. These are literature outcomes, not new results in this work. See [EPIK (2023)](https://doi.org/10.1093/bioinformatics/btad692), methods and discussion. |
| `skmer.1` | Answered by [APPLES (2020)](https://doi.org/10.1093/sysbio/syz063), which explicitly uses Skmer distances for placement of unassembled genome skims. |
| `skmer.5` | Partially addressed by [MISA (2020)](https://doi.org/10.1093/bioinformatics/btaa489). Related repository [PR #165](https://github.com/vltanh/phylogenetics-open-questions/pull/165) already investigates mixture identifiability; this overlapping route was excluded. |
| `skmer.3`, `skmer.4`, `skmer.8` | No source-faithful new result established in this pass. Coverage bounds need a literal observation model; completely source-free contamination separation needs identifiable assumptions; large structural events need a specified distance target. Generic lower bounds or an assumed mixture decomposition would not settle those questions. |
| Other 2021-2026 entries | Deferred to prioritize older, well-specified targets. No claim that these questions were solved or exhaustively surveyed is made. |

## Avoiding prior repository work

The audit fetched 311 remote heads and scanned all-history filenames, commit
subjects, and 10,482 distinct historical `.md`, `.tex`, `.lean`, `.py`, and
`.yaml` blobs. The scan excluded the question catalogue itself. The family
search found only four background App-SpaM citations in the separate
`multi-spam.1-branch-lengths` package, with no attempt on the selected questions.
All-state PR searches for the family identifiers likewise returned no direct
matches. A broader placement PR search found the MISA overlap noted above.
The exact scope and hits are recorded in `checks/repository_audit.json`.

Each package's source audit records its primary papers and implementation
snapshots. Searches establish the scope actually checked; they do not certify
universal novelty. Existing general algorithmic ideas are credited. The
mathematical statements, formal review status, and open parts are stated in
the individual paper and README.
