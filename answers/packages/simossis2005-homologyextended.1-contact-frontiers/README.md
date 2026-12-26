# Contact-aware alignment of composition-adjusted profiles

This draft advances `simossis2005-homologyextended.1`. It combines a composition-adjusted substitution term, an enriched profile–profile scorer and explicit contact agreement in one profile-merge objective.

- The exact recurrence stores only matched past columns with a future contact on both sides. With maximum live endpoint widths \(w_A,w_B\), there are at most \(3\binom{w_A+w_B}{w_A}\) states per prefix pair. The factor three records the previous gap orientation or match.
- An integral minimum-cost flow optimizes the retained contact weight under a live-width budget. Solving the trimmed alignment gives a full-score interval and an additive regret bound from the omitted weight, with a separate term for numerical match-score error.
- The optimizer works on supplied profiles, annotations and penalties. Its exactness concerns a single progressive merge under the stated score. Benchmark accuracy, profile construction and whole-alignment optimality are outside that guarantee.

[Manuscript](docs/paper.pdf) · [TeX](docs/paper.tex) · [Theorem map](docs/theorem-map.tsv) · [Standalone Palomar source](submission/palomar-source.zip)

## Source and prior work

The proposal on p. 823 cites Yu et al. for compositional readjustment and lists alternative profile scores and contact or structural enrichment as compatible changes. The draft uses Yu et al.'s marginal-constrained relative-entropy problem without their optional extra entropy constraint. [Original proposal](https://doi.org/10.1093/nar/gki233) · [Composition adjustment](https://doi.org/10.1073/pnas.2533904100)

The PRALINE server's Table 1 evaluates combined homology extension and secondary structure, using fixed structure-class substitution matrices. PROMALS3D combines homolog-derived profiles, profile–profile HMM scoring and consistency constraints from structural templates. PSI-Coffee uses profile-derived templates in a distinct mode from Expresso's structural templates. MSACompro uses contact information in its guide-tree distances. These stages and score rules differ from an explicit shared-contact reward combined with profile-specific marginal adjustment. [PRALINE](https://doi.org/10.1093/nar/gki390) · [PROMALS3D](https://doi.org/10.1093/nar/gkn072) · [PSI-Coffee and Expresso modes](https://doi.org/10.1093/nar/gkr245) · [MSACompro](https://doi.org/10.1186/1471-2105-12-472)

Evans and Wareham's Theorem 2.1 solves a different arc-preserving objective using arc cutwidth. Prior maximum contact map overlap work gives exact integer-programming solutions and optimality certificates. The draft instead bounds shared-contact dynamic programming by the number of distinct live endpoints and gives width-controlled pruning. The all-state search found no PR for the exact stable question ID. PR #940 treats a related but distinct structural refinement question. [Arc-preserving alignment](https://doi.org/10.1142/9789814447362_0054) · [Exact contact-map overlap](https://doi.org/10.1089/106652704773416876) · [PR #940](https://github.com/vltanh/phylogenetics-open-questions/pull/940)

## Checks and draft Lean

    python checks/verify.py
    python checks/package.py

`checks/contact_align.py` implements the recurrence with traceback, synthetic composition-score calculation and minimum-cost flow. The checker compares 100 synthetic profile pairs against 15,384 complete paths, checks 130 width-limited prunings against edge-subset enumeration, and checks the loss certificates. The numerical composition example uses a synthetic two-symbol alphabet.

Lean is pinned to `leanprover/lean4:v4.37.0-rc1` and Mathlib to `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. The Palomar v0.4 metadata follows schema revision `99c678e569c7c4c0772db297c5ddd5e4c9b6322e`, schema SHA-256 `25ff6b25ca4511635aff4443cf20480c15e59dddf19591c730950b442ea54fce`.

Eight Lean proofs are unfinished. The statements cover the state compression, combinatorial count, structural restriction to per-endpoint cutoffs, and score certificates. The full recurrence, complexity analysis, flow reduction and profile adjustment are documented in the manuscript. Lean and Comparator execution were deferred.

V. A. Simossis, J. Kleinjung and J. Heringa posed the question. The-Anh Vu-Le directed the work, and OpenAI Codex developed the proofs, code and draft Lean statements.
