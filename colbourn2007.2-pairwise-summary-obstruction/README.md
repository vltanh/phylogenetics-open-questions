# Pairwise summaries and the value of triple alignment

**Question:** `colbourn2007.2`, Colbourn–Kumar (2007), [Conclusion](https://doi.org/10.1186/1471-2105-8-140).
**Status:** partial progress; source-reviewed, uncompiled Lean proof draft.

For every positive integer `t`, uniformly stretch each bit of these words `t` times:

| Triple | Ordered pairwise distances | Optimal triple SP cost | Improvement over pairwise sum |
|---|---|---:|---:|
| `(0001, 0110, 1011)` | `(3t, 2t, 2t)` | `7t` | `0` |
| `(0001, 0110, 1101)` | `(3t, 2t, 2t)` | `8t` | `t` |

The alphabet is binary, every row has length `4t`, and substitutions, insertions and deletions all cost one. Thus distance-only predictors can miss an improvement linear in sequence length. A common prediction has absolute error at least `t/2` on one input; any interval sound for both inputs has width at least `t`.

At `t=1`, the full multisets of optimal pairwise edit-count triples also agree, including multiplicities: the first pair has `(3,0,0)` once and `(1,1,1)` five times; the second has `(2,0,0)` once; the third has `(0,1,1)` once. We do **not** claim this stronger summary equality for all stretches.

## General result and scope

The proof supplies a reusable certificate for arbitrary equal-length **binary** base words. An integer table on the base alignment grid is checked against every simplex-gradient/column inequality. A discrete rounded potential proves that the table gives a lower bound for **every** uniform stretch. A matching base alignment, with each column repeated, proves exactness. This certificate system is sufficient; completeness is not claimed.

The source question concerns exact pairwise alignment data broadly. Full positional alignments reveal the words. This result concerns distances, lengths and the stated edit-count summaries; it does not rule out positional compatibility features or predictors under a specified evolutionary distribution. The original question remains open in that broader form.

## Deliverables

- [Paper](docs/paper.pdf), [LaTeX source](docs/paper.tex), and [complete integer tables](docs/tables.tex).
- [Lean definitions](lean/TriplePrediction/Defs.lean), [rounding proof](lean/TriplePrediction/Interpolation.lean), [primal stretching](lean/TriplePrediction/Stretch.lean), [finite certificates](lean/TriplePrediction/Certificates.lean), [history enumeration](lean/TriplePrediction/Profiles.lean), and [main results](lean/TriplePrediction/Main.lean).
- [Independent Challenge](lean/palomar/TriplePrediction/Challenge.lean), [Solution](lean/palomar/TriplePrediction/Solution.lean), [comparator](lean/palomar/TriplePrediction/comparator.json), and [v0.4 metadata](lean/palomar/TriplePrediction/formalization.yaml).
- [Certificate data](checks/certificates.json), [dependency-free checker](checks/verify.py), [recorded results](checks/results.json), and [research/source audit](docs/RESEARCH.md).
- `submission.zip`, with the project path `lean` inside the question directory.

## Verification

The exact Python checker passed **21,504** integer certificate inequalities (including zero masks), all **seven** primal witnesses, **42** independent stretched dynamic-programming checks, and **five** optimal-summary checks. A coordinating agent independently checked the bad-triple certificate and actual potential changes on every grid edge through stretch six. Twelve Palomar target signatures and the copied definitions are synchronized. The paper was rendered and visually reviewed.

The mathematical proofs and Lean source were reviewed by agents. **Lean compilation, kernel checking, Comparator and NanoDa were not run.** Proof modules and Solution contain no intentional `sorry`, `admit`, `native_decide`, or custom axioms. Challenge has twelve deliberate theorem placeholders. The permitted-axiom list is a configuration, not an observed dependency audit. No external Palomar submission or human review is claimed.

```sh
python checks/verify.py
python lean/scripts/sync_challenge.py --check
# To check another equal-length binary certificate in the same JSON format:
python checks/verify.py --certificate my-certificate.json --no-dp
```

Commands for later kernel verification, **not run for this draft**:

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/TriplePrediction/comparator.json
```

Lean and Mathlib are pinned to `v4.37.0-rc1`, including an exact dependency manifest. Rebuild the paper with `pdflatex paper.tex` twice in `docs/`; rebuild the complete archive with `python checks/make_submission.py` after the PDF exists.

## Credits and license

The-Anh Vu-Le directed the research. OpenAI Codex agents found the witnesses, developed the proof, wrote the files and performed source and mathematical reviews. The original authors have not been contacted. Apache-2.0; see [LICENSE](LICENSE).
