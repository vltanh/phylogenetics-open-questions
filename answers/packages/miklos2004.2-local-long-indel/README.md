# Local long-indel alignment

Draft resolution of `miklos2004.2`. This package uses the four published chop-zone tables to infer unknown core intervals within two otherwise independent background sequences. It reports exact local likelihoods, match and cut probabilities, and a best local matching. The input tables can be supplied with bounds to certify posterior error.

- [Manuscript](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Python reference](checks/local.py) and [exact checks](checks/verify.py)
- [Lean definitions and statements](lean/LocalIndel/Results.lean) and [standalone package](submission/palomar-submission.tar.gz)

Run `PYTHONDONTWRITEBYTECODE=1 python3 checks/verify.py` from this directory. The reference code uses Python 3.10 or newer and the standard library. Use a list of four dictionaries indexed by unmatched ancestral and descendant counts in leading, internal, trailing and no-match order. The match matrix is indexed by positive residue coordinates using ratios of substitution probability to stationary destination probability. Supply prefix and suffix length probabilities for each word as sequences in increasing length order starting at zero. Use `Fraction` for exact rational inputs. `align_local` returns likelihoods divided by the independent letter mass and the posterior grids, and `best_local` returns the best cuts and matched coordinates. Both have a `require_match` option. If the input likelihood is zero, the returned posterior grids are zero and no maximum traceback is returned.

Four Lean proofs remain unfinished. The dependency pins, Challenge and Solution definitions, metadata and comparator configuration are included. Compilation and Comparator were deferred.

Miklós, Lunter and Holmes supplied the model and question. The-Anh Vu-Le directed the catalogue work. OpenAI Codex developed the draft and the checks.
