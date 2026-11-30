# When uniform-cost restricted edits compute unrestricted edit distance

Question **`ukkonen1985.1` (1985)** asks when restricted and unrestricted edit distance coincide. This package gives a complete answer for the four-operation family with uniform costs. The original question for arbitrary substring-replacement operations remains **partial**.

Let insertion, deletion, substitution, and adjacent transposition cost nonnegative real numbers `I, D, S, T`. Over any alphabet containing at least three symbols,

**Restricted and unrestricted distance agree on every pair of finite strings if and only if `T ≥ min(2S, I + D)`.**

The theorem allows zero costs, unequal insertion/deletion costs, irrational prices, and strings of arbitrary length. Under the condition, every unrestricted script has an ordinary alignment **without transpositions** of no greater cost. Below the threshold, the fixed pair `AB → BCA` has restricted distance `I + min(2S, I+D)` and unrestricted distance at most `I + T`. It therefore certifies a gap of at least `min(2S, I+D) − T` and a violation of the restricted triangle inequality.

## What this contributes

The unit-cost `CA → ABC` counterexample is known; see [Zhao and Sahni (2019)](https://doi.org/10.1186/s12859-019-2819-0) and [van der Loo (2014)](https://doi.org/10.32614/RJ-2014-011). This package does not claim that example as new. It gives the complete symbolic cost-region characterization and formalizes actual unrestricted scripts, restricted alignments, their cost sets, and their real infima. No normalization principle or triangle inequality is assumed in the definitions.

[Ukkonen (1985), Section 4](https://doi.org/10.1016/S0019-9958(85)80046-2) asks the broader operation-set question. [Lowrance and Wagner (1975)](https://doi.org/10.1145/321879.321880) give a different cost condition for an unrestricted recurrence: `2T ≥ I+D`. It does not ensure agreement with restricted alignment. Priority for the complete weighted characterization should receive external literature review; the elementary ingredients and known counterexample are explicitly credited.

This is a correctness test for choosing an edit-distance routine. It does not establish improved biological accuracy or a new consistent phylogenetic estimator.

## Practical cost check

```sh
python3 checks/classify_costs.py 1 1 1 1
python3 checks/classify_costs.py 1 1 1 2
python3 checks/classify_costs.py 1/3 7/4 2/5 1/2 --alphabet-size 4
```

The tool uses exact rational arithmetic. In the equality region it reports that ordinary alignment suffices; outside it, for alphabets of size at least three, it returns the separating strings and certified gap bound. For smaller alphabets below the threshold it reports that the question is outside this theorem's scope. The parser and Python program are illustrative software, not Lean-verified executable code.

## Proof structure

1. Compose two ordinary alignments by induction on their source, intermediate, and target lengths, checking all insertion/deletion interactions.
2. Replace each swap by either two substitutions or one deletion and insertion, then compose the replacements. This proves normalization for all finite scripts.
3. Derive equality of the actual cost-set infima, after proving nonemptiness and nonnegative lower bounds.
4. Analyze all restricted alignments of `AB → BCA`. A transposition cannot occur; either both original symbols are substituted, or a deletion requires two insertions. This gives the exact restricted value and proves necessity.

## Paper and formal correspondence

The draft is [docs/paper.pdf](docs/paper.pdf), with source [docs/paper.tex](docs/paper.tex).

| Paper result | Lean declaration in `UniformEdit` |
|---|---|
| Lemma 1: alignment composition | `Alignment.compose` |
| Lemma 2: restricted script inclusion | `Restricted.toScript`, `unrestricted_le_restricted` |
| Lemma 3: constructive normalization | `Script.normalize` |
| Lemma 4: exact separating-pair value | `witness_restricted_value`, `witness_script` |
| Theorem 5: complete uniform-cost classification | `uniform_cost_characterization`, `normalizable_iff_threshold` |
| Corollary 6: quantitative gap and triangle failure | `quantitative_gap`, `witness_triangle_failure` |

## Verification and Palomar

```sh
cd lean
lake exe cache get
python3 scripts/verify.py
python3 scripts/compare_exports.py --per-theorem --report ../checks/comparator-report.json
cd ..
python3 checks/verify.py
cd docs
latexmk -pdf paper.tex
```

Lean and Mathlib are pinned to `v4.37.0-rc1`. The independent Challenge imports only Mathlib and copies the definitions byte for byte. Its four intentional `sorry` placeholders specify the task; the Solution imports the proved implementation and restates exactly those statements. The axiom audit covers every numbered result of the paper. Comparator is configured to permit only `propext`, `Classical.choice`, and `Quot.sound`, with NanoDa enabled.

**Recorded verification (November 29, 2026):** all four implementation modules and both Palomar modules compiled successfully with the pinned Lean compiler. The 11-declaration audit found only the three permitted standard axioms, and the definition-synchronization check passed. The eight rational boundary illustrations and the binary-scope guard also passed. See [checks/verification.md](checks/verification.md) for the exact scope of these checks.

Export-mode Comparator successfully matched all four submitted theorem statements and checked their permitted axioms. Its sandboxed secondary Lean and NanoDa processes could not start: Bubblewrap reported `Failed to create NETLINK_ROUTE socket: Operation not permitted`. The full [machine-readable report](checks/comparator-report.json) therefore records `not-accepted`; no secondary-kernel acceptance is claimed. The sandbox and NanoDa configuration remain enabled. The source compilation, axiom audit, and definition check above completed independently of that platform limitation.

The sequential `verify.py` helper reproduces the direct source checks while limiting compilation to one process. The export helper compares those compiled modules without claiming a fresh build inside Comparator's sandbox. A normal fresh-source Comparator invocation is `lake env lake comparator --config=palomar/UniformEdit/comparator.json`.

The Palomar project path is `ukkonen1985.1-uniform-edit-normalization/lean`. The submission files are in `lean/palomar/UniformEdit/`: `Challenge.lean`, `Solution.lean`, `comparator.json`, and `formalization.yaml`. This prepares a submission; it does not submit it to an external registry.

## Remaining scope

The arbitrary-operation question remains open here. Symbol-dependent costs and the necessary condition over binary alphabets require new arguments; the three-symbol witness cannot settle them. No finite computation is presented as proving either extension.

## Layout and provenance

`lean/UniformEdit/` contains definitions, constructive alignment lemmas, distance comparison, and the main results. `docs/` contains the paper. `checks/` contains the rational-cost interface and independent finite illustrations. `lean/scripts/` contains the axiom audit and definition synchronization check.

The-Anh Vu-Le directed the project. OpenAI Codex developed the proof and wrote the Lean, paper, and package. No human review, external acceptance, or endorsement by the cited authors is asserted. License: Apache-2.0, following the repository.
