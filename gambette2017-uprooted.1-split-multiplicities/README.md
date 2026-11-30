# Split multiplicities and one-nested networks

Research question **`gambette2017-uprooted.1`**, from Gambette, Huber and Scholz (2017), *Uprooted Phylogenetic Networks*: extend the split-equivalence theorem from sets to multisets of splits.

The [draft paper](docs/paper.pdf) gives a complete mathematical characterization under the source's conventions. Reconstruct the canonical maximally partially resolved cactus `R` from the split support. Its nonpendant bridges incident with cycles can independently be contracted. Each contraction reduces exactly its own split multiplicity by one; all other counts are fixed. The multiplicities determine exactly which bridges were contracted, and therefore determine the entire network.

For `q` optional bridges, the networks over one support form a family of size `2^q`. Their unhalved L1 multiplicity distance is Hamming distance on those choices. Pendant edges are never optional. The result permits nonbinary tree vertices and arbitrarily many cycles sharing a vertex.

## What is new and what is background

The support reconstruction and uniqueness up to partial resolution are published results of [Gambette–Huber–Scholz](https://doi.org/10.1007/s11538-017-0318-x). This draft refines that description using multiplicities. Its graph proof establishes the more general identity

`multiplicity after contraction + number of selected bridges with that split = original multiplicity`

for actual vertex quotients and actual minimal edge cuts of every connected graph. This is followed by an exact finite inverse and a characterization of all support-preserving bridge selections.

The source announced a future treatment of its multiset question. Targeted primary-literature searches did not find it; novelty remains provisional pending specialist review. No author endorsement is claimed.

The general contraction/bond correspondence is elementary graph background. The proposed contribution is the complete independent multiplicity choices and their recognition, reconstruction and fibre geometry consequences.

## Formal status

**Source-reviewed, uncompiled Lean drafts.** No compilation, kernel check, runtime axiom audit, Comparator run or NanoDa run has taken place. The proof library and independent Solution contain no admissions or added axioms. The Challenge contains intentional theorem placeholders.

The four numbered mathematical statements of the paper have matching Lean statements and proof scripts. The actual graph-to-count bridge is proved in `BridgeCuts.lean`; it is not a stipulated profile formula. `GraphInterface.lean` connects those graph counts to the finite decoder.

The published support normal form, the elementary cactus validity/normalization discussion, the identification of partial-resolution moves with cube edges, and the RAM runtime model are explicit interpretation boundaries. They are explained in the paper and [scope record](docs/SCOPE.md). This is not an end-to-end kernel-certified cactus recognizer.

## Files

- [Paper source](docs/paper.tex) and [PDF](docs/paper.pdf).
- [Lean library](lean/SplitMultiplicity/): definitions, actual graph quotients and cuts, profile inverse, and graph interface.
- [Independent Challenge](lean/palomar/SplitMultiplicity/Challenge.lean), [Solution](lean/palomar/SplitMultiplicity/Solution.lean), Comparator configuration and v0.4 metadata.
- [Executable reconstruction](checks/network.py) and [independent checks](checks/verify.py).
- [Selection and stopped routes](docs/RESEARCH_LOG.md), [verification record](docs/VERIFICATION.md), and [submission instructions](SUBMISSION.md).
- [Submission archive](submission.zip), [payload manifest](MANIFEST.sha256), and [archive hash](submission.zip.sha256).

## Reproduce

```sh
python checks/verify.py
python lean/scripts/prepare.py --check
cd docs
latexmk -pdf paper.tex
```

The literal graph checks cover **1,021 canonical templates**, **2,082 contractions and reconstructions**, and **10,384 rejected multiplicity perturbations**. All edge subsets are checked on eight small profiles. These checks support the general proof and are not a proof by extrapolation.

The JSON program reads `{"n": n, "multiplicities": {"mask": count, ...}}` from standard input. Taxa are `0,...,n-1`; a split is a nonempty bit mask of the side omitting taxon 0. It returns literal network edges, the canonical template, and the contracted bridges, or a rejection reason. See [example input](checks/example.json).

```sh
python checks/network.py < checks/example.json
python checks/package.py
```

The example reconstructs two four-cycles sharing a vertex. Its canonical representative has one bridge joining those cycles; the observed multiplicity identifies that bridge for contraction. The archive builder verifies every payload byte against its manifest and excludes caches and build intermediates.

To run the deferred formal checks in a compatible environment:

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/SplitMultiplicity/comparator.json
```

The package is prepared for Palomar review. It has not been submitted or accepted.

## Credits and license

The-Anh Vu-Le directed the task. OpenAI Codex generated the proofs, source drafts, implementation and manuscript, with separate agents reviewing the graph argument and Lean source. No human line-by-line review is claimed. Apache-2.0; see [LICENSE](LICENSE).
