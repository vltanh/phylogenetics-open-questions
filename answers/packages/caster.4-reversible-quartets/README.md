# Two sites per locus suffice for CASTER under general time reversibility

[Hexagon preprint](https://hexagonmath.org/abs/2701.00921v1) · [Preprint source and Lean proofs](https://hexagonmath.org/src/2701.00921v1) · [Paper](docs/paper.pdf) · [TeX](docs/paper.tex) · [Source audit](SOURCE_AUDIT.md) · [Proof guide](CLAIM_MAP.md) · [Formal audit](docs/REPORT.md) · [Credits](docs/CREDITS.md)

Zhang, Nielsen and Mirarab asked whether CASTER can weight sites or site pairs under general time reversibility without grouping nucleotides. On each quartet, compare the two letters on one side of a proposed split in the first column with those on the other side in the second column. Weight each double match by the reciprocal of the product of the equilibrium frequencies of its letters and average over orientations.

The two sites share a genealogy and substitution process. Conditional on them the columns evolve independently. The mean score decreases with the sum of the two path lengths. A crossed pairing traverses the internal edge twice. Under the multispecies coalescent the true unrooted species tree is eventually the unique maximizer almost surely. The rate functions may depend on the population and time. Across independent identically distributed loci the generator, frequencies and rate functions may vary jointly. One can estimate a common equilibrium law or supply the frequencies at each locus.

For single columns a hidden multiplier with unknown probabilities can make different species quartets have identical alignment laws even at a known generator. The paper characterizes the generators admitting fixed single-site scores. A fitted score recovers the tree under independent rate variation across populations, including deterministic variation without a clock. A shared multiplier can reverse this comparison.

## Formal statements

[Definitions](lean/CasterGTR/Defs.lean) · [Species trees](lean/CasterGTR/Global.lean) · [Caterpillar sampler](lean/CasterGTR/SamplerBridge.lean) · [Single-site laws](lean/CasterGTR/Concrete.lean) · [Challenge](lean/palomar/CasterGTR/Challenge.lean) · [Solution](lean/palomar/CasterGTR/Solution.lean) · [Comparator](lean/palomar/CasterGTR/comparator.json) · [Metadata](lean/palomar/CasterGTR/formalization.yaml) · [Standalone project](https://github.com/vltanh/phylogenetics-open-questions/tree/6dd88f0a1047b47ef1b4ab8ae6d2edb8a0b38b6e)

The [formal audit](docs/REPORT.md) explains the model and the scope of the proofs. The [proof guide](CLAIM_MAP.md) maps the claims to comparison targets and library lemmas. The [Lake manifest](lean/lake-manifest.json) pins the coalescent and phylogenetic libraries used in the proofs.

The [Lean archive](submission.zip) contains a standalone Lake project. The [source archive](palomar-source.zip) includes the article and checks. Both are deterministic.

## Reproduction

Use Python 3.11 or later. The [finite checks](checks/examples.py) use the standard library. They enumerate patterns, verify the generator, its fourth moments and its failure of lumpability, and test the speed mixture, outgroup equations, reversal and inversion.

```sh
python3 -B checks/examples.py
python3 -B checks/package.py --check
sha256sum -c MANIFEST.sha256
```

For an isolated comparison, run from this directory on Linux with elan and bubblewrap installed. The project pins the Lean toolchain and Mathlib. Limiting the thread count reduces memory use during kernel replay.

```sh
sha256sum -c submission.zip.sha256
mkdir -p "$HOME/.local/state/agent-scratch"
work=$(mktemp -d -p "$HOME/.local/state/agent-scratch" CasterGTR.XXXXXXXX)
unzip -q submission.zip -d "$work"
(
  cd "$work"
  export LEAN_NUM_THREADS=4
  lake exe cache get
  lake build
  lake env lean scripts/Audit.lean
  LEAN_NUM_THREADS=2 lake env lake comparator --config=palomar/CasterGTR/comparator.json
  LEAN_NUM_THREADS=1 lake env leanchecker --verbose CasterGTR
)
LEAN_NUM_THREADS=2 python3 -B checks/replay.py "$work"
```

The replay script verifies the digest of Con-Ron. Supply `--con-ron PATH` if needed. It exports the Challenge and Solution separately and compares them with Lean, Nanoda and verified Con-Ron. The Challenge contains statement templates. The library and Solution do not import it.

The PDF uses pdfTeX from TeX Live 2026. For a reproducible build in that environment, run the following commands.

```sh
cd docs
export TZ=UTC SOURCE_DATE_EPOCH=1798831100 FORCE_SOURCE_DATE=1
pdflatex -halt-on-error -no-shell-escape paper.tex
pdflatex -halt-on-error -no-shell-escape paper.tex
pdflatex -halt-on-error -no-shell-escape paper.tex
```
