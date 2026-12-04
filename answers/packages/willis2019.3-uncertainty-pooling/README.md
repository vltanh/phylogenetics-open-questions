# Sharp uncertainty bounds for pooling phylogenetic trees near polytomies

Given study means, Fréchet variances and fixed weights, the manuscript gives the exact possible pooled means on spiders and their products. Every point of a spider's identified interval has a witness using at most three atoms per study. Folded first moments characterize when uncertainty laws are equivalent for all mixtures.

## Compute the interval

Run `python3 checks/pooling.py` with SymPy installed. The example gives radii from 0 to 1/2 on the first ray. The `pooled_witness` function constructs laws attaining any radius in the interval.

## Manuscript and Lean

[Manuscript](docs/paper.pdf) · [LaTeX source](docs/paper.tex)

Lean verifies the sharp three-atom interval, actual finite-law bounds and risks, exact pooling on the two-ray line, folded-score equivalence, the sharp score-error bound and conditional confidence transfer. Its product statements use marginal risks and per-factor summaries. The manuscript gives the common-edge geometry for the BHV application. General BHV meta-analysis and calibration under a sampling model remain open.

    cd lean
    lake build

[Finite laws](lean/UncertaintyPooling/LawBridge.lean) · [Product risks](lean/UncertaintyPooling/Products.lean) · [Palomar metadata](lean/palomar/UncertaintyPooling/formalization.yaml) · [Standalone archive](submission.zip)

The-Anh Vu-Le directed the work. OpenAI ChatGPT contributed the mathematical argument and original formalization. OpenAI Codex verified the mathematics and completed the Lean build. [Apache-2.0](LICENSE)
