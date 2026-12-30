# Sharp discordance attribution bounds and a three-exposure gene exchange rate

Partial answer to rosenberg2002.6. A latent route and call model combines ordinary lineage sorting, a specified exchange route, mistaken orthology and finite-sequence category uncertainty. The draft gives sharp exchange-fraction and attribution bounds. Three equally spaced exposure levels identify a single exchange hazard under invariant route-specific call laws and a common misassignment fraction. Two levels can be observationally equivalent at different rates.

- [Manuscript](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Exact rational checks](checks/verify.py) and [reference calculations](checks/discordance.py)
- [Draft Lean targets](lean/Discordance/Results.lean) and [standalone Palomar source](submission/palomar-submission.tar.gz)

Run the exact checks with Python 3.10 or newer.

    PYTHONDONTWRITEBYTECODE=1 python3 checks/verify.py

The reference code computes one-stratum intervals, witness couplings and exposure checks. The paper specifies linear programs for conditional attribution. It assumes externally supplied clean category laws or comparable exposure strata. Fitting a general coalescent with variable route laws or an unknown ascertainment scheme remains open.

Eight draft Lean proofs are unfinished. Lean compilation and Comparator were deferred. Noah A. Rosenberg posed the question. The-Anh Vu-Le directed the research. OpenAI Codex developed the draft, checks and Lean statements.
