# When maternal-only DLCoal histories are rare

[Manuscript](docs/paper.pdf) · [Review and Lean coverage](docs/REPORT.md)

The paper answers the rarity question for the balanced four-species example in Parsons et al. For a family observed in all species, the chance of a visible terminal duplication with no visible interior duplication is at most $4\lambda/\mu$ when $\lambda<\mu$. This count bound includes histories with interior births erased by pruning. For raw mother-only histories, the probability that distinct terminal lineages reach an ancestral population also diminishes when terminal pair coalescence rates increase.

The strict probability concerns all sampled lineages and also excludes mergers below the root. The paper gives a positive-loss integral for this event and a bound on its expected number of affected quartet choices.

Run the certified evaluator and its checks with Python 3.

```sh
python3 -B checks/history_bounds.py checks/example.json
python3 -B checks/verify.py
```

Input numbers may be rational strings. The output gives outward-rounded interval endpoints. The cutoff must make the Poisson tail ratio smaller than one, and divisions require intervals with positive lower endpoints. The evaluator reports conditional bounds when the lower bound on all-species presence is positive.

Run the pinned Lean checks from this directory.

```sh
cd lean
lake build
lake env lean -DwarningAsError=true scripts/Audit.lean
```
