# When can a gene weight be reused across ILS levels?

The [manuscript](docs/paper.pdf) partially answers the supertree weighting
question `burleigh2006.1`. The model uses a known symmetric gene-topology error
channel and a supplied quartet multispecies coalescent branch signal.

Fixed nonnegative weights preserve every likelihood maximizer, including ties,
on every panel with arbitrary class multiplicities throughout an open signal
interval exactly when uninformative classes have weight zero and all
informative classes have a common fidelity and a common positive weight.
The paper gives explicit reversals, posterior amplification, and the finite
expected score gap. General supertree weighting remains open.

The reference program computes likelihoods and posteriors exactly for rational
inputs and reports branch-specific log weights.

```sh
python3 algorithm/weights.py --signal 1/2
python3 algorithm/weights.py --signal 19/20 --repeat 100
python3 algorithm/weights.py --reliabilities 81/100,2/5,2/5 --signal 1/4
```

Run `lake build` in `lean/`. Lean, NanoDa and verified Con-Ron accepted all
nineteen [Palomar targets](lean/palomar/GeneWeights/comparator.json).
The [standalone archive](submission.zip) includes the manuscript, program,
and Lean project. Verify its digest with `sha256sum -c submission.sha256`.
