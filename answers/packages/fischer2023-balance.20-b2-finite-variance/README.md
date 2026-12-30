# Exact finite variances of the B₂ index

The base-two entropy of a random root-to-leaf walk has zero variance under both the Yule and uniform labelled-tree models through three leaves. Both variances then increase strictly. The Yule variance exceeds the uniform variance at four and five leaves. From six leaves onward, the uniform variance is larger.

The [paper](docs/paper.pdf) derives a central-binomial formula for the Yule model and a finite Catalan sum for the uniform model, with a scalar recurrence for exact evaluation. The [values](checks/values.tsv) are exact fractions. The [proof map](docs/FORMALIZATION.md) and [verification instructions](VERIFICATION.md) cover leaf-growth identities, the PDA split law, the moment series and the comparison theorem.

The [survey](https://doi.org/10.1007/978-3-031-39800-1) asks for finite variances in Chapter 11. [Bienvenu, Cardona and Scornavacca](https://doi.org/10.1007/s00285-021-01662-7) give the means and limits and a recurrence for the Yule variance.
