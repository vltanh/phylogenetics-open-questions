# The low-rate parsimony and profile likelihood landscape on genome states

A partial answer to [moret2005-content.10](../../../questions/moret2005-content.10.json). For rare changes on a fixed finite genome state space, expected parsimony and the leading population profile-likelihood contrast are functions of cuts of the true splits in each candidate topology. The manuscript permits sparse fitted transition graphs and unconstrained continuous fitted branch lengths. It gives the next likelihood coefficient as an optimization over shortest-history polynomials. Both NNI alternatives at one true edge tie through this coefficient and drive their new central edge to smaller order than the true edge scale. The compact shared-support rate-family extension is in the paper.

The [TeX](docs/paper.tex), [PDF](docs/paper.pdf) and [source review](RESEARCH.md) distinguish the extension from Štefankovič and Vigoda's fully positive leading result. The model uses population scores, a fixed finite state space and a common stationary law. General branch scales, unrelated root laws, and finite-sample optimization remain outside the result.

Run `python checks/verify.py`. This checks 192 exact shortest-history polynomial comparisons for NNI neighbors of four- and six-taxon trees, including their central-edge behavior and the metric cut count. It also checks the low-rate likelihood expansion for a small model with different generating and fitted transition supports. It uses only the Python standard library.

The Lean draft specifies the finite tree and rate model, parsimony and likelihood scores, profile over times, polynomial, length bound, and NNI statements. It uses the fixed-generator results. The compact generator-family extension and the SPR consequence remain in the manuscript. Seven library proof holes are recorded. Lean and Comparator compilation were deferred.

The [pinned standalone Palomar archive](submission.zip) contains the Challenge, Solution, metadata, paper and checks. Bernard M. E. Moret, Jijun Tang and Tandy Warnow posed the question. OpenAI Codex derived and drafted the result under The-Anh Vu-Le's direction.
