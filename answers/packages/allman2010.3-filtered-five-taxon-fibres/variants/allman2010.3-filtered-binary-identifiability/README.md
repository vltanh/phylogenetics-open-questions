# When informative-character filtering hides a molecular clock

[Paper](docs/paper.pdf) · [TeX](docs/paper.tex) · [Proof map](docs/FORMALIZATION.md) · [Verification](VERIFICATION.md)

[Allman, Holder and Rhodes](https://doi.org/10.1016/j.jtbi.2009.12.001) ask whether retaining only parsimony-informative patterns destroys numerical identifiability when a cherry has equal pendant matrices. The answer to [`allman2010.3`](../../../../../questions/allman2010.3.json) is yes, even with the same rooted topology and a strict clock.

## Positive fidelities

The known unrooted tree has cherries 12 and 45, central taxon 3, pendant fidelities `a,b,c,d,e` and internal fidelities `u,v` leading to the cherries in that order. All fidelities lie strictly between zero and one. For `a=b`, uniqueness among arbitrary positive competitors holds exactly when `d ≠ e` and `au(1+c²) ≠ c(1+a²)`. Reflect the tree when only the right cherry is equal. Each nonunique fiber has an explicit open interval of parameters.

## Molecular clocks

With positive binary clocks on the same unrooted topology, a fixed root edge gives uniqueness except when leaf 3 is the outgroup and both cherries have equal heights. In that case the clock fiber is an open ray in `z=(1+a²)/(1−a²)`. Outside this family the unknown root allows at most two solutions.

[The finite example](checks/clock_two.json) has one root on `u` and another on `c`. [The ray example](checks/clock_ray.json) has a clock realization for every `z>5/2`.

## Exact inverse

Supply positive weights proportional to the complement-pooled probabilities on minority pairs. Use rational strings for nonintegral values. The [inverse](infer_parameters.py) gives exact squared fidelities and accepts `--clock` to restrict both points and competitors to the clock model.

```sh
python3 -B infer_parameters.py checks/single_equal_example.json
python3 -B infer_parameters.py checks/singular_example.json
python3 -B infer_parameters.py checks/clock_two.json --clock
python3 -B infer_parameters.py checks/clock_ray.json --clock
python3 -B infer_parameters.py checks/clock_ray.json --parameter 3
```

The tests assume exact probabilities. Classifying noisy observations or unknown unrooted topologies requires separate methods.

Lean starts with the binary Markov sum and checks the positive fiber, the determinant in both orientations, the affine bounds, positive root splits, the clock tests, the ray and the sharp finite bound. The interpretation of path products, the enumeration of pendant outgroups, hidden-state permutations and the inverse program are outside Lean.
