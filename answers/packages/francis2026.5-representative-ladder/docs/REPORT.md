# Weighted representation of rooted triples

[Francis and Semple, Section 1](https://doi.org/10.1007/s00285-026-02483-2) ask for a normal network representing a collection of rooted triples. Their reconstruction theorem concerns the complete display set of a network without near reticulations. The representative maximizes nonnegative displayed weight, allowing conflicts, extra displayed triples and near reticulations. The guarantee under a smaller cap is a lower bound. Reconstruction from a complete display set is a separate question.

The two root paths consisting of vertices of indegree one force their terminal leaves apart. The [fan construction](../lean/RepresentativeLadder/Fan.lean) allows every other leaf to choose an arm independently in each switching. Choosing terminals of minimum pair weight realizes the [optimum](../lean/RepresentativeLadder/Optimal.lean). This score can favor networks displaying many resolutions of the same taxon triple.

[Byrka, Gawrychowski, Huber and Kelk, Theorem 1](https://doi.org/10.1016/j.jda.2009.01.004) give the conditional-expectation procedure for relabelling a template. The argument applies to any certified subset of its displayed triples. With a binding cap the [fitter](../src/representative.py) compares a tree, a normal gall, eligible guarded ladders and a fan whose switchable leaves carry balanced pendant trees. A three-set with a repeated pendant group has a single fixed topology. Distinct groups inherit the corresponding fan resolutions.

Lean verifies the missing pair for arbitrary binary normal networks, the fan and its exact weighted optimum, the coverage criterion and sharpness, contracted switching and cap arithmetic, guarded switching witnesses and weighted relabelling. Weights use cleared denominators. Pendant substitution, counting the classes of triples, guarded ladder normality, asymptotics, complexity and the Python implementation are outside the kernel proof.

[Proof map](FORMALIZATION.md) · [Executable checks](../VERIFICATION.md)
