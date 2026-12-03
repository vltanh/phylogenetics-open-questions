# The general Markov plus invariable-sites ideal on a resolved quartet

This draft addresses [allman2008.2](../../../questions/allman2008.2.json) as posed after Conjecture 10 in Allman and Rhodes (2008). For any alphabet size \(k\ge2\), it gives the full ideal on the resolved quartet \(12\mid34\), and relabeling covers the other resolved quartets. The formula uses homogeneous degree-\(k+1\) edge and cherry polynomials in the nonconstant coordinates and saturation by a specified determinant-discriminant product. The result is an equality of ideals and includes the chart boundary. It gives a finite global generator recipe using one auxiliary variable and an explicit degree bound. For every \(k\ge3\), a tensor with rank \(k\) satisfies all edge minors of the required size but fails a cherry equation.

The small polynomial list is used with saturation. The finite generator algorithm outside the chart uses a general, very large bound. The distinct star-tree model and minimal unsaturated generators are outside this draft. Proposition 6 of Allman and Rhodes supplies the published binary alphabet case. Their Proposition 9 gives the projection step. [PR 1295](https://github.com/vltanh/phylogenetics-open-questions/pull/1295) treats binary alphabets on larger trees using rank equations.

- [TeX manuscript](docs/paper.tex) and [PDF](docs/paper.pdf)
- `python checks/verify.py` checks the Vandermonde chart and the rank-only counterexamples for alphabet sizes 2–8 in exact arithmetic. The arguments for arbitrary size and the saturation step are in the manuscript.
- `python checks/sync_palomar.py` checks the matching Challenge and Solution signatures.
- `python checks/package.py` verifies the [standalone source archive](submission/palomar-source.zip) and [SHA-256](submission/palomar-source.sha256).

[Model.lean](lean/GMIQuartet/Model.lean) defines the complex model, its projection, equation polynomials and denominator. [Results.lean](lean/GMIQuartet/Results.lean) records the cyclic-vector lemma, saturation, translation and affine normalization, elimination and degree bound, and the explicit counterexample. It formulates the finite generator conclusion as ideal generation in bounded total degree. The five library proof bodies are unfinished, including localization, normalized frame reducedness, and the Macaulay step. Lean compilation and Comparator are deferred.

Elizabeth S. Allman and John A. Rhodes formulated the problem and supplied the projection and ordinary-model commutation methods. The-Anh Vu-Le directed the research. OpenAI Codex developed the new ideal formula, rank-only counterexample, exact checks, manuscript and draft Lean code for Formal Phylogenetics.
