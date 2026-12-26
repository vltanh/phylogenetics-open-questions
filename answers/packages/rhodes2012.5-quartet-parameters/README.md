# Numerical identifiability for known quartet mixtures

Rhodes and Sullivant ask for numerical identifiability when the two quartet trees in a general Markov mixture are given. The draft treats both repeated and distinct splits. It fixes an internal root per class and allows the independent hidden-state permutations at both vertices and any class permutation preserving the supplied array of trees. [Section 2.2 and Section 5, p. 229](https://doi.org/10.1007/s11538-011-9672-2)

- Repeated split: all numerical parameters are generically identifiable with $r$ classes if $r\kappa\le (\kappa-1)^2$. This includes two classes with at least four states. Recovery uses the rank-one lines in the known split's two flattening spaces, then identifies the classes as connected components of the recovered positive blocks. [Generalized trisecant lemma, Theorem 1.1](https://doi.org/10.1016/j.jalgebra.2026.02.001)
- Distinct splits: the generic fiber is finite and the parameters are locally identifiable for three or more states. The same finite and local conclusion holds on a repeated ternary quartet.
- Binary states: the generic local fiber has dimension eight for either pair type.

The draft leaves global uniqueness open for distinct trees and for two copies of a ternary quartet. Its exact-data inversion does not address finite-sample stability. The separately supplied topologies distinguish it from [the topology-identification draft for rhodes2012.4](https://github.com/vltanh/phylogenetics-open-questions/pull/1143).

Read the [paper](docs/paper.pdf) or [TeX source](docs/paper.tex). Run the standard-library certificate with `python3 checks/verify.py`. It verifies each binary and ternary Jacobian column by an exact unit step, computes both normalized and unnormalized ranks by modular elimination, and checks the cyclic distinct-tree specialization at alphabet sizes four, five and six. See [LEAN.md](LEAN.md) for the standalone uncompiled statements.

John A. Rhodes and Seth Sullivant posed the question. The-Anh Vu-Le directed the research. OpenAI Codex drafted the proofs, checks and Lean statements.
