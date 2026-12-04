# Sampling-domain barriers and certified tropical fitting

A partial answer to [Yoshida, Zhang and Zhang](https://doi.org/10.1007/s11538-018-0493-4).
On the tropical moment curve, an observed-row fit has positive loss whenever
it omits an observed parameter. Three synthetic generators can produce zero
loss. For cyclic observations, the exact distance formula gives a weighted
dynamic program for selecting the best \(k\) observed rows. The manuscript
also constructs a zero-loss triangle covering any finite collection within
one strict four-leaf caterpillar topology. Full-space sampling and mixing
for general inputs remain open.

- [Manuscript](docs/paper.pdf) and [TeX source](docs/paper.tex)
- [Exact fitting and certificate replay](checks/model.py)
- [Lean proof alignment](lean/palomar/CertifiedSampling/formalization.yaml)

Generate and replay the certificate for the twelve-point example.

~~~sh
python3 checks/model.py checks/fixture.json --output certificate.json
python3 checks/model.py certificate.json --verify-certificate
~~~

The minimum loss among observed triples is \(14\). An unrestricted set of
three generators attains zero.

Run Lake in the Lean project with its pinned toolchain.

~~~sh
cd lean
lake build
~~~

All 21 targets apply to the mathematical model, including the exact
projection, the omission bound, the fixed-topology triangle and
optimality of a valid Bellman certificate. The manuscript gives the
arithmetic complexity analysis and graph interpretation.

Research directed by The-Anh Vu-Le and developed with OpenAI ChatGPT agents.
