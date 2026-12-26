# Exact integration of a single MAP cone

A normalized latent Bernoulli model realizes any finite poset order region as the event that one designated explanation attains the maximum joint score. Each rival changes one observation slot. With an exchangeable prior and almost surely distinct parameter coordinates, the event has mass equal to the number of linear extensions divided by the factorial of the number of coordinates.

Exact integration is therefore #P-hard in this model family, including graph-incidence orders. For a chain of length (n), the mass is (1/n!). Soft posterior integration, fixed-dimensional integration and fixed-state alignment models remain open.

[Manuscript](docs/paper.pdf) · [LaTeX source](docs/paper.tex) · [Palomar metadata](lean/palomar/CertifiedIntegration/formalization.yaml) · [Standalone archive](submission.zip)

Run `python3 checks/count.py 3 --before 0 1 --before 1 2` to obtain one linear extension and exact mass `1/6`. The subset dynamic program takes exponential time in the number of coordinates.

Lean verifies all 21 targets through the exact measure theorem, using explicit hypotheses on the rank distribution. Build with `cd lean && lake build`.

The-Anh Vu-Le directed the research. OpenAI ChatGPT contributed the mathematical argument and original Lean formalization. OpenAI Codex reviewed the mathematics and completed the Lean proofs. [Apache-2.0](LICENSE)
