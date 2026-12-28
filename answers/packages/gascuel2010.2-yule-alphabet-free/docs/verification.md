# Verification record

- Finite deterministic set implications: exactly 29,684 tested triples `(alphabet, root state, ordered pair of nonempty Fitch sets)` on alphabets 2 through 6.
- Exact rational barrier identities: 101 values in the interval `0<=b<=1/6`; identity `rho=b/3-b²` and two stationary boundary equations, plus sharp parabola certificate `1/36-rho=(b-1/6)²`.
- Numerical diagnostics (not proofs): full subset-distribution ODE integrated for 2, 3 and 4 states at `lambda/mu=36`; normalized simplex-preserving extension used to prevent floating-point mass drift. Maximum wrong-exclusion approximately 0.02865 (binary), 0.02827 (three), 0.02812 (four), below theorem bound 1/18. Maximum non-singleton failure approximately 0.08420, 0.08249, 0.08184, below theorem bound 1/6.
- Mathematical proof: pointwise set inclusion, finite-state branching first-step Kolmogorov equation, two-variable differential subsolution and cooperative-system rectangular supersolution. Literature/prior-work scope checked.
- Lean: 10 exact synchronized declaration headers; static admission and new-axiom scan excludes intentional Challenge target holes. The pinned build and all 10 Solution axiom checks passed. Comparator and NanoDa remain pending. The manuscript contains the probabilistic and differential arguments.
- PDF: three pages, all pages rendered and visually checked.

Reported numerical checks cannot establish an all-time theorem by sampling. The proof is symbolic and the missing Lean bridge is explicit in COVERAGE.md.
