# Exact leaf-depth moments under biased speciation

A one-step update for products of depth profiles gives joint moments of the Sackin and $B_2$ indices and the expected variance of leaf depths. For fixed moment order, it uses polynomially many arithmetic operations. The first $\lfloor(n-2)/2\rfloor$ moments of $X(1-X)$ determine the unoriented $n$-leaf shape law, and explicit rational laws show the cutoff is sharp. A fair-walk argument also gives the growth of the mean $B_2$ for every fixed split law.

The [paper](docs/paper.pdf) gives the derivations. Run `python -B checks/verify.py` for the exact computations and reference comparisons. Lean proves the weighted leaf-profile increment, the symmetric daughter recurrence, and the joint one-step identity for finite split laws. The manuscript gives general moment evaluation, the sharp symmetric moment cutoff, and fair-walk asymptotics.
