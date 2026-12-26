# Odd-cycle facets and exact separation for sparse alignment traces

[`reinert1997.1`](https://github.com/vltanh/phylogenetics-open-questions/blob/main/questions/reinert1997.1.json) asks whether separating more classes of facet-defining inequalities can improve maximum-weight trace bounds. The draft gives a sparse construction with sequences of length at most two. Its marked conflict graph can be arbitrary. Each odd cycle gives a facet of the full trace polytope, even when the conflict graph contains a chord of that cycle. The parity-cover separator runs in polynomial time and closes a half-unit gap per odd ring in the original relaxation. The analogous clique-facet separation is NP-complete. [Reinert et al., §§3–5](https://doi.org/10.1145/267521.267845)

The exact algorithm uses marked conflicts. Its cuts remain valid when that construction is present as a sub-instance. Finding such sub-instances efficiently in arbitrary alignment inputs and measuring an end-to-end speedup remain open. The journal follow-up already used exact mixed-cycle and pairwise clique routines for block traces and a heuristic odd-cycle routine for a separate RNA structure-alignment polytope. [Kececioglu et al., §§3–5](https://doi.org/10.1016/S0166-218X(00)00194-3)

- [Draft PDF](docs/paper.pdf) and [TeX source](docs/paper.tex).
- [Exact separator and checker](checks/verify.py) and [recorded results](checks/results.json). Run `python checks/verify.py` from this package. Run `python checks/verify.py checks/ring-five.json` to obtain the explicit cut for the five-ring point. On an input edge `[u,v]` with `u<v`, supply its four `y` coordinates in the order tail and head of (u	o v), then tail and head of (v	o u).
- [Lean definitions](lean/TraceParity/Defs.lean) and [ten draft statements](lean/TraceParity/Main.lean) with ten explicit unfinished proofs. Lean and Comparator compilation were deferred.
- [Standalone Palomar source](palomar-source.zip) and [SHA-256](palomar-source.zip.sha256). The package pins Lean v4.37.0-rc1 and Mathlib `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`.

The-Anh Vu-Le directed the work. OpenAI Codex designed the trace construction, proved the facet and separator results, prepared the checks and drafted the formalization. Reinert and colleagues are credited for the trace polytope. Gerards and Schrijver are credited for the underlying parity shortest-path separation.
