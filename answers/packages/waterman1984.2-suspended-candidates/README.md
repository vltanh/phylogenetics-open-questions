# Waterman's suspended-candidate scan has cubic worst-case cost

**Claimed · waterman1984.2 · verified artifact.** An explicit four-letter alignment family forces cubic current-column probe work for the scheduled scan described by [Waterman (1984), p. 336](https://doi.org/10.1016/S0022-5193(84)80037-5). This persists after suspension, permanent pruning and constant-time crossover arithmetic. The eager variant also requires cubic work. Both strict and weak wake conventions are covered.

All **nine original Lean targets are proved**. The full pinned build, nine target axiom audits, an enforcing **414-declaration** library audit, and both NanoDa and Lean's default kernel pass. Every original target, definition and program is preserved; the only statement/model text repairs quote a reserved identifier and separate comparison tokens. The proofs follow the manuscript's path-potential and concrete scheduler arguments. [Audit and scope](docs/AUDIT.md) · [machine receipt](checks/kernel-verification.json)

For inputs of length `16m`, the formal program makes exactly `(m+1)²(2m)` lazy probes in the specified rectangle and exactly `(m+1)(2m)(2m−1)/2` early eager probes. These exact counts imply the original lower bounds. The alphabet and substitution metric are fixed. The admissible strictly concave gap function varies with input length; a single gap law fixed across all lengths remains a separate question.

Altschul's [1987 thesis, pp. 43–46](https://hdl.handle.net/1721.1/102708), already proves cubic historical-set growth and suggests cubic behavior for the suspended variant. Its latter discussion uses apparent growth and crossover-solving counts. [Miller–Myers (1988)](https://doi.org/10.1016/S0092-8240(88)80016-8) reports empirical cubic behavior and develops faster candidate-list algorithms. This package gives a fully specified family and certified actual probe counts for the explicit schedules. It makes no publication-priority claim; no complete literature proof for these exact schedules was verified.

The [paper](docs/paper.pdf) gives the construction, metric completion, gap extension and asymptotic interpretation. [Editable source](docs/paper.tex) · [proof-route check](docs/paper_routes.tsv) · [credits](docs/CREDITS.md)

To reproduce the exact checks and portable source audit:

```sh
python3 checks/verify.py
python3 -m pip install -r checks/requirements.txt
python3 checks/source_audit.py
cd lean
lake build
lake env lean scripts/Audit.lean
python3 ../checks/route_check.py check ../docs/paper_routes.tsv
lake env lake comparator --config=palomar/WatermanScan/comparator.json
```

Lean is pinned to `v4.37.0-rc1`, with Mathlib `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`, exactly as in the original artifact. The nine independent Challenge placeholders are intentional; Solution uses none. The source archive is deterministic: `python3 checks/package.py --check` verifies every member and byte.
