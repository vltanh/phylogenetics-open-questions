# clifton2023.2 · Minimum universal rooted tree shapes

A rooted full binary tree on unlabelled leaves is **$n$-universal** if its
leaf-induced restrictions cover every rooted binary shape with $n$ leaves.
The minimum host size $u(n)$ is **34 at order 14**. A 36-leaf tree suffices
at order 15. An exact profile algorithm constructs a globally minimum host at
every order. The algorithm keeps one witness for each inclusion-maximal
profile at a given budget. Its worst-case running time remains exponential.

A separate, explicit construction using a threshold-dependent spine gives
$u(n)\leq n^{947/500}$ for every positive $n$. Its integer recurrence
accepts a different threshold at each order and permits substitution of
any verified smaller universal host. The power bound adapts the
heavy-path method of Gawrychowski and coauthors to the leaf-size setting.
[Original Problem 29](https://arxiv.org/abs/2308.06580) · [Minor-universal antecedent](https://doi.org/10.1137/1.9781611975031.166) · [Paper](docs/paper.pdf) · [TeX](docs/paper.tex)

## Proof correspondence

| Manuscript result | Lean declaration |
| --- | --- |
| Literal restriction semantics | `UniversalMinimum.embedding_iff_restriction` |
| Exact profile construction and substitution | `UniversalMinimum.optimalHost_correct`, `frontier_dominates`, `profile_join` |
| Threshold construction and its cost recurrence | `UniversalMinimum.template_universal`, `host_universal`, `host_recurrence` |
| Uniform power bound | `UniversalMinimum.host_power`, `power_bound` |
| The order-14 and order-15 constructions | `UniversalMinimum.order14_host`, `order15_host` |
| The obstruction at order 14 | `UniversalMinimum.Certificate.safe_all`, `UniversalMinimum.Order14Certificate.obstruction` |
| Main finite result | `UniversalMinimum.finite_results` |

The obstruction uses fifteen 14-leaf targets and 48 shapes in their daughter
closure. The checker uses upper profiles through 16 leaves and checks every
branch of the remaining obligations down from budget 33. The [order-14 witness](checks/order14.nwk) and the [order-15 witness](checks/order15.nwk)
have heights 13 and 14, respectively. They are encoded as rooted binary Newick
trees whose leaf names all read `x`.

## Reproduction

From this directory, run the kernel build and axiom check.

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
python3 scripts/sync_challenge.py --check
lake env lake comparator --config=palomar/UniversalMinimum/comparator.json
```

From the project root, the executable can construct a fast explicit host or
perform exact search. The Python checks enumerate all 2,179 order-14 and
4,850 order-15 targets independently.

```sh
python3 checks/construct.py 15
python3 checks/construct.py 10 --exact
python3 checks/construct.py --check
```

The finite certificate can be regenerated using GCC with C++20 support. The
certificate script computes the complete profile recurrence on the fifteen
chosen demands, then extracts the smaller upper and forbidden tables. From
the project root, run the following.

```sh
g++ -O3 -std=c++20 checks/certify.cpp -o /tmp/clifton-certify
sed '/^#/d' checks/demands14.txt | xargs /tmp/clifton-certify 14 33 > /tmp/clifton-profiles14
python3 lean/scripts/make_certificate.py /tmp/clifton-profiles14 /tmp/clifton-regenerated14.lean
cmp /tmp/clifton-regenerated14.lean lean/UniversalMinimum/OrderFourteenCertificate.lean
```

The Palomar comparison covers restriction semantics, the power bound, and
the finite results. The default Lean build and axiom audit verify the exact
optimizer theorem `UniversalMinimum.optimalHost_correct` separately.
[Palomar metadata](lean/palomar/UniversalMinimum/formalization.yaml)
