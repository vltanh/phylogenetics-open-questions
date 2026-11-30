# The bipartition-cover bottleneck

**Result status: Claimed.** This draft answers the original request for tighter cover bounds and identifies an exponential candidate-space bottleneck. The optimal constants within the joint exponential rate remain open. Lean verification status is separately **source-reviewed, uncompiled**.

Question **shekhar2018.2** asks for sharper guarantees that every species-tree split appears in at least one sampled gene tree. This draft establishes the sharp worst-case taxon scale when internal branch lengths may be arbitrarily small and positive:

\[
K_n(\delta)=\Theta\!\left(2^n\sqrt n\,\log(n/\delta)\right),\qquad 0<\delta<1/2.
\]

Here `K_n(δ)` is the number of independent, exact MSC gene-tree topologies sufficient **uniformly over all positive-length binary species trees**. The bound controls bipartition cover, which makes the true tree available to a gene-split-constrained search space. It does not itself guarantee the output of every ASTRAL heuristic.

## Explicit results

For `m=floor(n/2)` and `C=C(2m,m)`, set

- `rho(2m)=4/((m+2)C)`;
- `rho(2m+1)=2/((m+2)C)`.

After `k` independent genes, cover fails with probability at most `(n-3)(1-rho(n))^k`, so `ceil(log((n-3)/δ)/rho(n))` genes suffice. This cap remains finite as the shortest branch tends to zero at fixed `n`.

Conversely, for `n=2m`, `m≥4096`, a near-star caterpillar gives the lower bound

`K_(2m)(δ) ≥ m C(2m,m) [log(m)+log(1/δ)] / 512`.

The construction has finite, strictly positive internal branches. Adding a species transfers the lower bound to odd sizes by MSC sampling consistency.

The upper bound applies the established monophyly comparison of Mehta–Bryant–Rosenberg (2016). The new lower argument bounds collisions of exchangeable compatible splits and applies an exact second-moment calculation to a square-root-sized central window of caterpillar splits. Published clade/split formulas and the standard MSC waiting laws are credited model inputs.

## Positive minimum branch lengths

The strengthened draft also establishes the actual worst-case order

`K_(n,f)(δ) = Θ_f(log(n/δ))`

for every fixed minimum rooted internal population-edge length `f>0`. This matches the taxon order of the published sufficient bounds. The lower proof constructs `M=floor(n/3)` disjoint protected triples. At each locus a local wrong merger, with probability `q_h=(2/3) exp(-f) (1-exp(-3h))`, permanently excludes a required species cherry split. These local events are independent across triples and loci, giving cover failure at least `1-(1-q_h^k)^M`.

If `f` instead bounds lengths after suppressing the root, the same lower constructions apply. The absorption floor in the upper bound uses `s(f/2)` because the two rooted edges merged at the suppressed root can share the length. The fixed-`f` taxon order is unchanged.

Choosing the finite stem length `h=max(f,log(2)/3)` yields

`K_(n,f)(δ) ≥ log(M/[-log(1-δ)]) / (f+log(3))`.

The existing short-branch coupling now also gives explicit prescribed-length bounds. For even `n=2m`, `m≥4096`, let `L=floor(sqrt(m)/4)+1`, `H=(n-2)C(n,2)` and `u=16/[m C(2m,m)]`. Then, for `δ<1/2`,

`K_(2m,f)(δ) > min{m C(2m,m) log(L)/64, 1/(6 H f)}`,

and when `u/2+H f≤1/2`,

`K_(2m,f)(δ) ≥ log(1/δ)/(u+2 H f)`.

These interpolation bounds are strengthened by the joint classification below.

## Joint taxon/branch-length scale

For every `n≥128`, `0<f≤1/1024`, and `0<δ<1/2`, let `x=min(n,1/f)`. The strengthened result is

`(1/8) exp(x/512) log(n/δ) ≤ K_(n,f)(δ) ≤ 3 exp(40x) log(n/δ)`.

Thus the actual cover complexity is `exp(Θ(min(n,1/f))) log(n/δ)`, with universal constants in the exponent. This settles the exponential scale, not its optimal constants or prefactors.

The new lower construction packs protected blocks with two balanced halves of `m` taxa. The total finite-population merger intensity is at most `2fm²`; a Poisson-moment bound leaves many lineages with exponentially high probability. The designated half then has exponentially small rooted monophyly probability. A first premature mixed clade permanently excludes its required species split. The blocks are independent, while complete split indicators need not be. A finite stem and explicit outside taxon make the obstruction realizable on ordinary finite binary species trees.

Along `n=4m`, `f=1/(32m)`, with dyadic `m→∞`, cover requires `exp(Ω(m))` loci at fixed confidence, whereas the established unrestricted ASTRAL* bound is `O(m² log m)`. This demonstrates an exponential bottleneck for searches restricted to observed gene-tree splits. Expanded candidate sets are outside that comparison.

The upper absorption scale is credited to prior coalescent analysis; the paper supplies a simple nonsharp constant. The independent balanced-block **lower** bound and its joint implication are the new result.

## Deliverables

- `docs/paper.tex`, `docs/paper.pdf`: manuscript, complete mathematical arguments, and correspondence table.
- `lean/BipartitionCover/`: proof-script drafts for finite weighted laws, the actual iid missing-target experiment, arithmetic, split collisions, and coupling bounds.
- `lean/palomar/BipartitionCover/`: independent Challenge and Solution, 54 exactly synchronized targets, Comparator configuration and v0.4 metadata.
- `bound.py`: conservative sample-cap calculator with exact rational probabilities and outward decimal rounding.
- `checks/verify.py`: independent exact tree enumeration and arithmetic checks.
- `checks/blocker_checks.py`: exact independent-bit arrays, local event laws, and wrong-pair exclusions on literal genealogies.
- `checks/joint_scale_checks.py`: exact finite MSC transition/moment checks, mixed-clade exclusions, and scalar cross-checks.
- `checks/audit.py`: source/interface audit; it does not run Lean.
- `RESEARCH.md`, `VERIFICATION.md`, `SUBMISSION.md`: source history, checked scope, and handoff.

```sh
python3 bound.py 10 --delta 1/20
python3 checks/verify.py
python3 checks/blocker_checks.py
python3 checks/joint_scale_checks.py
python3 checks/audit.py
python3 lean/scripts/sync_challenge_defs.py --check
```

For ten taxa and failure tolerance `1/20`, the floor is `1/441`, and the conservative cap is **2,180 loci**. This example illustrates the uniform cap; topology-specific or positive-minimum-length bounds can be smaller.

## Verification boundary

The mathematical proof and Lean sources have AI source review. **Lean compilation, elaboration, kernel verification, runtime axiom audits, Comparator and NanoDa were not run.** The library and Solution have no admitted proofs or added axioms; intentional holes occur only in the Challenge. A complete proof script is not a kernel-verified proof until replay succeeds.

Formal targets prove the same finite probability and combinatorial statements used in the paper. Standard Kingman/MSC formulas, the previously published species-clade comparison, continuous-time realization, sampling consistency, and the central-binomial asymptotic are explicitly cited inputs. No human review, source-author endorsement, Palomar submission, or acceptance is claimed.

The original tighter-bounds question is marked **Claimed**. The branch-uniform and fixed-positive-length taxon orders, the joint exponential scale, and an exponential separation from unrestricted quartet optimization are established by the draft arguments. Optimal exponential constants, exact multiplicative prefactors, gene-tree estimation error, and expanded candidate spaces remain outside the claim. The new finite-law tail proof explicitly receives the Poisson moment bound; continuous uniformization, MSC realization, and waiting-time identification remain disclosed analytical bridges.

## Credits and license

The-Anh Vu-Le directed the project. OpenAI ChatGPT agents developed the mathematical argument, proof scripts, checks, and manuscript and performed internal review. Apache-2.0, following the repository license.
