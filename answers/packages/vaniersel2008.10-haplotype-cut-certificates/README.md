# A general haplotype lower bound from small cuts

Question [`vaniersel2008.10`](https://github.com/vltanh/phylogenetics-open-questions/blob/f1b72f26a0a0763302ac7caf90e0f060fc6fd719/questions.tsv) asks whether the **LB_sha** haplotype lower bound holds beyond instances whose genotype compatibility graph is a clique. The answer is **yes**: for `n > 0` distinct nontrivial genotypes, at most `ℓ` heterozygous entries per column, and any resolving set of `q` distinct haplotypes,

$$
2n \le (\ell+1)(q-1),\qquad
q\ge \left\lceil\frac{2n}{\ell+1}\right\rceil+1.
$$

The result covers all numbers of rows and columns and places no bound on the heterozygous entries in a row. It applies to Parsimony Haplotyping (PH), and consequently to Minimum Perfect Phylogeny Haplotyping (MPPH).

**Algorithmic consequence.** After discarding unused haplotypes, every feasible resolution uses at most `2n` haplotypes and is within a strict factor `ℓ+1` of optimum. For PH, arbitrary phasing followed by deduplication supplies such a resolution. For MPPH this is a guarantee for an already feasible solution; it is not a new feasibility algorithm.

The source gives a general `ℓ(ℓ+3)/(ℓ+1)` size comparison for arbitrary used feasible PH or MPPH resolutions; the new bound improves that comparison to `ℓ+1`.

**Stronger PH guarantee.** For a solution carrying the standard matching certificate, the verified theorem proves `4q < (3ℓ+4)r` against every competing resolution of size `r`. This gives the strict factor `3ℓ/4+1`, improving the source's `3ℓ/4 + 7/4 − 3/(2(ℓ+1))` guarantee when `ℓ > 1`. The certificate specifies a partition into matched pairs and unmatched rows, a shared selected endpoint for each matched pair, use of every output haplotype, and pairwise incompatibility of unmatched rows. The new executable Lean function `greedy` constructs the output itself. `greedy_correct` proves that it resolves every row and establishes the matching invariants; `greedy_resolution_approximation` proves the strict ratio for that actual output without assuming a certificate. It works on arbitrary finite row and column sets (rows carry an order). Runtime bounds remain outside the Lean proof.

## Why the bound holds

Choose one resolving haplotype pair for each genotype. These pairs form a simple graph: nontriviality excludes loops and distinct genotype rows exclude parallel edges. A site separates haplotypes carrying different alleles, and the number of graph edges crossing that cut is exactly the number of 2s in the corresponding input column. The site cuts have size at most `ℓ` and separate all distinct haplotypes.

Mader's 1973 density theorem already implies the bound from these facts. The paper credits that classical result and supplies an elementary proof suitable for Lean: small cuts span the binary cut space, a basis modulo complements has `q−1` cuts, and at most `q−1` simple graph edges can cross only one basis cut. Every other edge crosses at least two. Double counting gives the bound.

The contribution is the explicit generalization of the haplotyping bound and its verified elementary proof. It is not a new graph density theorem. The literature search found no prior explicit answer to this question, but that is not a claim of exhaustive novelty verification.

The stronger PH comparison uses actual genotype resolutions. If there are `p` matched pairs and `u` unmatched rows, then `n=2p+u`, the output uses at most `3p+2u` haplotypes, and every competing solution uses at least `2u` haplotypes. Combining these facts with the general lower bound gives the stated factor.

## Files and theorem alignment

- [Paper PDF](docs/paper.pdf) and [LaTeX source](docs/paper.tex).
- [Lean definitions](lean/HaplotypeCuts/Defs.lean), [small-cut basis proof](lean/HaplotypeCuts/BasisExistence.lean), [counting proof](lean/HaplotypeCuts/Counting.lean), and [haplotype application](lean/HaplotypeCuts/Main.lean).
- [Matching-certificate theorem](lean/HaplotypeCuts/Matching.lean), [verified executable greedy algorithm](lean/HaplotypeCuts/Greedy.lean), [Lean execution examples](lean/scripts/RunGreedy.lean), and [a constructed matching example](checks/matching_example.json).
- [Palomar Challenge](lean/palomar/HaplotypeCuts/Challenge.lean), [Solution](lean/palomar/HaplotypeCuts/Solution.lean), [comparator configuration](lean/palomar/HaplotypeCuts/comparator.json), and [metadata](lean/palomar/HaplotypeCuts/formalization.yaml).
- [Independent checker](checks/verify.py) and [sharp example](checks/example.json).

| Paper result | Lean declaration |
|---|---|
| Theorem 1: unrestricted LB_sha | `HaplotypeCuts.general_lbsha` |
| Corollary 2: strict `ℓ+1` comparison | `HaplotypeCuts.used_resolution_approximation` |
| Lemma 3: small cuts span | `HaplotypeCuts.smallCutSpan_eq_top` |
| Lemma 4: a basis modulo complements | `HaplotypeCuts.cutCertificate_exists` |
| Theorem 5: individual-capacity certificate | `HaplotypeCuts.cut_basis_density` |
| Theorem 6: strict `3ℓ/4+1` matching comparison | `HaplotypeCuts.matching_resolution_approximation` |
| Theorem 7: executable constructor correctness | `HaplotypeCuts.greedy_correct` |
| Theorem 7: unconditional algorithm guarantee | `HaplotypeCuts.greedy_resolution_approximation` |
| Concrete six-genotype example is optimal | `HaplotypeCuts.example_valid`, `HaplotypeCuts.example_optimal` |
| Nonclique square instance is PH-optimal | `HaplotypeCuts.square_valid`, `HaplotypeCuts.square_incompatible`, `HaplotypeCuts.square_optimal` |

The independent Challenge imports only its own definition modules and Mathlib. `ChallengeDefs.lean` and `ChallengeGreedy.lean` preserve the library's module boundaries so that Lean generates identical auxiliary definitions; the comparator configuration is unchanged and every reachable definition is compared.

The main formal statement contains actual ternary genotype vectors, binary haplotype vectors and resolution equations. Mader's theorem and Gomory–Hu existence are not introduced as axioms: the elementary cut-space argument provides the required basis. The Challenge contains six intentional theorem holes, as required for the reference Palomar layout; the library and Solution contain none. The strict axiom audit checks all **180 library and Solution declarations**, including private and generated declarations, against Lean's standard axioms only.

Lean proves the integral lower bound and both pairwise size comparisons. The paper's ceiling formula and optimum comparison are mathematical consequences; execution-time bounds, existence of an optimizer and the perfect-phylogeny predicate are outside the formalization. The recursive greedy construction, its termination, feasibility, cardinality invariants and approximation guarantee are now formalized. The nonclique square example concerns PH.

## Verification

[CI run 46281454176, haplotype job](https://github.com/vltanh/phylogenetics-open-questions/actions/runs/46281454176/job/141404443291) verifies source commit [7939169](https://github.com/vltanh/phylogenetics-open-questions/commit/7939169b9e22825904d0484f037cbe88f5e157f7). The pinned build, strict audit of **180 library and Solution declarations**, exact statement alignment, independent checks and executable greedy examples all pass. The clean sandboxed Comparator accepts **all six targets**, including constructor correctness and its actual-output approximation guarantee, with successful Lean and NanoDa proof checks. The complete report is in [ci-verification.json](lean/palomar/HaplotypeCuts/ci-verification.json).

## Reproduce

From this directory:

```sh
python3 checks/verify.py
```

From `lean/`:

```sh
lake exe cache get
lake build
lake env lean scripts/Audit.lean
python3 scripts/check_package.py
lake env lean scripts/RunGreedy.lean
export PATH="$(dirname "$(elan which lean)"):${PATH}"
lake comparator --config=palomar/HaplotypeCuts/comparator.json --json
```

The independent checks cover **4,638** distinct resolution graphs on at most four of the eight three-bit haplotypes and **4,638** independently checked greedy matching outputs. They also verify a sharp six-genotype/five-haplotype example, an optimal four-genotype PH instance whose compatibility graph is not a clique, and rejection of two malformed cut certificates and two malformed matching certificates. They do not enter the general Lean proof.

The Python constructor can also be used directly from this directory:

```python
from checks.verify import greedy_matching_resolution, verify_matching_certificate

genotypes = [(0, 2), (1, 2), (2, 0), (2, 1)]
certificate = greedy_matching_resolution(genotypes)
assert verify_matching_certificate(genotypes, certificate)
print(certificate["haplotypes"])
```

It returns the four optimal haplotypes for this PH example. The constructor takes `O(n²m)` allele comparisons for `n` rows and `m` columns; the Lean result verifies its own explicit greedy implementation, while the independent Python implementation emits additional certificate data. The Python code itself is not formalized.

The paper can be built with `pdflatex` twice from `docs/` on a standard TeX installation. The toolchain and Mathlib revision are pinned. The submitted source contains no local cache paths.

## Remaining directions

The improved guarantee applies to distinct nontrivial rows. Formal correctness of the greedy constructor also holds for mixed or repeated rows, but its improved approximation theorem does not cover that broader input class. A sharper mixed-row analysis, approximation hardness or a PTAS classification, and a formal operation-count theorem remain open in this package. The algorithm constructs PH solutions; it does not impose the perfect-phylogeny condition.

## Scope and credits

Rows must be distinct and nontrivial for the stated bound; duplicates can be removed. For mixed trivial/nontrivial inputs the theorem applies to any nonempty set of distinct nontrivial rows. A nonempty haplotype set is explicit in the formal statement; nonempty input guarantees this in the application.

The-Anh Vu-Le directed this work. OpenAI Codex agents developed the proof, Lean formalization, manuscript and checks. No person has reviewed the proof line by line, and the draft has not been submitted to Palomar or a journal. See the metadata for the exact automation and review record.

Apache-2.0, under the repository's [license](../../../LICENSE).
