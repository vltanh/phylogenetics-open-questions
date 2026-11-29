# A general haplotype lower bound from small cuts

Question [`vaniersel2008.10`](../questions.tsv) asks whether the **LB_sha** haplotype lower bound holds beyond instances whose genotype compatibility graph is a clique. The answer is **yes**: for `n > 0` distinct nontrivial genotypes, at most `ℓ` heterozygous entries per column, and any resolving set of `q` distinct haplotypes,

\[
2n \le (\ell+1)(q-1),\qquad
q\ge \left\lceil\frac{2n}{\ell+1}\right\rceil+1.
\]

The result covers all numbers of rows and columns and places no bound on the heterozygous entries in a row. It applies to Parsimony Haplotyping (PH), and consequently to Minimum Perfect Phylogeny Haplotyping (MPPH).

**Algorithmic consequence.** After discarding unused haplotypes, every feasible resolution uses at most `2n` haplotypes and is within a strict factor `ℓ+1` of optimum. For PH, arbitrary phasing followed by deduplication supplies such a resolution. For MPPH this is a guarantee for an already feasible solution; it is not a new feasibility algorithm.

The source gives a general `ℓ(ℓ+3)/(ℓ+1)` size comparison for arbitrary used feasible PH or MPPH resolutions; the new bound improves that comparison to `ℓ+1`. Its specialized PH algorithm has the stronger ratio `3ℓ/4 + 7/4 − 3/(2(ℓ+1))`. Our PH statement quantifies arbitrary phasing and does not improve that specialized algorithm.

## Why the bound holds

Choose one resolving haplotype pair for each genotype. These pairs form a simple graph: nontriviality excludes loops and distinct genotype rows exclude parallel edges. A site separates haplotypes carrying different alleles, and the number of graph edges crossing that cut is exactly the number of 2s in the corresponding input column. The site cuts have size at most `ℓ` and separate all distinct haplotypes.

Mader's 1973 density theorem already implies the bound from these facts. The paper credits that classical result and supplies an elementary proof suitable for Lean: small cuts span the binary cut space, a basis modulo complements has `q−1` cuts, and at most `q−1` simple graph edges can cross only one basis cut. Every other edge crosses at least two. Double counting gives the bound.

The contribution is the explicit generalization of the haplotyping bound and its verified elementary proof. It is not a new graph density theorem. The literature search found no prior explicit answer to this question, but that is not a claim of exhaustive novelty verification.

## Files and theorem alignment

- [Paper PDF](docs/paper.pdf) and [LaTeX source](docs/paper.tex).
- [Lean definitions](lean/HaplotypeCuts/Defs.lean), [small-cut basis proof](lean/HaplotypeCuts/BasisExistence.lean), [counting proof](lean/HaplotypeCuts/Counting.lean), and [haplotype application](lean/HaplotypeCuts/Main.lean).
- [Palomar Challenge](lean/palomar/HaplotypeCuts/Challenge.lean), [Solution](lean/palomar/HaplotypeCuts/Solution.lean), [comparator configuration](lean/palomar/HaplotypeCuts/comparator.json), and [metadata](lean/palomar/HaplotypeCuts/formalization.yaml).
- [Independent checker](checks/verify.py) and [sharp example](checks/example.json).

| Paper result | Lean declaration |
|---|---|
| Theorem 1: unrestricted LB_sha | `HaplotypeCuts.general_lbsha` |
| Corollary 2: strict `ℓ+1` comparison | `HaplotypeCuts.used_resolution_approximation` |
| Lemma 3: small cuts span | `HaplotypeCuts.smallCutSpan_eq_top` |
| Lemma 4: a basis modulo complements | `HaplotypeCuts.cutCertificate_exists` |
| Theorem 5: individual-capacity certificate | `HaplotypeCuts.cut_basis_density` |
| Concrete six-genotype example is optimal | `HaplotypeCuts.example_valid`, `HaplotypeCuts.example_optimal` |
| Nonclique square instance is PH-optimal | `HaplotypeCuts.square_valid`, `HaplotypeCuts.square_incompatible`, `HaplotypeCuts.square_optimal` |

The main formal statement contains actual ternary genotype vectors, binary haplotype vectors and resolution equations. Mader's theorem and Gomory–Hu existence are not introduced as axioms: the elementary cut-space argument provides the required basis. The Challenge contains three intentional theorem holes, as required for the reference Palomar layout; the library and Solution contain none. The axiom audit checks the public conclusions against Lean's standard axioms only.

Lean proves the integral lower bound and the pairwise size comparison. The paper's ceiling formula and optimum comparison are mathematical consequences; execution-time bounds, existence of an optimizer and the perfect-phylogeny predicate are outside the formalization. The nonclique square example concerns PH.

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
```

The independent checks cover **4,638** distinct resolution graphs on at most four of the eight three-bit haplotypes, a sharp six-genotype/five-haplotype example, an optimal four-genotype instance whose compatibility graph is not a clique, and rejection of two malformed certificates. They do not enter the general Lean proof.

The paper can be built with `pdflatex` twice from `docs/` on a standard TeX installation. The toolchain and Mathlib revision are pinned. The submitted source contains no local cache paths.

## Scope and credits

Rows must be distinct and nontrivial for the stated bound; duplicates can be removed. For mixed trivial/nontrivial inputs the theorem applies to any nonempty set of distinct nontrivial rows. A nonempty haplotype set is explicit in the formal statement; nonempty input guarantees this in the application.

The-Anh Vu-Le directed this work. OpenAI Codex agents developed the proof, Lean formalization, manuscript and checks. No person has reviewed the proof line by line, and the draft has not been submitted to Palomar or a journal. See the metadata for the exact automation and review record.

Apache-2.0, under the repository's [license](../LICENSE).
