# Pseudoknot-aware probabilities for Four-way Consistency

The Katoh–Toh score accepts marginal base-pair probabilities from a pseudoknot ensemble. The [manuscript](docs/paper.pdf) derives an exact bounded-span matching algorithm and supplies its marginals to Q-INS-i. The exponential dependence is on maximum allowed pair span. Pairs in the model may cross and have independent edge factors, subject to matching constraints. Externally computed thermodynamic probabilities can use the same adapter.

Dirks and Pierce compute full probabilities by adding the nested and gap-spanning contributions in their restricted thermodynamic class. LaRA 2 can supply pseudoknot-aware **pair alignments** to MAFFT, and its workflow uses ordinary McCaskill probabilities for Four-way Consistency. IPknot may decode crossing structures from a pseudoknot-free model or use a pseudoknot-aware probability model such as Dirks–Pierce.  [Katoh and Toh, pp. 4 and 11](https://doi.org/10.1186/1471-2105-9-212), [Dirks and Pierce, p. 1298 and Figure 5](https://doi.org/10.1002/jcc.20057), [LaRA 2, Implementation](https://doi.org/10.1186/s12859-021-04532-7), [IPknot, §§2.2 and 3.1](https://doi.org/10.1093/bioinformatics/btr215)

## Reproduce

The Python code uses the standard library. The native adapter targets the official MAFFT 7.525 distribution with extensions. Verify the archive `mafft-7.525-with-extensions-src.tgz` against SHA-256 `2876f4adc1a2de4ed206bc40896763bf208bf1a02bda52f8bfdd91cf52d73e4a`. After extracting it, build from its top-level directory with an absolute private installation path as `prefix`. [MAFFT source release](https://mafft.cbrc.jp/alignment/software/source.html)

```sh
make -C core CFLAGS='-O3 -std=gnu99' PREFIX="$prefix" install
make -C extensions PREFIX="$prefix" install
```

Run from this answer directory. Supply an existing scratch directory. The first command uses the built-in illustrative pair weights and minimum separation 4. Use `--span` to set the maximum span.

```sh
python code/mafft_marginals.py "$prefix" input.fa --scratch "$scratch" --span 8 > alignment.fa
python checks/verify.py
python checks/verify_independent.py
python checks/verify.py --mafft-prefix "$prefix" --scratch "$scratch"
```

Use `--probabilities path.json` to supply external tables in place of the built-in model. The JSON object maps each normalized sequence to a list of zero-based `[i, j, probability]` triples with `i < j`, for example `{"GAGNNNNCUC": [[0, 7, "3/4"], [2, 8, "3/4"]]}`. Each input sequence is uppercased and T is mapped to U. Coordinates are ungapped, and duplicate sequence rows use the same table. Omitted pairs have zero probability. The adapter checks pair bounds, uniqueness, and per-position probability mass. Supply marginals computed from the chosen ensemble. The stock 0.01 cutoff and floating-point evaluation apply when MAFFT loads the supplied marginals.

The native check distinguishes two ensembles with identical pair support on synthetic rows. The two possible crossing edges in each row have weight \(3\), producing marginals \(3/4\) when crossings are allowed and \(3/7\) conditional on no crossing. The two tables changed the resulting alignment under fixed pipeline options. The native check also uses directly calculated probabilities. It establishes an effect on the output alignment under fixed scorer settings.

## Formalization

Run `lake build` and `lake env lean scripts/Audit.lean` from `lean/` with the pinned Lean and Mathlib versions. The [Comparator configuration](lean/palomar/PseudoknotMarginals/comparator.json) lists the registered declarations. Lean proves positivity, conservation between forward and backward layers, endpoint totals for a crossing fixture, marginal invariance and the co-occurrence ambiguity. The arbitrary-ensemble matching-to-path bijection and the complexity analysis are manuscript proofs. The Lean model retains the general exactness proposition `PseudoknotMarginals.frontierExactStatement`.

Verify the [source archive](submission.zip) with `sha256sum -c SHA256SUMS` and rebuild it with `python -B checks/package.py`.
