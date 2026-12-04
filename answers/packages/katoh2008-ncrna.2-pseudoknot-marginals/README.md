# Pseudoknot-aware probabilities for Four-way Consistency

The Katoh–Toh score accepts marginal base-pair probabilities from a pseudoknot ensemble. The [manuscript](docs/paper.pdf) derives an exact bounded-span matching algorithm and supplies its marginals to Q-INS-i. The exponential dependence is on maximum allowed pair span. Pairs in the model may cross and have independent edge factors, subject to matching constraints. Externally computed thermodynamic probabilities can use the same adapter.

Dirks and Pierce compute full probabilities by adding the nested and gap-spanning contributions in their restricted thermodynamic class. LaRA 2 can supply pseudoknot-aware **pair alignments** to MAFFT, and its workflow uses ordinary McCaskill probabilities for Four-way Consistency. IPknot may decode crossing structures from a pseudoknot-free model or use a pseudoknot-aware probability model such as Dirks–Pierce. These are separate operations. [Katoh and Toh, pp. 4 and 11](https://doi.org/10.1186/1471-2105-9-212), [Dirks and Pierce, p. 1298 and Figure 5](https://doi.org/10.1002/jcc.20057), [LaRA 2, Implementation](https://doi.org/10.1186/s12859-021-04532-7), [IPknot, §2.2](https://doi.org/10.1093/bioinformatics/btr215)

## Reproduce

The Python code uses the standard library. The native adapter targets the official MAFFT 7.525 distribution with extensions. Verify the archive \`mafft-7.525-with-extensions-src.tgz\` against SHA-256 \`2876f4adc1a2de4ed206bc40896763bf208bf1a02bda52f8bfdd91cf52d73e4a\`. After extracting it, build from its top-level directory with an absolute private installation path as \`prefix\`. [MAFFT source release](https://mafft.cbrc.jp/alignment/software/source.html)

\`\`\`sh
make -C core CFLAGS='-O3 -std=gnu99' PREFIX="$prefix" install
make -C extensions PREFIX="$prefix" install
\`\`\`

Run from this answer directory. Supply an existing scratch directory. The first command uses the built-in illustrative pair weights and minimum separation 4. Use \`--span\` to set the maximum span.

\`\`\`sh
python code/mafft_marginals.py "$prefix" input.fa --scratch "$scratch" --span 8 > alignment.fa
python checks/verify.py
python checks/verify.py --mafft-prefix "$prefix" --scratch "$scratch"
\`\`\`

Use \`--probabilities path.json\` to supply external tables in place of the built-in model. The JSON object maps each normalized sequence to a list of zero-based \`[i, j, probability]\` triples with \(i<j\), for example \`{"GAGNNNNCUC": [[0, 7, "3/4"], [2, 8, "3/4"]]}\`. Each input sequence is uppercased and T is mapped to U. Coordinates are ungapped, and duplicate sequence rows use the same table. Omitted pairs have zero probability. The adapter checks pair bounds, uniqueness, and per-position probability mass. The user supplies the probability model. The stock 0.01 cutoff and floating-point evaluation apply when MAFFT loads the supplied marginals.

The native check distinguishes two ensembles with identical pair support on four synthetic rows. The two possible crossing edges in each row have weight \(3\), producing marginals \(3/4\) when crossings are allowed and \(3/7\) conditional on no crossing. The two tables changed the resulting alignment under fixed pipeline options. A third end-to-end test uses directly calculated probabilities. The check evaluates implementation behavior rather than biological accuracy.

## Formalization

The draft Lean project pins Lean 4.37.0-rc1 and Mathlib revision \`31ce06eaadf4a200c0e1407c5f10953cf606b8f8\`. The source includes the exact recurrence, ensemble sums, marginal score and ambiguity example. Solution contains two proof placeholders for the recurrence bijection and the finite ambiguity calculation. Complexity accounting and native execution are documented and tested outside Lean. Lean and Comparator were deferred. [Palomar source archive](submission.zip)
