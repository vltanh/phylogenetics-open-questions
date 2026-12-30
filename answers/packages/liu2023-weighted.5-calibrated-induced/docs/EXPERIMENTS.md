# Weighted induced length under incomplete coverage

[benchmark.py](../checks/benchmark.py) generates independent quartet masks, coalescent histories and Jukes-Cantor sites using the parameter choices in [Section 5](paper.pdf). Exponential waiting times have rate equal to the number of lineage pairs in the population. A uniform pair coalesces. The root has uniform DNA states. Lengths use 0.03 substitutions per coalescent unit. The simulation checks its vectorized pattern counts against the reference implementation on every locus. A single uniformly chosen tie outcome goes to every method.

Run the benchmark from the package root with Python 3.14 and the pinned [dependencies](../checks/requirements.txt). Use the x86-64 Linux executable from the [wASTRID release](https://github.com/RuneBlaze/internode/releases/tag/v0.0.7-snapshot) to reproduce the software columns. Its SHA-256 is `75ef11cdeced73fdd9b91771311edcc1d7e11e05247f344573f9522d5aa06051`. The program checks that digest. The output path must be unused.

```sh
python3 -m pip install -r checks/requirements.txt
PYTHONHASHSEED=0 OPENBLAS_NUM_THREADS=1 RAYON_NUM_THREADS=1 OMP_NUM_THREADS=1 python3 -B checks/benchmark.py --binary /path/to/wastrid --output reproduction.csv
cmp reproduction.csv checks/results.csv
```

Omit the binary option to run only the exact objectives. The [records](../checks/results.csv) contain the simulation seed and a correct-recovery indicator per method. The random generator is NumPy's default generator. The same simulated loci determine every indicator within a row.

| Column | Criterion |
| :--- | :--- |
| `weighted`, `ind_blend`, `unit` | Exact induced minimization with mixing weights 1, 1/32 and 0 |
| `pooled`, `pool_blend` | Exact pooled BME with mixing weights 1 and 1/32 |
| `wastrid`, `wastrid_blend` | Default support mode with the same marks as the corresponding pooled criterion |

Gene trees are unrooted quartets supplied as Newick, with marks in the unit interval. A mark is printed with twelve decimal places. The pooled matrix averages marked internal separation over loci containing each pair. Adding equal terminal lengths changes every score by the same constant. For the exact objectives a success requires the truth to beat every competitor by a positive margin (numerical tolerance `1e-8` on the scaled objective). The wASTRID outcome is judged by the returned splits. The panel is constructed to stress pair averaging. The uniform control uses the same species histories and samples quartet masks uniformly. These experiments measure the sensitivity of the scoring rule to the mask distribution on a small tree.
