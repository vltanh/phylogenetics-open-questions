# Worst-case triplet consistency at levels three and higher

For the maximum guaranteed fraction $\tau_k$ of any input set of rooted triplets, the deficit $1-\tau_k$ has sharp order $1/k$. A two-path construction and exact finite optimization give $121/183\leq\tau_3\leq497/660$. For every fixed level, a finite optimization over generator-side masses gives an algebraic characterization. The leading asymptotic constant remains open. [Paper](docs/paper.pdf) · [TeX](docs/paper.tex) · [Journal problem, §5 item 3](https://doi.org/10.1109/TCBB.2009.22)

The denominator is the size of the input triplet set. Different triplets may use different switchings. Byrka et al. transfer a topology's full-input fraction to arbitrary inputs by relabelling. The finite generator recurrence is the counting identity from [the companion manuscript on full-triplet optimization](https://github.com/vltanh/phylogenetics-open-questions/pull/51). [Relabelling theorem](https://doi.org/10.1016/j.jda.2009.01.004) · [Full-set threshold](https://doi.org/10.1142/S0219720009004308)

## Formal scope

Lean checks the edge-side partition inequality, the rail fractions, the pair-peeling sum, the degree-side count from degree balance, the uniform-substitution recurrence and the finite-bracket width. It also checks the passage from the graph score to the worst-case guarantee, and the deficit order and level-three interval under their stated construction and score hypotheses. The graph restrictions, the two-path construction, generator completeness, global finite maximization, the limiting ratio and algebraicity are established in the manuscript and the accompanying exact calculations. [Proof source](lean/TripletGuarantees/Results.lean) · [Comparator targets](lean/palomar/TripletGuarantees/comparator.json)

Run `lake build`, `lake env lean scripts/Audit.lean` and `python scripts/sync_challenge_defs.py --check` from `lean/`. The Challenge contains placeholders for the statements checked against Solution.

## Reproduce the exact finite calculations

Use Python 3.10 or newer and a C++17 compiler. Run in a scratch directory with `package` pointing at this package's absolute path.

```sh
python "$package/checks/generators.py" 3 > coefficients.txt
c++ -O3 -std=c++17 -Wall -Wextra -pedantic "$package/checks/extremal.cpp" -o extremal
./extremal 3 12 recipe.txt < coefficients.txt > level3.csv
diff "$package/checks/level3.csv" level3.csv
python "$package/checks/check_recipe.py" 3 12 level3.csv recipe.txt
python "$package/checks/verify.py"
python "$package/checks/verify_coefficients.py"
```

The optimizer enumerates rooted binary generator multigraphs and uses exact integer arithmetic. The traceback specifies a canonical generator and the ordered sizes of its hanging networks. The coefficient check builds the marked-leaf decorations independently and computes their clades in each switching. The recipe check evaluates the resulting extremal topologies directly.
