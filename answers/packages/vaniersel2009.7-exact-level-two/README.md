# The exact level-two guarantee for rooted triplet consistency

The sharp universal fraction of rooted triplets displayable by a binary level-at-most-two phylogenetic network is approximately $0.610426439486259$. The [paper](docs/paper.pdf) identifies it as the unique root in $(0.61042643,0.61042645)$ of
$59049z^6-5095710z^5+110524257z^4+207716616z^3-212930640z^2-6938112z+21413824$.
The guarantee applies to the entire supplied triplet set, including nondense inputs, and uses the original convention of at least three outgoing arcs from each nontrivial block. [Original question](https://doi.org/10.1109/TCBB.2009.22)

The maximizing module places individual leaves on edge sides of L2a in proportions approximately $0.387437$, $0.066551$, and $0.260269$, with $0.285744$ at its recursive sink. Byrka et al. use that generator for their $0.61$ guarantee and give the relabelling algorithm for arbitrary input. [Published lower bound](https://doi.org/10.1016/j.jda.2009.01.004) · [Finite optimizer](https://github.com/vltanh/phylogenetics-open-questions/pull/51) · [General levels](https://github.com/vltanh/phylogenetics-open-questions/pull/641)

The Lean proofs cover critical-parameter and sextic root isolation, the maximizing allocation between the two sides at fixed normalized mass and sink weight, convex side bounds, the Bernstein coefficient test, and conditional steps from a generator certificate to the exact constant and from a positive guarantee to finite attainment. The manuscript and exact executables establish the network-to-generator reduction, the full two-variable optimization and resultant, and the generator-specific Pólya and simplicial certificates.

## Checks

Run these commands in a scratch directory with `package` set to the absolute path of this package. The algebra check uses SymPy.

```sh
python "$package/checks/check_tables.py"
python "$package/checks/coefficients.py" > coefficients.txt
c++ -O3 -std=c++17 -Wall -Wextra -pedantic "$package/checks/polya.cpp" -o polya
./polya < coefficients.txt
python "$package/checks/replay.py"
python "$package/checks/algebra.py"
```

The switching check compares the generator tables against direct enumeration. The Pólya and subdivision replays verify the generator inequalities using exact integers. The algebra check verifies the resultant and Sturm isolations. [Coefficient tables](checks/coefficients.json) · [Subdivision certificate](checks/subdivision.txt.gz)

From `lean/`, run `lake build`, `lake env lean scripts/Audit.lean`, and `python scripts/sync_challenge_defs.py --check`. The [Comparator configuration](lean/palomar/ExactLevelTwo/comparator.json) identifies the checked declarations.

The-Anh Vu-Le directed the work. OpenAI Codex assisted with mathematical drafting, source review and formalization.
