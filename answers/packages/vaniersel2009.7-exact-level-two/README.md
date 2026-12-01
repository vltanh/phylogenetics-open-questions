# The exact level-two guarantee for rooted triplet consistency

**Claimed, vaniersel2009.7.** Every nonempty set of rooted triplets admits a binary level-two phylogenetic network displaying at least τ times its size. The largest such universal fraction is **τ = 0.610426439486259…**. It is the unique root in (0.61042643, 0.61042645) of

```text
59049 z^6 − 5095710 z^5 + 110524257 z^4 + 207716616 z^3
− 212930640 z^2 − 6938112 z + 21413824.
```

Byrka et al. constructed a chain of L2a generators with rounded proportions and proved a 0.61 guarantee, using their polynomial-time relabelling theorem. The finite optimization in repository PR #51 already finds an optimal topology at every size, with a cumulative O(N⁸) bound at level two. Its bound at fixed level k is Oₖ(N^(5k−2)+N³). The new result proves the optimality of a four-side limiting family across every generator and gives the exact sharp value. The limiting cubic reduction also appears in PR #641. The related finite and limiting topology question is tracked as byrka2010.1. [Original question](https://doi.org/10.1109/TCBB.2009.22) · [Published lower bound](https://doi.org/10.1016/j.jda.2009.01.004) · [Finite optimizer](https://github.com/vltanh/phylogenetics-open-questions/pull/51) · [General levels](https://github.com/vltanh/phylogenetics-open-questions/pull/641)

The maximizing individual edge-side proportions are approximately 0.387437, 0.066551 and 0.260269, leaving 0.285744 at the recursive sink. The probability statement applies to every finite input by independently allocating its labels and then relabelling a suitable topology. It concerns absolute input coverage. Approximation relative to the optimum on a specific input is a separate question. The three-exit network convention is enforced by replacing a sampled two-exit block by the ordinary split of its two children. [Manuscript](docs/paper.pdf) · [TeX](docs/paper.tex)

## Reproduce the certificate

Use Python 3.10 or newer, a C++17 compiler and SymPy for the last command. Run in a scratch directory with the environment variable `package` set to the absolute path to this package.

```sh
python "$package/checks/check_tables.py"
python "$package/checks/coefficients.py" > coefficients.txt
c++ -O3 -std=c++17 -Wall -Wextra -pedantic "$package/checks/polya.cpp" -o polya
./polya < coefficients.txt
python "$package/checks/replay.py"
python "$package/checks/algebra.py"
```

The coefficient data reuses the five tables from the repository's checked FullTripletDP package. The standalone checker directly enumerates switchings of each marked shape and rechecks all 362 entries, including zero cases. The C++ check enumerates 6,784,962 nonnegative composition vectors. These verify all 164 assignments to recursive sides of four generators. The fifth generator has 32 assignments. Its compressed proof records 22,669 simplex rules and indices. The standalone Python verifier replays them with arbitrary-precision integer arithmetic, verifying all leaves and both children of every bisection. No floating-point choices enter these checks. The Sturm/resultant calculation ran with SymPy 1.14.0. [Certificate](checks/subdivision.txt.gz) · [Coefficient tables](checks/coefficients.json)

The four-page PDF built. The Palomar metadata, v0.4 schema, static source inspection and shared-definition synchronization passed. Lean definitions specify rooted network switchings, admissibility at level two, decorated generator probes, the limiting ratios, and the sextic root. The eight library proofs remain explicit holes. Lean compilation, kernel audit, Comparator execution and registry submission are deferred. The integer certificate has not been replayed inside Lean.
