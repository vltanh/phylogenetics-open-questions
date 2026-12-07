# Optimal multiway disk covers from short quartets of a guide tree

Draft answer to `rec-i-dcm3.4`. For an edge-weighted binary guide tree and a disk size cap, the algorithm minimizes the number of connected components obtained by cutting its representative bag tree. The unions of their bags are overlapping taxon disks that preserve a definitive system of guide-tree quartets. The decomposition uses linear time and space and duplicates at most three taxon entries per cut.

- [Manuscript](docs/paper.pdf) and [TeX](docs/paper.tex)
- [C++17 decomposer](checks/disks.cpp), [edge-cut verifier](checks/verify.py) and [connected-component verifier](checks/verify_independent.py)
- [Lean proofs](lean/DiskCover/Results.lean), [statement map](lean/palomar/DiskCover/formalization.yaml) and [standalone source archive](submission/palomar-submission.tar.gz)

Build and run the exact small-instance checks from this package directory.

    disk_scratch="$HOME/.local/state/agent-scratch/rec-i-dcm3-disk-cover"
    mkdir -p "$disk_scratch"
    c++ -std=c++17 -O3 checks/disks.cpp -o "$disk_scratch/disks"
    python3 checks/verify.py --binary "$disk_scratch/disks"
    python3 checks/verify_independent.py "$disk_scratch/disks"

The program reads the vertex count and disk size cap, then the zero-based endpoints and nonnegative integer length of each edge. The sum of edge lengths must fit in an unsigned 64-bit integer. Leaf vertex IDs are taxon labels. Midpoint IDs follow breadth-first order from the smallest leaf ID, with siblings visited in edge input order. Output gives the summary, disk contents and cut edges.

    python3 checks/verify.py --caterpillar 1000000 64 | "$disk_scratch/disks" --summary

The manuscript proves full-tree optimality in the bag-tree cut model and gives an amalgamation construction for unrooted binary disk trees. The streamed synthetic fixture exercises guide decomposition. Empirical alignment and phylogeny estimation remain outside this analysis.

Lean verifies constant-shift stability, the adjacent-quartet intersection given distinct directional representatives, the exact boundary overlap under connected occurrences, local greedy inequalities, component count, bag retention and the size-cap lower bound. The replication bound takes the exact reference-count identity as a hypothesis. The manuscript establishes that identity, connected occurrences of the constructed bags, global greedy optimality, quartet definitiveness and compatibility of disk trees. Run the kernel and axiom checks from the `lean` directory.

    lake build
    lake env lean scripts/Audit.lean

Usman Roshan, Bernard M. E. Moret, Tiffani L. Williams and Tandy Warnow posed the question. The-Anh Vu-Le directed the research.
