# Optimal multiway disk covers from short quartets of a guide tree

Draft answer to `rec-i-dcm3.4`. Given an edge-weighted binary guide tree and a disk size cap, the algorithm finds a minimum-cardinality partition of its representative bag tree into connected components. The overlapping disks keep a definitive system of guide-tree quartets. Decomposition is linear in the number of taxa and duplicates at most three entries per cut.

- [Manuscript](docs/paper.pdf) and [TeX](docs/paper.tex)
- [C++17 disk decomposer](checks/disks.cpp) and [independent verifier](checks/verify.py)
- [Draft Lean targets](lean/DiskCover/Results.lean) and [standalone Palomar source](submission/palomar-submission.tar.gz)

Build and run the small exhaustive checks from this package directory. Use a persistent scratch directory for the binary.

    disk_scratch="$HOME/.local/state/agent-scratch/rec-i-dcm3-disk-cover"
    mkdir -p "$disk_scratch"
    c++ -std=c++17 -O3 checks/disks.cpp -o "$disk_scratch/disks"
    python3 checks/verify.py --binary "$disk_scratch/disks"

The program takes the number of tree vertices and the disk size cap on its first input line. Subsequent lines give the two zero-based vertex numbers and the nonnegative integral length of each edge. Degree-one vertex IDs are the taxon labels. It reports a summary, disk contents and removed edges. Midpoint IDs are assigned in the order of a breadth-first traversal rooted at the smallest leaf ID, following edge input order when visiting siblings.

    python3 checks/verify.py --caterpillar 1000000 64 | "$disk_scratch/disks" --summary

The million-taxon fixture tests decomposition only. Optimality is relative to cuts of the representative bag tree. The paper gives a constructive compatibility guarantee for merging binary disk trees. The prototype outputs disks and cuts. End-to-end alignment and phylogeny estimation on empirical data remain open. Eight draft Lean proofs are unfinished. Compilation and Comparator were deferred.

Usman Roshan, Bernard M. E. Moret, Tiffani L. Williams and Tandy Warnow posed the question. The-Anh Vu-Le directed the research. OpenAI Codex developed the algorithm, paper, checks and Lean targets.
