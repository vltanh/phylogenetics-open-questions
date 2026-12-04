# Hybridization of trees on overlapping leaf sets

The manuscript gives two exact constructions for a minimum-rank network with rooted binary input trees on overlapping leaf sets. The running time is fixed-parameter tractable in the reticulation budget and the number of distinct input leaf sets. This implies fixed-parameter tractability when the second parameter counts taxa absent from at least one input.

## Run the small-instance solvers

Each tree is an integer leaf label or a nested pair. Both solvers below return a rank-one network displaying the two listed rooted triples.

    PYTHONPATH=checks python3 - <<'PY'
    from components import solve_components
    from overlap import solve

    trees = [((0, 1), 2), ((0, 2), 1)]
    for solver in (solve, solve_components):
        root, vertices, arcs = solver(trees, 1)
        print(root, sorted(arcs), len(arcs) + 1 - len(vertices))
    PY

These implementations search explicitly. The manuscript establishes the fixed-parameter bound using monadic second-order logic on bounded-width display graphs.

## Manuscript and Lean

[Manuscript](docs/paper.pdf) · [LaTeX source](docs/paper.tex)

Lean verifies switching reachability and counts, bounds on distinct leaf sets and tree codes, and the exact vertex and arc counts of binary networks. It also verifies the edit-count bounds given the subdivision budget, feasibility from a valid edited witness, and the implication from a constructive algorithm to a decision algorithm in the machine model. The manuscript gives the display-graph, witness-construction and running-time arguments.

    cd lean
    lake build

[Switchings](lean/OverlapHybrid/Switchings.lean) · [Network size](lean/OverlapHybrid/NetworkSize.lean) · [Palomar metadata](lean/palomar/OverlapHybrid/formalization.yaml) · [Standalone archive](submission.zip)

The-Anh Vu-Le directed the work. OpenAI Codex contributed the arguments, implementation and Lean formalization. [Apache-2.0](LICENSE)
