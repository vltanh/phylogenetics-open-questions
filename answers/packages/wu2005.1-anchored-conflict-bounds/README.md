# Budget certificates from forests of five-taxon quartet constraints

Partial answer to `wu2005.1`. An acyclic collection of five-taxon compatibility constraints gives a lower bound for complete minimum quartet inconsistency. Two min-sum passes compute all conditional lower bounds. These identify quartet states that are forced or excluded under an incumbent budget. A reference exact solver branches on quartets containing one chosen taxon and checks the unique completion.

- [Manuscript](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Reference solver](checks/forest.py) and [independent checker](checks/verify.py)
- [Draft Lean targets](lean/QuartetForest/Results.lean) and [standalone Palomar source](submission/palomar-submission.tar.gz)

Run the checks from this package directory.

    python3 checks/verify.py
    python3 checks/verify.py --fixture-50

The CLI reads JSON from standard input. Use zero-based taxon labels and one observed state for each four-taxon subset in lexicographic order. State 0, 1 or 2 pairs the least taxon with the first, second or third other taxon, respectively. The reported `budget_domains` list the surviving states from the forest bound in the same order. With `--exact`, a null optimum means that the requested edit budget is infeasible.

    printf '%s\n' '{"taxa":5,"reference":0,"observed":[0,0,0,0,0],"budget":2}' | python3 checks/forest.py --exact

On a structured 50-taxon fixture the forest certified an optimum of 12 edits, with 5,948 retained factors. Native integration and comparative Hypercleaning benchmarks remain open. Six Lean proof targets are unfinished. Compilation and Comparator were deferred.

Gang Wu, Jia-Huai You and Guohui Lin posed the question. The-Anh Vu-Le directed the research. OpenAI Codex developed the relaxation, manuscript, implementation and checks.
