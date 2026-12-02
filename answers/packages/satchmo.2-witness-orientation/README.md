# Choosing the template at a fixed SATCHMO merge

Once SATCHMO has chosen the closest cluster pair, the two Viterbi routes produce two candidate matchings of input columns. Given trusted column pairs and exclusions, the draft computes exactly how much worse each direction can be than its competitor across all consistent reference matchings. The comparison takes linear time once both routes and the indexed exclusions are available. Inserting a valid witness updates the two scores in logarithmic time.

- [Draft paper (PDF)](docs/paper.pdf) and [TeX source](docs/paper.tex)
- [Source comparison and limits](RESEARCH.md)
- [Executable reference comparison and finite checks](checks/verify.py)
- [Lean definitions and statements](lean/WitnessOrientation/) and [standalone Palomar source](submission/README.md)

Run `python3 checks/verify.py` from this directory. The check directly enumerates feasible references for all candidate and witness matchings in rectangles up to 3 by 3, draws reproducible nonnegative integer weights and exclusions, and tests adding the witnesses in shuffled order. It covered 10,406 weighted instances and 14,752 anchor additions.

The Lean project pins Lean `v4.37.0-rc1` and Mathlib commit `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. Five theorem proofs are marked unfinished in the library and repeated in the Palomar Challenge. The paper gives proofs and the runtime analysis. Lean compilation and Comparator execution are deferred.

Robert C. Edgar and Kimmen Sjölander asked the original question. The-Anh Vu-Le directed this work. OpenAI Codex drafted the new criterion, proofs, checks, and Lean statements.
