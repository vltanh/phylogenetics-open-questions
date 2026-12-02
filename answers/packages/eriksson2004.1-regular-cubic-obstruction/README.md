# Cubic obstructions on regular rooted trees

[Paper (PDF)](docs/paper.pdf) · [TeX](docs/paper.tex) · [Standalone Palomar source](submission/source.tar.gz)

The draft gives a counterexample to quadratic generation in Eriksson's fully observed binary homogeneous model at every fixed internal outdegree $d\ge 2$. The binary example has 19 vertices. For $d\ge 3$ the example has $5d+1$ vertices. The witnesses are complete cubic fibers on the face where the number of $0\to1$ transitions is zero. An isolated monomial in each fiber forces a generator of degree at least three, including in the ring with one variable for every vertex assignment.

Eriksson defines the toric model in Equation (1) and poses both arity clauses in Conjecture 1, Section 2, p. 150. The 2006 dissertation repeats them as Conjecture 3.3 on p. 40. The degree-three result of Hara and Takemura applies to paths with unary branching. The catalogue's broom result at `eriksson2004.4` applies to varying internal outdegrees. This draft treats fixed outdegree. [ISSAC paper](https://doi.org/10.1145/1005285.1005308) · [Dissertation](https://www.nickeriksson.com/pdf/nke-diss.pdf) · [Hara and Takemura, Theorem 1](https://doi.org/10.14490/jjss.41.033)

## Checks and Lean status

Run `python checks/verify.py` from the package root. It enumerates vertex assignments without using the mathematical recurrence, checks all face columns and reconstructs the complete cubic fibers for $d=2,3,4$. The manuscript proves the statement for every arity.

The pinned Lean draft defines the full toric ideals, the two parent-list constructions and the face fibers. `lean/RegularCubic/Proof.lean` has four unfinished proofs covering the arities, both fiber calculations, and the grading argument in the original rings. The Challenge and Solution expose the same statements. Lean compilation and Comparator are deferred.

Nicholas Eriksson supplied the conjecture and model. The-Anh Vu-Le directed the research. OpenAI Codex found the witnesses, drafted the mathematical proof and Lean source, and wrote the finite check.
