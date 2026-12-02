# Many distinct optima in high-dimensional local alignment

For `waterman1992.4`, there are two length-381 strings over a 20-letter alphabet whose local-alignment score diagram has at least $2^{190}$ full-dimensional regions with distinct optimal summaries. The gap penalty is fixed. The construction provides a formula using 190 independent comparisons for the region of parameter space exhibiting the lower bound. [TeX](docs/paper.tex) · [PDF](docs/paper.pdf)

The model follows Waterman, Eggert and Lander's local recurrence, including consecutive steps with opposite gap types. The result varies symmetric substitution scores freely. It concerns explicit listing and leaves open general compact representations and restricted PAM families. [Original recurrence and question](https://doi.org/10.1073/pnas.89.13.6090)

`python3 checks/verify.py` reproduces all 74 short mask checks with the complete optimal summary sets and four score checks at the 20-letter scale. [Exact results](checks/results.json)

The [standalone Palomar source](palomar-source.zip) includes the manuscript, executable check, Lake project, and pinned dependencies. Use `lean/` as the Lake project root. Four library proof bodies and their four Challenge counterparts have explicit placeholders. The draft models local steps by the contiguous substring each path consumes and the open regions by strict inequalities in the space of symmetric scores. Lean and Comparator compilation are deferred.

Michael Waterman, Mark Eggert and Eric Lander posed the problem. The-Anh Vu-Le directed the catalogue research. OpenAI Codex developed and independently reviewed the argument, conducted the source comparison, and drafted the checks and Lean files.
