# Verification record

The pinned Lean build and both the generated and package axiom audits passed all eight targets. The two path inequalities and the two finite enumeration theorems rely on no axioms. The other four use only `propext`, `Classical.choice`, and `Quot.sound`. Comparator accepted all eight using the default Lean kernel. The local run used a temporary configuration without NanoDa.

The Python replay checked all 512 assignments of the adjusted example and all assignments for the sharp ladders with zero, one and two reticulations. An independent graph check constructed the sharp ladders with zero through ten reticulations, checked degree and temporal properties, computed hardwired optima by minimum cuts, and found the softwired optima by scoring all 2,047 actual switchings. The six-leaf counterexample was also checked by explicit switching enumeration and recovered $(H,S,A)=(2,1,2)$.
