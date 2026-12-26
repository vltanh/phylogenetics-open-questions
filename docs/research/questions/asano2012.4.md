# Approximate all-pairs hardwired network distances

Asano et al. ask whether randomized tree comparisons can be adapted to rooted networks. Their metric counts the multiset of all vertex descendant clusters. An occurrence-threshold indicator for each cluster converts the multiset symmetric difference to squared Euclidean distance, which equals twice network RF. [Source definitions and question](https://www.df.lth.se/~jj/Publications/RF_phylogenetic_netw8_IS_2012.pdf)

A common sign projection of these indicators gives simultaneous relative accuracy on a batch. Store the projected vectors so each pair query depends on the projection dimension. The full output contains a quadratic number of pair entries. [Projection theorem](https://cs-people.bu.edu/evimaria/cs565/achlioptas.pdf#page=3) · [Algorithm and preprocessing](../../../answers/packages/asano2012.4-occurrence-sketch/README.md)

Lean proves the multiplicity identity and a finite batch bound. Exact checks compare hardwired profile extraction against reachability and the sketch with a direct signed sum. The distortion theorem and operation bounds supply the mathematical guarantee. [Lean proof](../../../answers/packages/asano2012.4-occurrence-sketch/lean/OccurrenceSketch/Main.lean) · [Executable checks](../../../answers/packages/asano2012.4-occurrence-sketch/checks/verify.py)
