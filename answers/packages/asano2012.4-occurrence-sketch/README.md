# Approximating all pairwise hardwired network distances

Asano et al. count the hardwired descendant cluster of each vertex with multiplicity. Their Robinson–Foulds distance is half the size of the multiset symmetric difference. A leaf counts as its own descendant, and distinct vertices can have equal descendant clusters. [Asano et al., Sections 1.1 and 7](https://www.df.lth.se/~jj/Publications/RF_phylogenetic_netw8_IS_2012.pdf)

For every cluster $C$, let $m_i(C)$ be its multiplicity in network $i$. Introduce the coordinates $(C,j)$ for $1\le j\le\max_i m_i(C)$ and set a coordinate to one precisely when $j\le m_i(C)$. The coordinate block for $C$ contributes $|m_i(C)-m_h(C)|$ to the squared distance between the embedded networks $i$ and $h$. The full squared distance is twice the network RF distance.

Use the same independent random-sign matrix for every embedded vector and store the resulting integer sketches of width $r$. Estimate the RF distance by dividing squared sketch distance by $2r$. Achlioptas's theorem gives simultaneous relative accuracy $\varepsilon$ with failure probability at most $\delta$ using
[
r=\left\lceil\frac{4\log t+2\log(1/\delta)}
                        {\varepsilon^2/2-\varepsilon^3/3}\right\rceil
]
for $t\ge2$ networks and $0<\varepsilon,\delta<1$. The same width suffices if repeated vectors are removed when applying the theorem, since the dimension bound is increasing in the number of distinct vectors. Equal vectors have equal sketches for every sign matrix. [Tree sketching](https://doi.org/10.1089/cmb.2007.R012) · [Achlioptas, Theorem 1.1](https://cs-people.bu.edu/evimaria/cs565/achlioptas.pdf#page=3)

## Preprocessing and queries

Assign one bit to each taxon and propagate the OR of the children's descendant masks in reverse topological order. Inspect every vertex mask, including repetitions. Sorting the masks across the batch lets each distinct mask receive a common ID. If $M$ and $E$ are the total vertices and arcs, $n$ is the size of the label alphabet and $w$ is the word size, propagation takes $O((M+E)\lceil n/w\rceil)$ word operations. Sorting masks by bit-vector comparison takes $O(M\log(M+1)\lceil n/w\rceil)$.

The occurrence vectors have $M$ nonzero entries in total. Generate the sign vector for each coordinate once and add it to the sketch of every network containing that occurrence. This takes $O(Mr)$ operations. A pair query uses $O(r)=O(\varepsilon^{-2}\log(t/\delta))$ operations in the stored width. Materializing every pair takes $O(t^2r)$ operations and writes a quadratic number of entries.

Lean proves the occurrence distance identity, its sum over clusters, and the finite union bound. The shared-projection guarantee applies the published theorem to this exact embedding. The executable compares multiset distances and shared sign products and checks the descendant masks against graph reachability. [Lean proofs](lean/OccurrenceSketch/Main.lean) · [Executable check](checks/verify.py)
