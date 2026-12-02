# Credits and proof correspondence

Holmes and Bruno posed the fast–slow–fast question. Thorne, Kishino and Felsenstein supplied the original TKF91 link probabilities and the related two-rate substitution fragment model. Hein, Jensen and Pedersen supplied the finite leaf-emitting recurrence. Rivas and Eddy supplied the independently generated local flank architecture. Mitrophanov and Borodovsky established the single-length convergence exponent in a weighted norm.

The-Anh Vu-Le directed the project. OpenAI Codex audited the question, all-state pull requests and primary literature and drafted the model, paper, arithmetic checks and Lean statements. A separate Codex agent reviewed the coupling, stationary length generating function, lower bound and raw substring argument.

The checks compare 3,125 exact rational joint PGFs using the two-branch formula directly at the common ancestor. They also compare 828 connector calculations with explicit split sums in synthetic finite multi-output HMMs. The synthetic checks isolate the three-copy recurrence and its silent transitions from the published TKF91 state construction. Tectonic built the paper PDF.

The Lean word law uses a geometric distribution on lengths, an explicit matrix-exponential series for substitutions, descendant-block convolutions for a finite edge and sums over internal words on a binary tree. The draft has nine targets.

- **Theorem 1** gives the split sum and the equality of the machine weights and connector marginals. The paper gives the prefix-lattice complexity argument.
- **Theorem 2** gives total variation bounds before and after concatenation, including the marked-boundary law, and the probability of retaining an input mortal lineage.
- **Lemma 1 and Theorem 3** give the joint PGF, pair dependence lower bound, growth criterion and finite tolerance.
- **Theorem 4** gives both substring-event limits and convergence of the flank law. The index is shifted by three so all clocks are positive.

The archive contains a standalone Lean project and the TeX and PDF. The Challenge embeds the model definitions. The Solution imports their matching library copy. Lean and Comparator compilation were deferred and all nine library proofs are unfinished.
