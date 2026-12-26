# Exponential sampling barriers inside a single phylogenetic blob

This partial answer to tinnik.3 gives two binary networks on r+3 taxa, each with a single level-r blob and the same star tree of blobs. The event that exposes their different labelled attachments has probability 2⁻ʳ, even though each inheritance probability is 1/2. [TINNiK](https://doi.org/10.1186/s13015-024-00266-2) · [Manuscript](docs/paper.pdf)

With M independent loci, the average error under any common observation channel is at least (1−2⁻ʳ)ᴹ/2. Observing the displayed metric trees achieves equality. For the specified quartet at τ = log 2, the optimal test takes Θ(4ʳ) loci at average error 1/8. Run the promised-pair likelihood rule with python checks/quartet_test.py 100 27 19, passing counts in the order AB|CX, AX|BC, BX|AC. [Executable test](checks/quartet_test.py)

Lean checks the literal single-blob graph, fair-bit route law, metric contraction and quartet distances, and the finite-channel and fixed-quartet testing bounds. The manuscript gives the one-lineage argument transferring the result to continuous network coalescent and sequence observations. A general characterization of practical identifiability within blobs remains open. [Lean proofs](lean/RareRoute)

Run lake build from lean/ with the pinned toolchain. Lean, NanoDa, and verified Con-Ron accepted all 37 original targets. [Formalization metadata](lean/palomar/RareRoute/formalization.yaml) · [Source archive](submission.zip)
