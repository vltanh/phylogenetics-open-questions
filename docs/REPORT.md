# Verification report

Tectonic built the five-page manuscript. Text extraction was used to inspect the PDF. Two Python checks were run.

- For two and three leaves, all simple graphs of degrees one and three at total ranks zero through two were generated directly. The counts up to leaf-fixing isomorphism were respectively `1,0,1` and `1,1,7`. The graph search agreed with the fibre formula, and decoded graphs returned the original code.
- Direct local orbit counts agreed for two through seven distinct port labels. Summing the no-diamond fixed-skeleton formula reproduced all five published totals at two through six taxa, `1,6,135,5052,264270`. These are binary three-exit counts.
- Mixed-composition and serial-diamond examples round-tripped. The iterative encoder also recovered a two-leaf chain of 1,100 diamonds.
- Path counts in 759 lifted tree-child DAGs recovered the target vector multiset with all multiplicities in one through three, including a reticulate sink. The checks use supplied reduced witnesses. Implementing the ordered-tree-path search in the published general support test is outside this implementation.
- The example JSON ran through all three command-line operations. Registry v0.4 metadata validation, static Lean source-policy inspection, and matching all eight comparator targets against Challenge and Solution signatures passed.

The Lean library defines labelled simple graphs, tree-child DAGs and path vectors, bridges, component rank, supported split systems, the complete binary split decoder, local symmetries and the rank coefficient. Eight library theorems have explicit `sorry` proofs. The Challenge mirrors the definitions and targets; Solution calls the draft library. Lean compilation and comparator execution were deferred. The general fixed-level theorem has Lean targets for the generator size and directed bridge lemmas. Its nonbinary, oriented and sterile-subtree encoding and recognition proof are currently given in the paper. Neither the direct graph enumeration nor the executable binary encoder tests those broader cases.
