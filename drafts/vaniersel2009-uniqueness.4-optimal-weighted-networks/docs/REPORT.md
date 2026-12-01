# Verification

- Two passes of pdfLaTeX produced the four-page manuscript.
- A direct summation oracle checked all 32,768 rectangular queries on five leaves. It includes overlapping masks, negative weights, reversed cherry order and duplicate observations.
- A degree-constrained directed-graph search obtained all 221 distinct four-taxon display profiles at cap two. A separate three-taxon graph oracle and switched-tree enumeration at levels zero and one supplied the other reference answers. The executable checked 380 optima and independently recovered each displayed score from all switchings of the returned graph.
- All 64 hard positive/forbidden pairs on three taxa were compared to a direct search with signed soft observations. Conflicting requirements and infeasible constraints were included.
- Seeded level-two examples on four to seven leaves yielded 20, 34, 116 and 143. Each constructed network was switched independently to verify its score. The prototype uses integer arithmetic and a branch bound on partial side assignments.
- The Palomar metadata loader and Lean source layout inspector ran. Challenge, Solution and library have the same six theorem signatures. The statements bound multi-input max-plus circuit size and demand an attaining optimal legal graph for every signed weight assignment. The uniform construction, traceback and allocation pruning are described in the manuscript and exercised by the Python program.
- All six implementation proofs are explicit `sorry` placeholders. No Lean build, kernel check, comparator execution or registry submission was performed.
