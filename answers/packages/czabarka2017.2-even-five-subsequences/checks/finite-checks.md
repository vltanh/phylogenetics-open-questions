# Exact diagnostics

The [checker](verify.py) generates unordered binary shapes. For small hosts it visits every nonempty leaf subset, prunes unselected leaves, suppresses unary vertices and compares the canonical induced shape with the even shape. It checks the even host and the largest observed count for each pattern. It evaluates the split inequality, relative increment gaps and doubling inequality using integers and fractions.

The five-leaf dynamic program maximizes over every root size split and counts maximizers up to child swaps. At equal sizes it selects an unordered pair with repetition from the maximizing children. Independent shape enumeration tests the energy identity and the exact maximum.

The [results](results.json) give the tested ranges. The arbitrary-size proofs are in [Lean](../lean/EvenFive/Optimum.lean).
