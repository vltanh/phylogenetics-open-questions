# Exact fixed-taxon likelihood

For a prescribed topology and fixed taxon and alphabet counts, exact likelihood maximization under the symmetric substitution model takes polynomial bit time in the binary site-pattern counts. For a JC quartet, 15 pattern classes suffice and the stationary equations on each of its 243 faces have degree at most 74. Exact algebraic likelihood comparisons resolve ties, so the algorithm can also determine whether the optimum is attained at finite lengths. For growing taxon count the rational-threshold decision problem belongs to the existential theory of the reals. Its exact complexity remains open.

The [paper](docs/paper.pdf) gives the proof. Run `python -B checks/verify.py` for the rational quartet checks. The draft Lean declarations cover the score derivative, stationary necessity and the finite-attainment criterion conditional on representative coverage. Lean and Comparator execution are deferred.
