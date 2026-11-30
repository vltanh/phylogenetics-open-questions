# Status

**Claimed: complete mathematical answer to `huber2018-hierarchies.5`.**

Established in the draft:

1. Binary expansion preserves all generalized SN-sets and all seed closures, with no density assumption.
2. Dense possibly nonbinary input admits complete hierarchy construction in `O(n³)` time and `O(n²)` auxiliary space, using the credited 2006 binary SN-tree characterization.
3. Any exact deterministic procedure, on any dense table with `A` closed, must inspect every crossing support with two taxa in `A` and one outside. The exact bound `choose(|A|,2)|B|` gives a matching cubic worst-case lower bound.
4. A standalone iterative implementation and independent finite checks are provided.

Lean proof scripts are mathematically and source reviewed, **not compiled or kernel verified**.
Only the independent Challenge has intentional `sorry` placeholders. The published binary engine
is an explicit premise of the formal adapter; no new axiom asserts the desired nonbinary theorem.

The original algorithm question has no remaining mathematical subcase in the stated dense-table
model. Human mathematical review, publication-priority confirmation, Lean elaboration and kernel
replay, Comparator/NanoDa, and external submission remain outstanding. Other catalogue questions
about 2-terminal networks and trinet reconstruction are outside this result.
