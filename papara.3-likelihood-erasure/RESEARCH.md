# Research record and remaining problem

## Established

The fixed-parameter traceback-DAG idea was considered first: among primary-optimal paths, additive placement log likelihood can be optimized by another DAG pass. Source review found closely related probabilistic alignment/placement in PhyLAT; this standard algorithmic observation was not promoted to a new theorem or a solution of `papara.3`.

Inspection of the literal 2011 recurrence exposed equal mismatch/discard penalties. The result was strengthened from a one-base all-mismatch example to every A/C query order and arbitrary query/reference lengths; all three positive penalty regimes are classified. A constructive selection trace realizes every count pair. The likelihood conclusion was then strengthened from fixed placement to arbitrary parameter families. The coordinating agent supplied the arbitrary-tree JC pruning invariant and sharp `4^-j` penalty, which are included as actual recursive Lean statements rather than assumed probability bounds.

A retention restriction alone was rejected as a statistical repair: changing which observed bases are omitted still changes the scored data. The package instead makes null factors explicit, proves their algebraic factorization, and proves neutrality when the C emission equals the null. It does not claim that a particular null model is biologically correct or consistent.

## Remaining open

- Whether a fully specified alignment/indel likelihood tie-break improves accuracy for heterogeneous reference data.
- Efficient globally certified optimization over all tied traces and continuous placement parameters for realistic references and substitution mixtures.
- Fidelity to particular released binaries, including output validation and minimum-retention rules.
- Runtime evaluation and implementation inside current PaPaRa, EPA or PhyLAT.
- Independent human review, exhaustive literature review and Lean kernel validation.

The exact homogeneous-family characterization and failure mode are a partial answer to the design question, not its empirical or general algorithmic completion.
