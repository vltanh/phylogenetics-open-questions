# Manuscript and Lean alignment

| Source | Declaration | Open proof |
| --- | --- | --- |
| Theorem 1, trace discrepancy and pair errors | `DecodingChallenge.traceCertificate` | Prove the risk identity and discrepancy triangle inequality, then count homology incidences and prove the modal-frequency inequality. |
| Theorem 2, success probability | `DecodingChallenge.decoderSuccess` | Prove the independent bounded-variable tail estimate, the complete all-match path bridge, and the union bound. |
| Theorem 2, stationary integrated autocorrelation time and ESS | `DecodingChallenge.stationaryScalarESS` | Sum the mode-chain correlation series. |
| Theorem 2, total variation bound | `DecodingChallenge.alignmentTV` | Reduce to the two product laws and use the matching-count test and its tail bounds. |

The model stores an alignment as a list of nonempty bare columns with
one entry per residue and increasing residue positions in each row.
It tests an emitted vertex by checking the bare column and its
predecessor prefix. Together these determine the ending prefix,
giving the adjacency rule in the manuscript. The empirical scores count
every retained sample, including duplicates. Ties are included in the
results. Serialization that simply reorders independent columns
preserves the residue-to-column map and the pair counts.

The Lean pair set stores both orientations and divides counts by two.
The theorem bounds the numerator of SPFN and SPFP as in the paper.
The scalar ESS is defined via the stationary covariance series and
belongs to the abstract mode process. The empirical trace and transient
and stationary alignment laws are finite weighted lists.

The four library theorems contain `sorry`. The Challenge repeats the
four intentional targets. Lean and Comparator were deferred. OpenAI
Codex checked the statements against the manuscript and ran the exact
finite checks. Independent statement and proof reviews remain pending.

The recorded study values aggregate convergence diagnostics and
benchmark errors. A direct test of the proposed mechanism would need
the posterior alignment traces and the reference path for each case.
The Illinois Data Bank lists a 29.3 GB results archive. Its direct
download was unavailable in this workspace. The work establishes a
quantitative mechanism and leaves its empirical attribution open.
