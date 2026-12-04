# Verification

Run `python -B checks/verify.py` and compare with [results.json](checks/results.json).

The reference enclosed six separately calculated values, including two- and three-lineage pure-death laws, a two-bound zero-migration product, a one-way jump, and the reverse jump suppressed by a founder constraint. It rejected a zero-duration impossible bound. It checked lumping against enumeration of individual line and pair events in 56 count states and generated 160 sampled histories that passed all tested founder constraints. The CLI verified the two-locus example and emitted an ordered labeled history.

The TeX draft was compiled to PDF. Palomar schema validation, exact Challenge/Solution headers, immutable dependencies, deterministic archive and extracted verifier replay passed. Lean and Comparator were deferred. Each of Challenge and Solution has seven placeholders. The Lean draft states the count lumping, mass-preserving boundary, independent accepted-region factorization, conditional row normalization, rational enclosure and truncation total variation identities. The labeled continuous-time construction and exact recovery of the native DLCoal decomposition are manuscript arguments that use these identities.
