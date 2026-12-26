# Reconstruction checks

## Feasibility oracle

[verify.py](../checks/verify.py) enumerates rooted binary shapes with canonical child order. On each shape it fixes observed depths at the corresponding ancestors, rejects conflicting assignments and tests strict inequalities on comparable fixed vertices. The test includes contradictory levels, ties, shallow tips, isolated leaves and sampled feasible masks. For every returned tree the checker verifies leaf labels, tip depths, observed pair depths, strict edges and membership in the feasible set. It requires distinct shapes when ambiguity is reported.

## Planted trees

[benchmark.py](../checks/benchmark.py) checks the location of interior placements on pendant and internal edges. Its scale test uses a caterpillar backbone, a balanced fragment group on each spine edge, and overlaps between consecutive leaves in each group. The test walks every reconstructed branch. Optional distance perturbations have magnitude at most $1/32$ at unit separation. The benchmark supplies a distance oracle, so the timings exclude alignment and distance estimation.

## Run log, 2026-12-15

On an AMD Ryzen 9 9955HX3D with Python 3.14.10, the command `python3 checks/benchmark.py --spine 1025 --bits 7` reconstructed 131072 fragments with 8389888 distance queries per run. Exact recovery took 11.391 seconds on unperturbed input and 20.598 seconds on perturbed input, including index construction. Both runs matched the planted topologies. The process peak resident set was 133176 KiB. These timings describe this machine and input.

## Sequence model

[sequence.py](../checks/sequence.py) simulates stationary JC69 sites with fixed masks. A pair of fragments overlaps, and a third fragment shares sites only with the backbone. The same overlap pattern determines a unique split when the isolated tip is shallow and permits ambiguity when it is deeper. The seeded check exercises mismatch estimation, clipping, placement, grouping and classification. It illustrates the cases in Section 3. The finite-sample guarantee is Theorem 4.
