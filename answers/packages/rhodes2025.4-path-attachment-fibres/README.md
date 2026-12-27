# Average distances, displayed quartets and reticulation counts on a fixed caterpillar

[Paper](docs/paper.pdf) · [Lean correspondence](docs/FORMALIZATION.md) · [Model](COVERAGE.md) · [Sources](RESEARCH.md)

For one added taxon on a known metric caterpillar, average distances determine the mean length outside the backbone and canonical masses on its knots. A positive binary realization exists exactly for a positive mean and nonnegative masses with no isolated positive knot. Its minimum reticulation count is the sum of half the positive run lengths rounded up separately, minus one. Adding the unrooted displayed topology law determines the mass and first moment in each gap. The joint feasibility test is exact and the joint minimum is the number of occupied gaps minus one. Every larger count occurs in either model.

The path and added taxon are fixed. Sources lie strictly inside backbone gaps. The binary mixing graph permits stacks, independent parental choices and freely chosen positive arc lengths. The displayed quartets are marginal topologies of these switchings. The deterministic error bounds require a known metric backbone, with a separation condition for gap selection.

## Exact examples

```sh
python3 -B checks/attachment.py checks/example.json
python3 -B checks/attachment.py checks/joint.json
python3 -B checks/verify.py
```

Supply increasing `knots` and the `profile` of distances from the added taxon after subtracting each known side pendant length. Use rational strings for fractions. The optional `quartets` vector gives the probability of attachment strictly to the left of each knot, including boundary values 0 and 1. In the joint example, omitting the quartet input reduces the minimum from two reticulations to one. The tests independently compute the displayed splits by the four-point rule for small networks.

## Replay

Use the toolchain and dependency pins in `lean/`. The local Comparator check requires the export and kernel executables supplied with the toolchain.

```sh
python3 -B lean/scripts/audit_sources.py
(cd lean && lake build)
python3 -B checks/comparator.py
python3 -B checks/check_routes.py
python3 -B checks/build_archive.py --check
```

The statement placeholders belong to [Challenge](lean/palomar/PathAttachment/Challenge.lean). [Solution](lean/palomar/PathAttachment/Solution.lean) imports the proof library. The [configuration](lean/palomar/PathAttachment/comparator.json) lists the checked declarations. The archive contains the sources, the compiled manuscript and the replay scripts.
