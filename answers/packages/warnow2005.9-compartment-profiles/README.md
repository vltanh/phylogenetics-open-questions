# Exact compartmentalization under maximum parsimony

[Warnow's question](../../../questions/warnow2005.9.json) concerns compartmentalization as a divide-and-conquer strategy alongside disk covering. This [paper](docs/paper.pdf) studies both strategies for aligned maximum parsimony, using supplied groups and groups estimated from an alignment.

With a fixed interior tree, keep the optimal score and **all minimizing states** at each root for unordered unit costs. This preserves every exterior score. With metric costs the paper gives a criterion for when the same construction works. Committing to one optimal state can reverse a strict quartet preference.

If a compartment can choose its topology jointly with the exterior, that choice couples the sites. A cover by products of allowed state sets characterizes exact ordinary terminals under unit costs. A binary example with $6k$ leaves and $3k$ sites requires $3^k$ terms in any exact minimum of sums of per-site costs, even with arbitrary real entries. Its best single sum has worst error $k/3$. The same example has an exact linear-time evaluation formula by blocks.

The [controlled comparison](checks/experiment.py) supplies balanced group trees and estimates their backbone quartet. It compares full scoring, exact contraction, singleton coding and a separator-component disk covering strategy. The experiment distinguishes selection of a full optimum from recovery of the generating split. An explicit example shows that unanimous overlapping subproblems can select a strictly suboptimal split. The [full-tree experiment](checks/backbone.py) starts from the alignment alone, fits group trees by average linkage and compares the methods on all unrooted binary backbones of those groups. Its [trial records](checks/backbone.json) separate splits imposed by the fitted groups from those chosen by backbone optimization. Performance on biological data and recursive disk covering remain open.

## Verification

~~~sh
python3 -B checks/verify.py
python3 -B checks/experiment.py
python3 -B checks/backbone.py
python3 -B checks/package.py
(cd lean && lake build && lake env lean scripts/Audit.lean)
python3 -B checks/comparator.py
~~~

The [standalone archive](palomar-source.zip) contains the Lean sources and toolchain pins. The [proof map](docs/FORMALIZATION.md) links the [TeX](docs/paper.tex) and [Lean statements](lean/CompartmentProfiles/Statements.lean). See the [simulation results](checks/results.json), [Comparator specification](lean/palomar/CompartmentProfiles/comparator.json) and [formalization metadata](lean/palomar/CompartmentProfiles/formalization.yaml).
