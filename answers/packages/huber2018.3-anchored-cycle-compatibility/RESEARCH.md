# Bounded triage and source record

## Selected: huber2018.3

Huber, Moulton, Semple and Wu (2018), **Quarnet Inference Rules for Level-1
Networks**, §6, ask for closure and inference results beyond minimally dense
quarnet data, motivated by missing observations.

Primary source: <https://doi.org/10.1007/s11538-018-0450-2>.
The graph restriction is defined in §3. The literal CL1–CL3 rules are in §5.
The package uses undirected qnets, including triangle flags on cut-edge qnets;
it does not substitute semidirected wedge-path restrictions.

The selected contribution is a restricted but uniform normal-form theorem,
exact weighted equivalence, thin-input hardness, and an explicit already-closed
incompatible instance. The NP-hardness source is Opatrny's **Total Ordering
Problem** (1979): <https://doi.org/10.1137/0208008>.

Searches checked the 2018 primary paper, the 2025 paper **When are Quarnets
Sufficient to Reconstruct Semi-directed Phylogenetic Networks?**
(<https://doi.org/10.1007/s11538-025-01510-5>), the 2025 Squirrel paper
(<https://doi.org/10.1093/molbev/msaf067>), and the 2026 NetCS paper
(<https://doi.org/10.4230/LIPIcs.WABI.2026.1>), alongside targeted searches for
quarnet/Betweenness and common-anchor compatibility hardness. No matching
normal-form or Fano closure obstruction was found. This is a bounded search,
not an exhaustive novelty certification.

The classical Betweenness hardness and standard subset dynamic program are
credited as prior ingredients. The Fano plane is also classical; the proposed
contribution is its use as a sharp, concrete obstruction to these particular
quarnet closure rules.

## Parked: nanuq.1

The 2019 NANUQ paper leaves its final split-graph interpretation step manual:
<https://doi.org/10.1186/s13015-019-0159-2>.

**NANUQ+: A divide-and-conquer approach to network estimation** (2025),
<https://doi.org/10.1186/s13015-025-00274-w>, explicitly supplies quantitative
cycle fitting and software intended to automate this interpretive step.
The original catalogue wording is therefore stale. This package does not
claim that automation as new. NetCS (2026) also supplies fast blob resolution
from exact tree-of-blobs information; that result is distinct from arbitrary
missing-data compatibility.

## Parked: nanuq.2

The exact 2019 question compares frontier minimality with edge minimality
**among split graphs whose bounded faces are parallelograms**, and asks about
uniqueness. A hexagon can be filled by either of two three-rhombus tilings,
producing two planar partial cubes with the same six labelled frontier
vertices. That is a useful nonuniqueness witness, but the mechanism is
classical. A bare hexagon is outside the parallelogram-face comparison class
and cannot by itself refute equivalence within that class.

Related prior work includes Bao and Bereg (2009), **Counting Faces in Split
Networks**, and Spillner, Nguyen and Moulton (2012), **Constructing and Drawing
Regular Planar Split Networks**, <https://doi.org/10.1109/TCBB.2011.115>.
No new same-class minimality theorem was established in the bounded triage,
so the effort moved to the more concrete missing-data question.

## Remaining work

- Kernel compilation, Comparator, NanoDa, and independent human proof review.
- A separately kernel-checked raw graph-to-recursive-cactus dictionary.
- Exact algorithms exploiting structure beyond the general `2^n` subset DP.
- A useful complete inference system for restricted sparse data classes.
- Extensions to several anchors or genuinely semidirected constraints.
