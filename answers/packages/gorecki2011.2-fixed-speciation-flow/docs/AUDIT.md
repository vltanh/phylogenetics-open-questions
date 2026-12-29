# Source, novelty, and verification audit

Audit date: 2026-11-29. This is a targeted audit, not an exhaustive novelty claim.

## Chosen source: `gorecki2011.2`

- Górecki, Burleigh and Eulenstein (2011), *Maximum likelihood models and algorithms
  for gene tree evolution with duplications and losses*,
  [DOI](https://doi.org/10.1186/1471-2105-12-S1-S15),
  [primary full text](https://pmc.ncbi.nlm.nih.gov/articles/PMC3044269/).
- Sections “Reconstruction reconciliation – MLS problem,” Algorithm DSR, and
  “Hard instances” describe event selection, filtering, duplication allocation,
  and branch and bound. The Conclusions explicitly ask to improve the prototype
  on hard instances.
- The source objective is a product of branch duplication-count probabilities.
  It is not the continuous-time birth–death probability of a gene tree.
- DrML (Górecki and Eulenstein), JCB 21(1):89–98 (2014; online 2013),
  [DOI](https://doi.org/10.1089/cmb.2013.0078),
  [full text](https://pmc.ncbi.nlm.nih.gov/articles/PMC3880059/), retains the original
  DP/validation/full-search distinction.
- [Author implementation](https://github.com/ppgorecki/DrML), inspected public
  `drml.py`: `genreconcilable` enumerates duplication allocations;
  `getdls` sends selected speciation children to opposite species daughters;
  the locking stage prevents those children crossing above their species branch.

### Strict speciation convention

The source's printed Definition 1 is abbreviated. Its DSR text explicitly says
that a proper descendant of a selected speciation has a strictly lower image.
The implementation and DLS semantics agree with that statement. The package
defines this operational model explicitly and its independent checker tests
opposite daughter routing. It does not silently solve the weaker relation that
would allow a selected speciation and a descendant duplication at the same node.

### What is new here, subject to external review

The count-preserving interval uncrossing theorem removes gene-ancestry constraints
from fixed-event count feasibility and optimization. It gives a flow replacement
for the duplication-placement stage, a `2^k poly(n,m)` exact algorithm for the
log-concave count family, and short positive/negative certificates. Hall's theorem,
marginal convex-cost expansion, and successive shortest paths are established
background, credited in the paper. No generic flow theorem is advertised as a
new phylogenetic result without the concrete source bridge.

Targeted searches included “DrML flow”, “duplication speciation fixed min-cost
flow reconciliation”, and “Górecki maximum likelihood fixed-parameter
reconciliation”, together with the original/later articles and author code.
No occurrence of this interval-uncrossing reduction was found in that search.
This does not establish that no related result exists.

## Parked source: `doyon2012.6`

- Doyon, Hamel and Chauve (2012),
  [DOI](https://doi.org/10.1109/TCBB.2011.64).
- [Author preprint](https://www.cecm.sfu.ca/~cchauve/Publications/LIRMM_RR-10002.pdf),
  especially probabilistic Recursion 1 and the final discussion.
- The exact gene-tree probability sums over reconciliations under the
  Arvestad–Lagergren–Sennblad continuous-time birth–death model. Slice-size
  probabilities `Q_x(l)`, topology/ranked-history factors `h`, and isomorphism
  multiplicities `W` prevent an immediate identification with a fixed-size
  bilinear message state. The source cites an exact marginal computation
  quadratic in gene-tree size and linear in species-tree size.
- The unresolved step is a faithful update representation that preserves all
  those weights under NNI/SPR and whose state size and update arithmetic actually
  improve the full exact recomputation. No such bound was established here.
- GeneRax and ALE perform later topology searches, but their undated or
  discretized recurrences cannot simply be substituted for this exact source
  model. We did not mark the question resolved and moved to DrML for throughput.

## Verification

- All five numbered paper theorems have precise Lean declaration correspondence.
- Challenge imports only theorem-free canonical definitions. The Solution uses
  identical theorem signatures.
- No Lean compilation, axiom execution, Comparator run, or Palomar acceptance.
- Independent source-only review by a second research agent found no flaw in
  the strict-speciation bridge, interval swap, count preservation, or preorder
  normalization. The review led to clearer zero-score output semantics and
  explicit integer validation for requested count vectors.
- Exact Python checks compare against direct DLS embeddings. The source DP1
  hard fixture is evaluated from its literal recurrence and existential `Acc`
  definition. We do not claim to have benchmarked or modified original DrML.
- Rational residual prices are checked against a network reconstructed from
  the input and assignment, not merely against a supplied edge list.
