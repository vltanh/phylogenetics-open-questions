# Statement audit

| Manuscript | Draft declaration | Scope |
| --- | --- | --- |
| Proposition 1 | ClockRegionsChallenge.inverse_iff | Membership equivalence, including empty, finite and unbounded inverses. |
| Theorem 2 | ClockRegionsChallenge.eliminate_rate | The family of pairs is finite, all ages are nonnegative, and finite upper endpoints are at least the nonnegative lower endpoints. |
| After Theorem 2 | ClockRegionsChallenge.joint_membership | Exact projection on a fixed topology chart, including its closed age constraints. |
| Theorem 3 | ClockRegionsChallenge.joint_coverage | Joint coverage under marginal guarantees for the finite law of the count array. There is no independence assumption on that joint law. |

TreeChart supplies the MRCA and parent maps of a candidate topology. The mathematical claims use only those maps and the displayed age constraints, so the Lean statements accept arbitrary maps and apply in particular to every genuine chart. The main definitions include closed age constraints. A strict stratum can be intersected with the region and the same coverage claim holds when the true ages satisfy those extra strict constraints. This specialization and the linear programming algorithm are described in the manuscript.

The standalone statement uses a baseline strictly between zero and one. For a known alphabet of size s ≥ 2 the manuscript sets the baseline to 1/s. The coverage statement takes the marginal interval guarantees as hypotheses exactly as in Theorem 3. The Clopper–Pearson construction is cited for those guarantees. Its rational implementation and coverage examples are checked in Python.

Four proof holes remain in the library. They cover inverse membership, the reverse direction of rate elimination, joint membership, and joint coverage. The forward direction of rate elimination has a draft proof. The text of all four signatures was compared across the library, Challenge and Solution. Lean elaboration, kernel verification, Comparator and Palomar preflight are deferred.
