# Formalization map

The [manuscript](paper.pdf) and [statement table](theorem-map.tsv) use the same labels. The [Challenge](../lean/palomar/CalibratedGap/Challenge.lean) imports definitions. The [Solution](../lean/palomar/CalibratedGap/Solution.lean) applies the [proof library](../lean/CalibratedGap/Main.lean). The exported declarations have namespace `CalibratedGapChallenge`. The proofs have namespace `CalibratedGap`. A result with several clauses may have several targets under one label. The [numbered proof references](paper_routes.tsv) correspond to dependencies between these groups.

## Objects and boundaries

* [Defs](../lean/CalibratedGap/Defs.lean) gives integer score differences, rooted triple counts, orbit masses, the prescribed merger integral and rational polynomials on a cube. The integer score table and the list of compatible histories are inputs. Identifying them for a particular tree, operation counts and runtime are outside the proofs.
* [ScoreDefs](../lean/CalibratedGap/ScoreDefs.lean) models finite laws, list multiplicities and product resampling. [CoinDefs](../lean/CalibratedGap/CoinDefs.lean) represents Bernoulli replicates. [RankDefs](../lean/CalibratedGap/RankDefs.lean) includes the observed score among the ranks.
* [ReportDefs](../lean/CalibratedGap/ReportDefs.lean) separates the observation law from the conditional draw. The sharp envelope permits unrestricted finite probability rows. The posterior results use a specified identity for the selected draw. They do not certify the convergence of an MCMC chain.
* [PolyDefs](../lean/CalibratedGap/PolyDefs.lean) records degree budgets and finite history sums. The grid certificates are pointwise bounds with a finite witness at every positive tolerance. The inclusive-tail theorem supplies the testing conclusion.
* [PowerDefs](../lean/CalibratedGap/PowerDefs.lean) uses the MSC advantage as its parameter. A singleton is a row with a unit entry. The exponential power guarantee concerns independent reports with a positive average advantage.

## Correspondence

| Paper label | Target | Proof module | Content |
|---|---|---|---|
| `thm:hist` | `reference_shift` | [Hist](../lean/CalibratedGap/Hist.lean) | Subtracting the reference score everywhere preserves the paired gap. |
| `thm:hist` | `nonnegativeGap` | [Hist](../lean/CalibratedGap/Hist.lean) | Restricting an exact minimization cannot improve its value. |
| `thm:hist` | `histogram_convolution` | [Hist](../lean/CalibratedGap/Hist.lean) | Integer convolution counts each occurrence in the bank. |
| `thm:hist` | `tableSize` | [Hist](../lean/CalibratedGap/Hist.lean) | The product of bank sizes counts the full list of score vectors. |
| `thm:hist` | `tableWeight` | [Hist](../lean/CalibratedGap/Hist.lean) | Aggregating equal terminal vectors counts exactly the paired draw event. |
| `lem:product` | `jointLaw` | [Product](../lean/CalibratedGap/Product.lean) | Products of normalized finite rows give a normalized law. |
| `lem:product` | `compareProduct` | [Product](../lean/CalibratedGap/Product.lean) | A one-coordinate comparison with the others fixed extends to independent products. |
| `prop:reuse` | `bitProduct` | [Reuse](../lean/CalibratedGap/Reuse.lean) | Conditional first and second moments of replicate indicators. |
| `prop:reuse` | `indicatorCovariance` | [Reuse](../lean/CalibratedGap/Reuse.lean) | Covariance between distinct resampled successes equals the bank variance of their conditional chance. |
| `prop:reuse` | `bank_reuse_variance` | [Reuse](../lean/CalibratedGap/Reuse.lean) | The unconditional variance includes a term that remains under arbitrarily many resamples. |
| `thm:impossible` | `pointMassLimit` | [Reuse](../lean/CalibratedGap/Reuse.lean) | A null allowing every point mass forces the conditional rejection chance below the nominal level. |
| `thm:level` | `composite_null_level` | [Level](../lean/CalibratedGap/Level.lean) | Every pointwise upper bound on its own inclusive null tail is a valid p-value. |
| `thm:level` | `allocatedLevel` | [Level](../lean/CalibratedGap/Level.lean) | Prespecified tests can share a level budget without independence. |
| `thm:ranks` | `exchangeableLevel` | [Ranks](../lean/CalibratedGap/Ranks.lean) | Exchangeable scores give a valid inclusive rank even in the presence of ties. |
| `thm:marginal` | `reportTail` | [Reporting](../lean/CalibratedGap/Reporting.lean) | The tail of any conditional mean is controlled by the positive part under one unconditional draw. |
| `thm:marginal` | `calibratedReport` | [Reporting](../lean/CalibratedGap/Reporting.lean) | Upper certificates for the observed threshold may select a different cutoff at every observation. |
| `thm:sharp` | `sharpTail` | [Sharp](../lean/CalibratedGap/Sharp.lean) | For a fixed marginal the cutoff envelope is attained by a binary report with unrestricted conditional laws. |
| `thm:posterior` | `posteriorMarginal` | [Reporting](../lean/CalibratedGap/Reporting.lean) | Correct posterior marginals of saved draws recover the latent distribution after averaging over data. |
| `thm:posterior` | `robustReport` | [Reporting](../lean/CalibratedGap/Reporting.lean) | A clipped likelihood ratio bound transfers a reference marginal certificate to misspecified data. |
| `thm:posterior` | `kernelMixture` | [Posterior](../lean/CalibratedGap/Posterior.lean) | Averaging conditional draws through successive finite channels agrees with composing the channels first. |
| `thm:posterior` | `kernelStationary` | [Posterior](../lean/CalibratedGap/Posterior.lean) | A posterior draw preserves its reference prior under the data-generating kernel. |
| `thm:kingman` | `prescribed_kingman_path` | [Kingman](../lean/CalibratedGap/Kingman.lean) | The mass of an ordered path of specified pair mergers is a rational polynomial in branch survival. |
| `thm:history` | `historyLaw` | [Channels](../lean/CalibratedGap/Channels.lean) | Finite histories evaluate to the sum of ordered merger masses times rational root weights. |
| `thm:history` | `historyBound` | [Channels](../lean/CalibratedGap/Channels.lean) | The coordinate degree is bounded by the rate at the maximal descendant lineage count. |
| `thm:poly` | `rewardBound` | [Channels](../lean/CalibratedGap/Channels.lean) | Rational rewards for complete genealogy tuples inherit the sum of the coordinate degree bounds. |
| `thm:poly` | `reportBound` | [Channels](../lean/CalibratedGap/Channels.lean) | Independent finite rational reporting channels preserve the same degree bounds. |
| `thm:poly` | `finite_channel_tail_polynomial` | [Channels](../lean/CalibratedGap/Channels.lean) | A common rational polynomial genealogy table gives a rational bank tail. |
| `lem:regularity` | `polyDiff` | [Grid](../lean/CalibratedGap/Grid.lean) | The coefficient modulus bounds the change on the unit cube in maximum norm. |
| `thm:grid` | `grid_upper_bound` | [Grid](../lean/CalibratedGap/Grid.lean) | Every upper bound on the grid gives a certified bound throughout the cube. |
| `thm:grid` | `gridSandwich` | [Grid](../lean/CalibratedGap/Grid.lean) | Across a finite topology set the certified maximum exceeds the supremum by at most the largest correction. |
| `thm:grid` | `gridAccuracy` | [Grid](../lean/CalibratedGap/Grid.lean) | A common finite grid resolution attains any prescribed positive uniform tolerance. |
| `cor:prior` | `priorShift` | [Posterior](../lean/CalibratedGap/Posterior.lean) | Known prior discrepancy bounds the null positive-part expectation even with an unknown shared likelihood. |
| `cor:prior` | `discrepancyGrid` | [Posterior](../lean/CalibratedGap/Posterior.lean) | The positive discrepancy can be certified on a common grid with a sum of polynomial moduli. |
| `prop:triple` | `mismatch_gap` | [Triple](../lean/CalibratedGap/Triple.lean) | On a rooted triple the paired score is the largest positive alternative count excess. |
| `prop:triple` | `triple_monotone` | [Triple](../lean/CalibratedGap/Triple.lean) | Any increasing transform of a triple gap has nonincreasing mean under transfers to the null. |
| `prop:triple` | `triple_mean_monotone` | [Triple](../lean/CalibratedGap/Triple.lean) | Expected gap decreases weakly under count transfers to label zero. |
| `prop:triple` | `meanEvidence` | [Triple](../lean/CalibratedGap/Triple.lean) | The mean gap qualifies as evidence in the permutation argument. |
| `prop:triple` | `tailEvidence` | [Triple](../lean/CalibratedGap/Triple.lean) | Every prescribed gap exceedance probability qualifies as evidence. |
| `lem:orbit` | `uniformOrbit` | [Orbit](../lean/CalibratedGap/Orbit.lean) | A symmetric mixture of the true-label laws is uniform on the orbit. |
| `lem:orbit` | `tiltLaw` | [Orbit](../lean/CalibratedGap/Orbit.lean) | The conditional null mixture is a probability law at every internal length. |
| `lem:exchange` | `oneTilt` | [Orbit](../lean/CalibratedGap/Orbit.lean) | Swapping a larger count into the null position reduces the conditional evidence. |
| `thm:tilt` | `tiltComparison` | [Level](../lean/CalibratedGap/Level.lean) | Every monotone whole-bank statistic is dominated by the uniform orbit reference. |
| `thm:tilt` | `orbit_tilt_tail` | [Level](../lean/CalibratedGap/Level.lean) | The whole-bank upper tail is bounded by the inclusive uniform permutation tail. |
| `thm:perm` | `exact_permutation_level` | [Level](../lean/CalibratedGap/Level.lean) | The exact conditional permutation test controls the null size. |
| `thm:perm` | `monte_carlo_permutation_level` | [Ranks](../lean/CalibratedGap/Ranks.lean) | Independent whole-bank reference draws give a conservative Monte Carlo test. |
| `prop:singleton` | `singletonReference` | [Singleton](../lean/CalibratedGap/Singleton.lean) | For singleton banks the exact permutation p-value is the uniform tail over label strings. |
| `prop:singleton` | `maximalMass` | [Singleton](../lean/CalibratedGap/Singleton.lean) | A maximal gap requires a unanimous nonnull report. |
| `prop:singleton` | `antiReporter` | [Singleton](../lean/CalibratedGap/Singleton.lean) | Reporting a random incorrect label is equivariant and violates the nominal level for resolved triples. |
| `prop:singleton` | `falseSingleton` | [Singleton](../lean/CalibratedGap/Singleton.lean) | One exact genealogy yields a positive score with the full discordance probability. |
| `prop:singleton` | `antiSize` | [Singleton](../lean/CalibratedGap/Singleton.lean) | An equivariant incorrect-label reporter causes actual size inflation of the permutation test. |
| `thm:retention` | `retention` | [Retention](../lean/CalibratedGap/Retention.lean) | The average true-label retention under posterior resampling dominates its reference prior mass. |
| `thm:retention` | `tripleRetain` | [Retention](../lean/CalibratedGap/Retention.lean) | Under a uniform analysis prior each null singleton retains label zero with probability at least one third. |
| `thm:draw` | `starComparison` | [Retention](../lean/CalibratedGap/Retention.lean) | Marginal upper bounds for the alternative labels suffice for uniform gap domination. |
| `thm:draw` | `mismatchComparison` | [Retention](../lean/CalibratedGap/Retention.lean) | A retention bound alone gives an envelope using the raw mismatch count under a star. |
| `lem:bounded` | `finiteMgf` | [Concentration](../lean/CalibratedGap/Concentration.lean) | The log moment generating function of a variable in the unit symmetric interval has curvature at most one. |
| `thm:bounded` | `finiteHoeffding` | [Concentration](../lean/CalibratedGap/Concentration.lean) | Independent finite variables in the unit symmetric interval have an exponential upper tail. |
| `cor:power` | `starGap` | [Power](../lean/CalibratedGap/Power.lean) | The uniform singleton reference has a union bound for its maximal count difference. |
| `cor:power` | `singletonPower` | [Power](../lean/CalibratedGap/Power.lean) | An average directional advantage gives exponential power, allowing different reporting strengths across loci. |
| `cor:power` | `speciesPower` | [Power](../lean/CalibratedGap/Power.lean) | For an exact singleton at each locus the common MSC advantage gives the exponent L times delta squared over eight. |
