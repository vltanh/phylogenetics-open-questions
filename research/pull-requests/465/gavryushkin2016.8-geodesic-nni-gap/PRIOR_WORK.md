# Repository and primary-literature audit

Review date: 29 November 2026 (client date). Result status: **Partial**.

## Repository screening before writing

The coordinated audit checked the current question table, main-tree question directories, available branch/history evidence, and all-state exact-ID PR search. No earlier question-specific attempt was found for `gavryushkin2016.8`. A fresh all-state search for `"gavryushkin2016.8"` during packaging again returned no matches. A fresh topic query `"NNI" "geodesic"` returned PR 208, an exact discrete-coalescent algorithm that explicitly excludes continuous real-time t-space geodesics. Compact reproducible query results are in `checks/repository-audit.json`.

Adjacent work was excluded: PR 208 DCT distances; PR 244 discrete L1 limit; existing BHV mean/median/bound/PCA and tropical questions; and currently coordinated questions `.2`, `.4`, `.6`, `.7`. Our question was untouched when selected. PR 307, the contemporaneous `.4` apartment-geodesic result, supplies the related spectral method and is explicitly credited, not concealed as independent prior absence. Its special case is proved here without a code or proof import.

## Published results that already answer part of the landscape

1. Gavryushkin–Drummond 2016, DOI [10.1016/j.jtbi.2016.05.001](https://doi.org/10.1016/j.jtbi.2016.05.001), final [arXiv:1410.3544v5](https://arxiv.org/abs/1410.3544v5), discussion after Theorem 13: a ten-leaf continuous t-geodesic/ordinary-NNI mismatch. This is the exact original further-work motivation, not a new observation.
2. Collienne–Gavryushkin 2021, DOI [10.1007/s00285-021-01567-5](https://doi.org/10.1007/s00285-021-01567-5), Corollary 1: **the same reversed caterpillar family** and its RNNI distance choose(n−1,2). The family and discrete quadratic theorem are answered in literature. We do not claim them as new.
3. Collienne–Elmes–Fischer–Bryant–Gavryushkin 2021, DOI [10.1007/s00285-021-01685-0](https://doi.org/10.1007/s00285-021-01685-0), Theorem 4 and Corollary 2: general caterpillar RNNI inversion formula and an efficient distance computation. This is a discrete rank metric; it does not by itself certify the continuous Euclidean path for given real divergence times.
4. Gavryushkin–Whidden–Matsen 2018, DOI [10.1007/s00285-017-1167-9](https://doi.org/10.1007/s00285-017-1167-9), Example 2: fixed-size ordinary-NNI caterpillar nonconvexity. Publication appeared online in 2017.
5. Grindstaff–Hoekzema 2026, [arXiv:2604.05056v2](https://arxiv.org/html/2604.05056v2), Sections 2.2 and 4.3: nested tree-space metrics use tau/sigma inter-event lengths. They are not the original Euclidean absolute-time t-metric used here.

## Search strategy and conclusion

Primary-source search families included: `"t-space" "geodesic" "caterpillar" inversion`; `"geodesic" "NNI" "quadratic" caterpillar`; `"ultrametric" "geodesic" "shortest NNI"`; `"RNNI" "NNI" "ratio"`; `"RNNI" "NNI" "quadratic" "linear"`; `"caterpillar" "NNI" reversed`; `"NNI" "2n-5"`; and leaf-swap/transposition terminology. The original, RNNI, DCT, discrete-time-tree and nested-space primary texts were inspected around the relevant results.

No matching theorem for the **unique continuous Euclidean t-geodesic, generic real endpoint times, exact quadratic itinerary, and linear ordinary-NNI endpoint bound** was identified. This is a bounded research audit, not a proof of publication priority. The strongest proposed new result is the robust arbitrary-n continuous bridge and ratio theorem, together with a matching-order upper bound for every generic pair sharing a supporting taxon tree, including every caterpillar-to-arbitrary-tree pair. The shared-hierarchy separation argument and its supporting-tree extension are included in the mathematical and source review. The general original question remains open outside the stated family.
