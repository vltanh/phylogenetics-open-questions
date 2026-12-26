# Formalization correspondence

The finite graph and site model in `lean/ClusterMultiplicity/Defs.lean` includes a sampled root, mandatory leaf and outdegree-one samples, arbitrary hybrid indegree, nonredundant arcs, normal paths to samples, and single-origin binary site histories. At a hybrid the Boolean inheritance rule records allowable presences and the required retention of a site's origin along an immediate edge. The manuscript identifies the SH5b parental contribution as the intersection of parental and hybrid character sets.

| Manuscript result | Lean declarations in `ClusterMultiplicity` |
| --- | --- |
| Reachability and the root cluster | `cluster_inclusion`, `root_cluster` |
| Site decoder | `site_origin`, `ancestral_state`, `site_from_observation` |
| Complete supports and marker counts | `complete_support_origin`, `markers_iff_frequency` |
| Network recovery, including sample labels | `recover_clusters`, `recover_arcs_labels` |
| Existence of a promised network exactly when the candidate passes its checks | `recognition_iff` |
| Explicit finite ambiguity for every positive threshold | `strict_threshold_sharp` |

The recognizer is specified on the subtype of threshold clusters. Its equivalence quantifies over every compatible finite realization, with the reverse direction transporting the network and sites along the cluster bijection. The manuscript supplies the running-time and pair-MRCA size analysis and the temporal example outside (A5) through (A7). The Python implementation gives executable recognition and Boolean site states.

Run `lake build` and `lake env lean scripts/Audit.lean` from `lean/`. `palomar/ClusterMultiplicity/comparator.json` lists the exported statements. The Challenge contains the statements for comparison, and the Solution imports the proved modules. Its permitted axioms are `propext`, `Quot.sound`, and `Classical.choice`.
