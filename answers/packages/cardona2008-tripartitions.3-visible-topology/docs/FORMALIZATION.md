# Lean formalization

The model consists of a finite vertex set, a root, an arc relation, and a bijective labelling of the sinks. Path reachability includes paths of length zero. Root domination is universal membership on root paths. Each incoming arc contributes one occurrence of the head's profile.

| Manuscript statement | Lean declaration |
| --- | --- |
| Lemma 1, visible order formulas | TripartitionTopology.visible_order_formulas |
| Lemma 1, convex visible chains | TripartitionTopology.visible_class_convex_chains |
| Theorem 1, unweighted arc sets | TripartitionTopology.arc_sets_iff_quotient_iso |
| Theorem 1, unweighted arc multisets | TripartitionTopology.arc_multisets_iff_weighted_quotient_iso |

Internal reachability and domination agree on equal visible profiles. The formulas on distinct classes are independent of the representatives. The set theorem includes the root flag and the family of invisible ideals. The multiset theorem also matches every visible weight and every invisible ideal weight. The manuscript gives the reconstruction running time, and the Python checks replay its explicit graph examples.

From the package root:

    python checks/verify.py
    python checks/independent.py
    python checks/sync_palomar.py
    python checks/package.py --check
    sha256sum -c SHA256SUMS

From the Lean directory:

    lake build
    lake env lean scripts/Audit.lean

The [Comparator configuration](../lean/palomar/TripartitionTopology/comparator.json) checks Challenge and Solution signatures and permits propext, Quot.sound, and Classical.choice.
