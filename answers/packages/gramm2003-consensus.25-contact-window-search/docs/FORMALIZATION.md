# Lean formalization

The ordered graph model represents a contact once as a pair of increasing natural-number positions. The overlap witness preserves equality and strict order between endpoint matches. Lean assumes isolate-free maps for the window theorem. The manuscript proves the isolate-removal reduction.

| Manuscript statement | Lean declaration |
| --- | --- |
| Lemma 1, exact threshold equivalence via windows | ContactWindow.overlap_iff_windows |
| Section 2, product bound on window cardinality | ContactWindow.window_card_bound |
| Lemma 2, retained slots and integral vertex covers | ContactWindow.retained_iff_cover |
| Lemma 2, fractional cover optimum | ContactWindow.slot_lp_value |
| Section 3, sparse grid with crossings and nestings | ContactWindow.grid_contacts_sparse_and_mixed |

The parameterized running time follows from the outer branch count and the cited Vertex Cover above-LP algorithm. The finite Python replay uses exhaustive Vertex Cover.

From the package root:

    python checks/verify.py
    python checks/independent.py
    python checks/sync_palomar.py
    python checks/package.py --check

From the Lean directory:

    lake build
    lake env lean scripts/Audit.lean

The [Comparator configuration](../lean/palomar/ContactWindow/comparator.json) checks statement agreement and permits only propext, Quot.sound, and Classical.choice.
