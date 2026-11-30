# Temporal tree-child network completion

This literature-derived result addresses Kannan and Wheeler's two catalogue
questions, kannan2014.1 and kannan2014.2. A binary temporal tree-child network
with n labelled leaves and r reticulations admits exactly k additional
reticulations for every integer k from 0 to n−2−r. A maximal network has n−2
reticulations. Deleting the new arc and suppressing its two subdivision
vertices recovers the previous network. The final graph or a compact move list
can be computed in linear time and space.

The [manuscript](docs/paper.tex) derives the result from the ranked-event
representation and gives the graph translation, local recovery, arbitrary
subset strengthening, and running-time proof. The [literature audit](LITERATURE.md)
credits the established event framework and related reversible moves.

The [Lean core](lean/TemporalCompletion/Main.lean) proves event balance, the
legal move and chain counts, and the exact augmentation and saturation
theorems for valid schedules. All eight Solution targets passed the pinned
build, local axiom audit, and Lake Comparator with the default Lean kernel.
The local Comparator run used a temporary configuration with NanoDa disabled
because nanoda_bin was unavailable. The distributed configuration enables
NanoDa. The independent Challenge has eight intentional placeholders.

The Python check reproduced 15,017 schedules and 19,136 legal graph moves,
including exact recovery by deleting the new arc and suppressing its
subdivision vertices. Run the graph checks and pinned Lean build as follows.

```sh
python3 checks/verify.py
cd lean
lake exe cache get
lake build
```
