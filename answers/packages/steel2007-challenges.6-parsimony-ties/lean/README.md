# ParsimonyTies

This standalone Lake project accompanies the paper on decision-theoretic admissibility of maximum parsimony. Its two main theorem bodies in `ParsimonyTies/Main.lean` are `sorry`. The Challenge repeats their definitions and statements for Comparator. The Solution applies the library statements. Lean elaboration, kernel audit, Comparator and Palomar preflight are pending.

The project uses Lean and Mathlib v4.37.0-rc1 with dependency revisions in `lake-manifest.json`. From this directory, the eventual build command is `lake build`. Comparator requires `lake env lake comparator --config=palomar/ParsimonyTies/comparator.json` in a configured environment.
