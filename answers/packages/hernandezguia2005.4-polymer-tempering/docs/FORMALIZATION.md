# Lean scope

The Lean project proves reversal of the column-edit relation, normalized Gibbs weights and stationarity of a balanced finite kernel. It proves detailed balance for the two-rung exchange and both formulas for stationary mean acceptance, with energy ties counted once.

The energy histogram has an exact first-step recurrence. Given the monotonicity of eligibility in the hotter rung, the farthest admissible grid rule reaches the last rung with a minimum-length ladder whenever an admissible ladder exists. For the synthetic two-row family, Lean proves that a first WW match must come from the gate and proves the pointwise swap acceptance bound from the alignment energy range.

The manuscript proves the slot probabilities, graph connectivity and ergodicity of scheduled rounds. It also proves stochastic ordering of the Gibbs energy laws, the continuous ladder bound, asymptotic gate rarity and the full scheduled first-exit and cold-distance lower bound. The Python checks replay exact projected energies, local and swap stationarity, the grid algorithm and finite gate examples.

Run `python3 checks/verify.py` and `python3 checks/independent.py` at the package root. In `lean/`, run `lake build`, `lake env lean scripts/Audit.lean` and `lake comparator --config=palomar/PolymerTempering/comparator.json` in a Comparator environment. The solution uses `propext`, `Quot.sound` and `Classical.choice`.
