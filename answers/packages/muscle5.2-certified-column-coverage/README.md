# A certified stopping rule for diversified alignment ensembles

The partial answer to `muscle5.2` concerns convergence of Muscle5 diversified ensembles.

**Status: Partial.** The stopping rule gives a bound on future column discoveries under the recorded seed law. The original question leaves “sufficient diversity” unspecified; biological correctness, posterior coverage, complete support discovery, and optimal sampling cost are not established.

## Result

Fix input sequences, a deterministic MUSCLE executable and options, four guide permutations, and the uniform positive seed domain `1..B`. A column records residue **positions**, with zero for gaps. Repeated letters at different positions remain different columns.

The controller freezes its column catalogue at each epoch and validates it using new independent seeds with replacement. Across the entire adaptive run, the probability of certifying a catalogue for which **a fresh cycle of all four guide variants has probability greater than ε of containing any unseen column** is at most δ. Every individual guide variant inherits this bound. Dependence among columns is unrestricted.

At epoch `j ≥ 1`, spend `δ/[j(j+1)]` and choose the smallest positive `m` for which `(1−ε)^m` is at most that budget. Generate `m` replicates per guide variant. Accept only when every output is contained in the frozen catalogue; otherwise add all new columns and continue. No factor of four is required in the confidence allocation. Independent seeds per guide variant form the finite seed-vector model used in Lean.

Every failed complete epoch adds a column. For input lengths `L₁,…,Lᵣ`, there are at most `U = ∏(Lᵢ+1)−1` nonempty position columns, so acceptance occurs within `U−|Seen₀|+1` complete epochs. The ambient universe can be much larger than a practical run budget. Resource exhaustion returns **inconclusive**.

The paper also constructs actual alignments of `A^L` with `A^L` that refute distribution-free guarantees from the proposed shortcuts. Each alignment has `2L−1` columns and one of `L²` distinct matched pairs. For `L≥6`, the source’s `n₂>n₁` comparison always holds after two replicates while unseen-column probability is at least `1−2/L²`. At the median-width cap it is at least `(L−1)²/L²`. Realization of this family by the MUSCLE perturbation map remains open.

The statistical tools are classical. The contribution is the precise alignment target, literal counterexamples, source-compatible controller, and Lean development. See [RESEARCH.md](RESEARCH.md) for credit and [SELECTION.md](SELECTION.md) for the older candidates excluded before selecting this row.

## Use

Python 3.10 or later; standard library only. Supply a separately installed MUSCLE5 executable.

```bash
python checks/converge.py plan --epsilon 1/5 --delta 1/20
python checks/converge.py run \
  --input sequences.fa --muscle /absolute/path/to/muscle \
  --outdir coverage-run --epsilon 1/5 --delta 1/20 \
  --seed-max 2147483647 --max-draws 10000
python checks/converge.py inspect coverage-run/ensemble.efa --input sequences.fa
```

The output directory must be new. It contains `ensemble.efa`, `report.json`, canonical `input.fa`, and a process log. The report records the input/executable hashes, fixed arguments, all sampled seeds and cache hits, frozen-batch decisions, and the scope of any certificate. Sampling uses `secrets.randbelow(B)+1`; seed zero supplies four initial training alignments only. An optional `--training-efa` supplies additional past observations. An existing EFA can be inspected descriptively but cannot certify fresh validation.

The guarantee assumes the recorded executable is deterministic for fixed input, seed, and arguments, and that external integer draws are independent and uniform. It applies only to the recorded finite seed law. It does not interpret MUSCLE’s internal perturbations as an exact biological posterior. A process, parser, or file-integrity failure clears the certificate. A draw cap that cannot accommodate the next complete batch returns `inconclusive-budget`; an epoch cap returns `inconclusive-epoch-limit`.

At the defaults `ε=0.1, δ=0.05`, epoch one needs 36 draws per guide variant, or 148 replicates including four training outputs. At `ε=0.2, δ=0.05`, it needs 17 per variant, or 72 total. The validation cost depends on the confidence budget, risk threshold, and observed failures.

## Checks and real integration

```bash
python checks/verify.py
python checks/counterexample.py
python checks/integration_check.py checks/converge.py
python lean/scripts/sync_interfaces.py --check
python checks/package.py --check
```

Exact checks cover literal columns, malformed alignments, batch sizes, finite product laws, and an adaptive rational example. The fake-engine check covers frozen updates, repeated cached draws, resource exhaustion, old-EFA inspection, and input integrity. The literal-alignment checker covers both shortcut examples.

The [archived run](checks/muscle53-report.json) and [ensemble](checks/muscle53-ensemble.efa) show the command and parser integration with the official MUSCLE 5.3 Linux binary. The [release record](checks/muscle53-release.json) gives the binary identity. Fresh runs draw new validation seeds.

## Paper, Lean, and Palomar

- `docs/paper.tex` and `docs/paper.pdf`: manuscript with complete proofs and scope limits.
- `lean/EnsembleCoverage/`: canonical probability, adaptive execution, finite termination, and literal counterexample proofs.
- `docs/paper-lean-map.json`: exact statement correspondence.
- `lean/palomar/EnsembleCoverage/`: independent `Challenge.lean`, `Solution.lean`, `comparator.json`, and v0.4 `formalization.yaml`.
- `lean/scripts/`: reproducible interface generator, target list, and axiom-audit script.
- `submission.zip`, `submission-manifest.json`, `submission.sha256`: deterministic complete preparation archive.

The [verification record](STATUS.md) gives the checked scope and separates the finite Lean probability model from the engine and runtime assumptions. The pin is Lean `v4.37.0-rc1` and Mathlib `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`.

The independent Challenge defines its own model. Solution replays the proof scripts against the same independent definitions. Definition-construction helpers remain proved in Challenge where required to define literal alignments. See [PALOMAR.md](PALOMAR.md) for submission preparation.

## Credits

The-Anh Vu-Le directed the work. OpenAI ChatGPT assisted with the mathematics, implementation, manuscript, and independent review.
