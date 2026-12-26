# Independent mathematical and source-model review

Review date: 2026-11-29. An independent research agent reviewed the definitions, proof arguments, and connection to MACSE. This is source review, not Lean compilation, kernel validation, or human peer review.

## Mathematical findings

The pair projection is explicit: a column is omitted for a pair if either member is a ghost or both members are gaps. Otherwise its event is base, left gap, or right gap. Ghost-related costs that do not depend on the entering memory may be added separately. The state being classified is the memory of the affine gap component.

1. **Private writes are valid in this model.** A column with two selected non-ghost entries and ghosts in every other row changes only the selected pair. Every other pair sees a ghost. Choosing residue/residue, residue/gap, or gap/residue writes the three respective modes. Thus concatenating private writes realizes every pair-state vector, independent of the starting state.

2. **The zero-opening quotient is exact.** A direction whose opening increment is zero is continuation-equivalent to base, even if its extension charge is positive. If the next surviving event is that direction, the old-state-dependent term is zero; any other surviving event treats both old modes identically and then resets them to the same state. Conversely, a direction with a nonzero opening increment is distinguished by one private suffix column in that direction. For nonnegative integer penalties this gives exactly `1 + indicator(leftOpen != 0) + indicator(rightOpen != 0)` classes per pair and the product across pairs.

3. **The lower bound is a continuation-memory bound.** Distinct pairwise quotient vectors have different future *incremental* costs, witnessed by a suffix acting on just one differing pair. Previous accumulated scores need not be equal. The conclusion applies to memory sufficient for all future incremental scores, or to deterministic additive-output transducers whose transition rules do not inspect an unrestricted encoded history in an accumulator. It is not an unconditional bit-complexity, runtime, or fixed-profile dynamic-programming lower bound.

4. **The nonghost boundary is exact.** For an ordinary history, record each row's last residue time, with zero for a row having no residue. Comparing two timestamps gives its pair state. When a new column arrives, rows containing residues acquire the same fresh timestamp; all other rows retain theirs. This proves the state-update invariant. Conversely, for a target timestamp vector, a finite history placing residues at the assigned times realizes its comparison vector. The Lean file `Ordinary.lean` proves both directions and rules out a directed strict three-cycle. Empty all-gap schedule columns are inert and can be discarded.

5. **Ordered-partition counting is background.** Timestamp comparisons are precisely the established ordered-partition shapes. Dean Matthew Starrett's 2008 dissertation already develops this representation; the related joint paper by Kececioglu and Starrett is *Aligning Alignments Exactly* (RECOMB 2004). The new claim under review is the independent pair-memory phenomenon caused by the explicit ghost rule and its exact degeneracy classification. `Ordinary.lean` does not formally enumerate ordered partitions or prove a formula for Fubini numbers; a numbered formal correspondence claim must not suggest otherwise.

## Source fidelity and limits

The MACSE 2011 article motivates ghosts using a partial codon opposite a ghost codon and explains the difficulty of computing gap openings and closings. It does not define the erase-if-either-is-ghost pair projection used here as a complete multiple-sequence model. Consequently:

- The result is partial theoretical progress on a stated ghost-transparent scoring model, motivated by `macse.1`.
- It does not settle exact handling of all FS+ events in Hein's combined nucleotide/amino-acid model or in current MACSE.
- Full residues opposite ghosts, and independent private-pair columns, must not be asserted to be legal in every biological codon model.
- Replacing each abstract residue by a partial codon is not by itself a fidelity proof. The same partial codon can represent FS+ against one partner and FS− against another; partial/partial columns may have different effects on amino-acid gap continuity.
- Arbitrary unrestricted histories are used for state minimality. No claim has been established that every state is reachable at one fixed pair of profile-prefix coordinates, or that a fixed-profile algorithm necessarily runs in time exponential in the number of cross-profile pairs.
- A finite-state product dynamic program is a standard construction. If supplied, its novelty should not be asserted separately from the exact state characterization.

## Formal source review

The independent file `lean/GhostMemory/Ordinary.lean` uses the actual `Cell`, `Mode`, `pairEvent`, `step`, `run`, and `initial` definitions from `Defs.lean`. Its principal targets are:

- `ordinary_step`
- `ordinary_initial_run`
- `ordinary_timeState_reachable`
- `ordinary_reachable_iff`
- `ordinary_no_strict_cycle`

The proof uses elementary constructor cases, induction on histories and schedule lengths, and arithmetic. The `Finset.le_sup` API was checked in the pinned Mathlib source. No Lean command, kernel check, runtime axiom inspection, Comparator run, or NanoDa run was performed.

The quotient and private-write proof arguments were reviewed independently from the implementation. A final source audit covered `Main.lean` and `Merge.lean`: constructor binder order follows the declared `Merges` constructors, recursion decreases the sum of the two profile lengths, and the finite cardinality arguments use existing APIs in the pinned Mathlib source. `private_charge` was made explicit about its intermediate selected summand, avoiding reliance on definitional reduction of the private-pair event. The within-profile projection proofs now name their head event and inductive constructor arguments explicitly.

`bestMerge_exact` proves both a lower bound for every legal merge and an attaining traceback for the concrete three-move recurrence; it does not assume an optimization oracle. `bestMerge_canonical` justifies identifying continuation-equivalent states. `within_left_events` and `within_right_events` show that true-gap padding preserves each within-profile projected event stream, so its cost is a constant across literal merges. The cross-profile bound therefore applies after these constants are removed, with zero penalties on within-profile pairs. The full raw model still has one coordinate per unordered pair; the cross-profile corollary is not a claim that all its states occur at a single fixed profile-prefix cell.

The `no_fixed_window` witness was strengthened to require a residue in every displayed column. Its shared suffix has a ghost in the selected pair's first row and residues in the other rows, so it is nonempty yet transparent to that pair. A private left suffix then distinguishes the histories by exactly the positive opening increment. This avoids relying on all-ghost empty columns. The supporting theorem is `run_invisible_repeat`.

No mathematical blocker was found in the stated model after these repairs. Generated submission files still require the coordinating agent's final synchronization and static checks. All Lean findings remain source-level review; compilation and kernel verification have not been performed.

## Primary references inspected

- Ranwez, Harispe, Delsuc and Douzery (2011), *MACSE: Multiple Alignment of Coding SEquences Accounting for Frameshifts and Stop Codons*, DOI <https://doi.org/10.1371/journal.pone.0022594>, especially “Model simplifications” and “Multiple alignment ...”. Primary-source searchable full text was inspected.
- Dean Matthew Starrett (2008), *Optimal Alignment of Multiple Sequence Alignments*, dissertation, author-hosted PDF <https://www.cs.arizona.edu/~kece/papers/KS03.pdf>, Chapter 5, Section 5.1 and its explicit ordered-partition shape definition. Primary-source searchable PDF text was inspected; authorship and date were separately checked against its title page by the coordinating reviewer. This is prior art for the ordinary shape representation.
- John Kececioglu and Dean Starrett (2004), *Aligning Alignments Exactly*, RECOMB, DOI <https://doi.org/10.1145/974614.974626>. This related joint paper is distinct from the dissertation linked above.

No exhaustive novelty audit or author endorsement is claimed.
