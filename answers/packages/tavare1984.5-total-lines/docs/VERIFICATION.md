# Published law, claimed extension and verification

Review date: December 1, 2026. The original total-family distribution
question has a verified **Literature/Solved** answer. The exact Wasserstein
calculation, leading coefficient and rational certified evaluator remain
our separately **Claimed** contribution.

## Exact source and primary published answer

[Tavaré (1984)](https://doi.org/10.1016/0040-5809(84)90027-3), Section 10,
p. 156, distinguishes the total number of lines in a sample from the number
of original lines, and asks for a further look related to identity by
descent. This is a neutral finite sample with both surviving reference-time
families and later mutant founders. Original PDF SHA-256:
`c311b9e93c4686227e6385e954f8e3142aa9ed11473c09b587bc4d7b3f908c7e`.
The question does not specify a polynomial-time or closed-form criterion.

The primary [Griffiths (1980) paper](https://doi.org/10.1016/0040-5809(80)90013-1),
Section 5 on pp. 48–49, was also checked in a rehosted published-paper copy.
Its K_r(t) counts surviving time-zero founders plus subsequent mutant
founders. Equations (28)–(30) give its distribution and mean, and the
following pair-identity formula is exactly the I2 expression in this
package. These are credited prior results; a new derivation does not
make the count law, finite-horizon mean or pair identity new.

[Griffiths (2006)](https://doi.org/10.1239/aap/1151337077), pp.405–406,
defines the same pair-merger rate 1 and mutation rate theta/2. On p. 417,
Equation (2.29) gives the nonmutant family-size configuration conditional
on its count; the following paragraph supplies the Ewens distribution of
the remaining mutant families and explicitly attributes (2.29) to
[Watterson (1984)](https://doi.org/10.1016/0040-5809(84)90025-X).
Summing over configurations with a given total number of occupied old and
new families yields the requested distribution. Thus the published
answer concerns the full total, not merely the original-line marginal.
The primary Griffiths PDF was read directly; the historical attribution
is also explicit in that source. At zero mutation the law reduces to
the ordinary coalescent partition; at zero time the total is n.

Here “identity” means common descent with no intervening mutation,
relative to the reference time. Distinct old founders each count even
if they have the same observed state. Recurrent state coincidences need
an observation model and are not silently identified with descent.

## Process preservation and claimed extension

Backward exploration merges active blocks at pair rate 1 and freezes a
block at its first mutation, at rate theta/2. Frozen blocks remain separate
families. The paper’s B(t) stops at one active block, whereas the published
nonmutant-line process A(t) can continue to zero. This is an intentional
auxiliary representation: freezing that final block changes its old/new
designation, but changes neither its membership nor the total partition.
It therefore preserves the total count and identity event under study;
B(t) is not substituted for A(t)’s old-family marginal.

The rank holding times have rates j(j-1+theta)/2 and independent freeze
marks theta/(j-1+theta). Conditional on stopping rank b, the total is b
plus the sum of those exited-rank marks. Sampling consistency gives the
specified-label identity event. With the same marks the finite-horizon
count dominates its infinite-horizon Ewens count, so the usual monotone
coupling attains the difference-of-means W1 lower bound. The exact finite
mixture, its leading exponential coefficient and normalized rational
Poisson truncation certificate are the new calculations claimed here.
The monotone-coupling principle, exponential races, coalescent process and
Ewens law are credited background, not claimed inventions.

The original source and primary partition literature were screened along
with exact finite-horizon count convergence and error-controlled numerical
methods. No earlier publication of the stated combined W1/coefficient
and certified-evaluation extension was located in this bounded search.
This is not proof of priority. The imported question map attaches this
question to PR 550 only; raw/canonical copies represent one contribution.
The separate Ewens conditional-entropy package addresses another question.

## Original targets, proof fidelity and formal boundary

All 13 original theorem/lemma headers, including the private affine-mark
helper, are preserved modulo one lexical spelling correction. In the
original geometric_certificate hypothesis, `0≤mass` accidentally lexed
as Mathlib’s Matroid relation `≤m` followed by `ass`. Adding whitespace
gives the sole intended `0 ≤ mass` in library, Challenge and Solution.
No mathematical assumption, model or conclusion changes. Definitions and
Comparator configuration remain byte-identical. The raw snapshot is
retained; `checks/signature-fidelity.json` records the correction and the
verified package-source hashes.

Proof repairs preserve the manuscript’s argument. Clearing an identity
after rewriting avoids an irrelevant induction dependency; restricted
product simplification retains the intended finite product; tactic
sequencing avoids running a tactic on a closed goal; the geometric-series
rewrite now receives the proved norm bound explicitly. The original
nonnegativity hypotheses are retained, including unused ones.

| Manuscript | Original configured targets |
|---|---|
| Theorem 1, finite mark/count and identity algebra | mark_pgf, identity, pair_identity |
| Theorem 2, finite coupling/mean and coefficient algebra | mean_loss, coupling_lower, monotone_coupling, mean_displacement, rate_factor, moment_closed, asymptotic_coefficient |
| Theorem 3, normalized truncation and geometric remainder bounds | mixture_error, geometric_certificate |

The Lean core is finite-law and deterministic algebra. It does not construct
the continuous-time marked coalescent, prove exponential race independence,
thinning, sample restriction, the equality of actual probability laws,
or a limit theorem for its waiting-time integral. The W1 targets prove
the finite coupling inequality and its equality under pointwise order;
they do not define the Wasserstein metric between constructed stochastic
processes. The asymptotic_coefficient target proves the telescoped
coefficient identity, rather than the asymptotic limit itself. Those
process and convergence steps are manuscript proofs using stated standard
probability inputs. The evaluator’s refinement, termination proof and
arithmetic/storage operation counts also remain paper-level arguments.
This boundary is explicit and introduces no hidden axiom or assumed
version of a desired formal conclusion.

The parameter k in moment_closed/asymptotic_coefficient represents sample
size k+2, while the mark list is in descending rank order. Once a valid
probability interpretation is needed its entries lie in [0,1]; the formal
polynomial identities hold more generally for arbitrary real entries.
The n=1, zero-mutation and zero-time cases are handled directly by the
algorithm and paper. Complexity counts arithmetic operations, not bit
operations on growing exact fractions.

## Executed verification

Pins are Lean 4.37.0-rc1 and Mathlib
`31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. The full build, all 12
target axiom checks and unchanged Comparator configuration pass with
NanoDa and Lean default kernels. The enforcing `import all` audit checks
57 library/Solution declarations including private/generated helpers and
allows only `propext`, `Quot.sound` and `Classical.choice`. Challenge alone
contains 12 intentional placeholders. The generated dependency table is
in `checks/proof-routes.tsv`; a dash marks an empty field. Measured log
hashes are in `checks/kernel-verification.json`.

The independent reference chain uses labelled active and frozen
partitions. All 128 comparisons of total distributions, specified-label
identity probabilities and exact discrete Wasserstein distances pass;
18 truncation-tolerance refinements also pass. Static checks validate
all 12 Challenge/Solution/library signatures, shared definitions, source
hashes, admission exclusion, exact pins and the official v0.4 schema.
The deterministic archive checks every byte, SHA-256 and CRC. No human
peer review or external registry acceptance is claimed.
