# Source scope and executed verification

Review date: December 1, 2026. Status: **Claimed**, complete finite
computational answer to the original conditional entropy question. This is
unpublished work, not a verified complete literature answer.

## Exact question and statistical input

[Ewens (1972)](https://doi.org/10.1016/0040-5809(72)90035-4),
Hypothesis Testing, pp.102–103, first conditions on the observed number
k of allelic classes to remove the nuisance mutation parameter. Equation
(30) gives the conditional composition probability proportional to
`∏1/r_i`. It then defines `x_i=r_i/(2n)` as the observed sample
frequencies and asks for the exact distribution of
`B=−∑x_i log x_i` and an exact neutrality test. The paper here denotes
the sample size `2n` by `n`. Published PDF SHA-256:
`6d295866e194b0e0b8f254acc4d1efd360df2c085548730adf339824ef3ced1c`.

Conditioning on k is therefore the source’s own setup. A demand for a
closed form, a continuous population-frequency entropy distribution, or
a polynomial-time algorithm would be a different requirement. The current
recurrences compute the complete finite conditional sample distribution,
including ties and inclusive tails, for all valid n,k.

The known conditional sampling law is credited background and is the
statistical input, not a new theorem. Lean represents its finite probability
space directly by positive ordered compositions with reciprocal-product
weights normalized by their total. It does not construct a population
process or prove the Ewens sampling formula from population genetics.

Independent uniform ordering of the classes leaves entropy unchanged. An
unordered profile with a_j classes of size j appears k!/∏a_j! times
in the composition sum. Its mass is therefore proportional to
`k!/∏(j^a_j a_j!)`, as in the independent profile checker. This avoids
treating each unordered profile as one ordered composition.

## Formal statements and proof route

All original Lean files, including 20 public/private theorem/lemma
declarations, mathematical definitions, Challenge/Solution, dependency
pins and Comparator configuration, are byte-identical to the immutable
PR #536 source. No proof repairs or new assumptions were required.
The manuscript and Lean follow the same integer-key identity, disjoint
first-part decomposition, divisibility/floor recursion, finite rejection-set
argument, exact collision and integer-quotient state bound.

| Manuscript result | Original configured targets |
|---|---|
| 1: entropy/key ordering | entropy_key, key_tail |
| 2: normalizer and positivity | exact_normalizer, total_pos |
| 3: atom and inclusive tails | exact_mass, upper_tail, lower_tail |
| 4: conservative exact test | tail_valid |
| 5: different profiles with equal entropy | collision |
| 6: reachable threshold cardinality | quotient_budget |

The formal probability is an exact rational finite sum. `tail_valid`
uses rational rejection levels, with real-valued scores. The manuscript’s
finite maximal-score proof also covers real levels; this extension is
not an additional configured target. The quotient target proves a finite
set bound for reached integer thresholds. Memoization, the Python code’s
refinement, rational arithmetic operation counts and bit complexity are
prose/implementation claims rather than Lean complexity theorems. These
boundaries do not leave part of the requested finite entropy law unanswered.

## Executed checks

The pins are Lean 4.37.0-rc1 and Mathlib
`31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. Full `lake build` and
all ten exact target axiom checks passed. Comparator accepted the ten
unchanged target types using both NanoDa and Lean default kernels. The
existing enforcing `import all` audit checked 118 library/Solution
declarations including generated/private helpers. Every declaration uses
only `propext`, `Classical.choice` and `Quot.sound`; no project axiom or
proof admission occurs outside the ten intentional Challenge holes.
`checks/kernel-verification.json` records actual build/kernel log hashes.

The full audit also generated the dependency routes saved in
`checks/proof-routes.tsv` (four columns; `-` denotes an empty field). They agree with the manuscript’s proof route:
key ordering uses the entropy identity; atom/tails use the normalizer and
key order; test validity uses total positivity; the collision uses the
entropy identity. No cited population-genetic theorem is an unproved
Lean axiom.

Independent unordered-profile enumeration reproduces every atom and both
inclusive tails through sample size 20, including every k. It confirms
the n=6,k=2 example `45/137`, `117/137`, `65/137` and the distinct-profile
collision at n=16,k=6. These are finite implementation checks; the
unbounded recurrences and identities are proved in Lean. Static checks
validate shared definitions, all ten signatures, exact pins and official
v0.4 metadata schema. The deterministic archive check compares all payload
bytes and their SHA-256/CRC values.

## Literature and duplicate screen

Ewens already supplied equation (30), noted that it determines any statistic
in principle, and computed the first two entropy moments. The present
claim is the explicit entropy-specific divisor/quotient recursion, exact
integer tie aggregation and accompanying proof. It is not a claim to
invent the conditional Ewens law or exact conditional testing generally.

[Slatkin (1994)](https://doi.org/10.1017/S0016672300032560) orders
configurations by their probability, not sample entropy. Its
[1996 correction](https://doi.org/10.1017/S0016672300034236), reviewed
directly, changes how configurations are counted in that test.
[Watterson (1978)](https://doi.org/10.1093/genetics/88.2.405) uses
homozygosity. These are credited exact/conditional testing precedents;
neither quoted test supplies this entropy-specific distribution. Searches
for Ewens/sample entropy/Shannon/information statistic/exact conditional
distribution also found entropy expectations and simulation-based
neutrally generated community comparisons, which concern different
quantities or provide simulation rather than this exact finite law. No
complete published entropy-specific recursion was located. This is a
bounded search, not proof of originality.

The imported question map associates `ewens1972.1` only with #536.
Historical selection/screening notes for this identifier do not constitute
a separate mathematical package. The raw snapshot and canonical copy are
provenance copies of one contribution. External registry acceptance and
human peer review have not occurred.
