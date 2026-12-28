# Mathematical, source and package audit

Verification date: 1 December 2026 (America/Chicago).

## Source and scope

The complete local copy of Kleinman's published thesis was read directly. Definition 3.6.1, printed p.46, normalizes minimum evolution by ordinary total split weight. Conjecture 3.6.9, p.50 (PDF p.59), concerns a permutation-closed collection of circular split systems and half its minimum directed split difference. It imposes no maximality restriction. The constructed orbit satisfies those hypotheses. Its exact radius is 1/3 while the proposed value is 1/2. The strict-metric midpoint gives the same upper bound for every deterministic rule recovering the exact member of this orbit.

The source's circular-ordering background and Levy–Pachter's balanced tour averages are credited prior work. Their compatible-order guarantee is different from exact support recovery: both witness supports admit the same ordering. No published direct complete resolution of this conjecture was located in the bounded literature review. The catalogue status remains **Claimed**, since this is our complete unpublished counterexample.

## Fidelity and proof repairs

All 45 original public and private theorem statements are unchanged. Mathematical bodies in Defs.lean are unchanged; only module/export headers were added and the whole definition file remains copied into Challenge. Real-coercion repairs expose the existing finite-sum functions before applying norm_cast or rewriting symmetry. No hypothesis, model, weight convention, radius constant or conclusion was changed.

Original permutation, tour, coefficient, system and metric definitions are retained. A checked universe equality selects Mathlib's computable permutation enumeration. A checked twelve-tour table and thirty two-tour rows are derived from those definitions. Circularity and coefficient checks are split by fixed system, and all 870 ordered-pair radius certificates are checked by kernel reduction. Bounded tour membership is simplified before finite decision to avoid enumerating all subsets of 25 coordinates. A generic bit-mask composition proof and five checked star-transposition certificates prove arbitrary relabelling by permutation induction. Pendant neutrality follows from the already verified normalization identities; minimum split separation follows from the original injective equal-cardinality enumeration. These repairs package the same mathematical constructions and finite certificates.

Module/public-import/expose headers prevent recursive legacy-warning replay and preserve transparency across the linear proof chain. No native_decide, unsafe code, custom axiom, sorry or admit occurs in the solution. Eight intentional sorry placeholders occur only in the independent Challenge.

## Measured verification

| Check | Result |
|---|---|
| Pinned complete build | Passed, batch 3704; Lean v4.37.0-rc1 |
| Mathlib revision | 31ce06eaadf4a200c0e1407c5f10953cf606b8f8 |
| Original Comparator targets | All eight accepted by NanoDa and the default Lean kernel |
| Enforcing audit | 4,208 declarations; all 85 library modules and Solution imported with import all; Challenge excluded |
| Permitted dependencies | propext, Classical.choice, Quot.sound |
| Definition/signature/static checks | Passed; all original 45 theorem statements preserved |
| Exact replay | 30 systems, 12 tours, two compatible tours per system, 450 consistency checks, 870 pair certificates, 3,600 permutation/system checks |
| Boundary arithmetic | Minimum weights 1; metric separation 2/3; strict midpoint error 1/3; common global minimum score 37/4 |

The real-parameter radius characterization and positive-weight cone bound are proved generally; the weight vector and error parameters are not finite samples. The concrete information-theoretic witness uses a strict metric. Integer coefficient norms/signals 12 and 4 become 3/2 and 1/2 after the score's division by 8.

The raw source/Python checks, schema validation, rebuilt PDF and deterministic standalone archive are recorded in checks/integration-verification.json. No external Palomar registration, specialist review, source-author endorsement or proof of bibliographic priority is claimed. The larger-taxon observation remains unproved research material in RESEARCH_CHECKPOINT.md and is outside the manuscript theorem claims.
