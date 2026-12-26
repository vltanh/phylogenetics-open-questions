# Source and proof review

Xue, Legried and Fan, Definition 1 and Remark 1, give a binary process without an immortal link and ask whether their joint identifiability theorem persists at equal positive indel rates. The original theorem assumes a fixed nonempty root word and known interior refresh composition. Its proof identifies the scaled metric from paired length laws and the word and substitution rate from one leaf word law. Definition 1 also permits deterministic refresh, for which identifiability depends on the root word. [Published article](https://doi.org/10.1177/15578666261504447) · [Author preprint](https://arxiv.org/abs/2410.09620v2)

The moment equation on p. 15 follows directly from the state-blind length generator. At equal rates, the mean stays \(M\) and the variance is \(2Ma t\). The published Appendix Lemma 3 and the preprint's Proposition 4 have a conflicting second-moment equation that yields positive drift even from the absorbing empty word. The fixed-word argument uses the main-text equation. Thatte's covariance calculation concerns stationary TKF91 with immigration. [Thatte](https://doi.org/10.1016/j.mbs.2005.12.025)

Fan and Roch use first-symbol probabilities at multiple evolution times and a Vandermonde inverse in subcritical TKF91 with an immortal link. Xue, Legried and Fan use a corresponding off-diagonal argument without immigration. The critical finite inverse uses length-conditioned observations at one time. The single-observation consistency obstruction of Fan, Legried and Roch concerns a stationary subcritical asymptotic regime. [Prior first-symbol inverse](https://doi.org/10.1007/s11538-020-00693-3) · [Length-based consistency obstruction](https://arxiv.org/abs/2005.11625)

The regular-coordinate length and composition result contains the critical indel inverse and a separate treatment of unknown refresh composition. [Length and composition](https://github.com/vltanh/phylogenetics-open-questions/pull/206)

## Mathematical scope

- The critical generator annihilates length and maps its square to \(2an\) at length \(n\). Conditional independence and critical means turn each paired covariance into the variance at the most recent common ancestor. The recovered root-to-leaf paths glued along their shared initial depths give the rooted metric with positive edge lengths.
- Conditional on the untyped history, all nonfounder marks have the refresh law. The centered-count expectation and variance reduce to a quadratic in the strictly positive attenuation. With interior composition, the quadratic has roots of opposite signs. At deterministic refresh, a symbol outside the refresh support gives a nonzero linear coefficient; a word consisting entirely of the refresh symbol gives no substitution signal, on any leaf or jointly.
- Conditional on founder survival, direct births follow an independent Poisson process. The corresponding survivor generating function has just the single family denominator. First-nonempty-family decomposition then gives a finite polynomial in two independent linear forms. The coefficients at descendant lengths through the root length recover each ancestral position by exact change of basis. The log length generating function through order three distinguishes the equal-rate diagonal when positive rates are allowed to differ.

## Verification

The [original snapshot](https://github.com/vltanh/phylogenetics-open-questions/tree/48ee3dfd257ee997f9cd0831494474c4abbd697a/answers/packages/xue2026.3-critical-indel-identifiability) passes its exact Python checks and ZIP checksum. Its Lean build stops on missing noncomputable markers, and its Solution contains unfinished proofs.

The Python checks enumerate founder sizes and recover the finite words in rational arithmetic. The centered-count fixture checks both deterministic endpoints with and without substitution signal, and separately checks the interior formula. The length generator and a finite conditional-covariance calculation have independent checks. [Reference](../src/finite_inverse.py) · [Checks](../checks/verify.py)

[Lean](../lean/CriticalIndel/Verified.lean) proves the generator increments, moment-map injectivity, cross-moment factorization for finite conditional laws, positive attenuation uniqueness and critical position-polynomial injectivity. The continuous-time laws, observation identity, metric construction, deterministic exception and diagonal-detection application are manuscript arguments. The reproducible source archive passes the pinned axiom audit and Comparator replay in Lean, NanoDa and verified Con-Ron.
