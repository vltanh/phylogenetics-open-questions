# Verification and scope

The first rule implements the exact BUILD-based tree consensus definition named by the original authors and extends it to the full compressed 1-nested network convention. In particular, hybrid leaves require expansion before taking induced subnetworks. The implementation returns the first minimizing restricted input if a connected block needs a medoid and several tie. Taking the entire set of medoids gives the permutation-invariant mathematical correspondence.

An informative trinet with a cycle-free root and root partition 2+1 requires that the two labels retain their actual binet. A nontrivial binet cannot cross an ordinary graft. The proof passes these lower-dimensional requirements to every recursive block. A three-leaf star is outside the informative locks. The second rule caps rank at the minimum rank among the input networks. On tree profiles it therefore returns exactly the MinILC optimizers. Protecting all unanimous stars supplies a separate variant with an algorithm parameterized by disputed cells. The paper distinguishes that variant and the ordinary rule's weaker bound in the same parameter.

| Lean target | Scope |
| --- | --- |
| `projection` | Lemma 1, nested induced restriction in the fully expanded class |
| `local_exists`, `local_preserves` | Theorem 2, existence and preservation of all informative locks |
| `local_unanimous` | Theorem 2, unanimous inputs |
| `tree_build` | Theorem 2, equality with graph-based Aho construction on trees |
| `minimum_tree` | Theorem 3, equivalence with the MinILC optimization on trees |
| `bounded_extra` | Theorem 3, existence and upper bound by the number of disputed cells |
| `finite_tables` | Theorem 3, injection up to isomorphism into free-cell encodings |

The Lean graph model directly uses the canonical fully expanded networks, with unary reticulations and labelled indegree-one leaves, or an isolated root for a singleton. The compressed-to-expanded conversion and its inverse are given in the paper and in Python. Isomorphisms fix taxon labels. Dense reconstruction is a primary-source algorithm used in the proof of the time bound. The executable optimization verifier enumerates the complete finite network space for small inputs. The time bounds and the application of published NP-hardness are documented in the paper; their combinatorial content is represented by the tree specialization and table injection targets.

## Checks performed

- Tectonic compiled the four-page PDF. PDF metadata and text extraction were checked.
- The oracle generated all 1,508 compatible network encodings on four named taxa. Their expanded graphs have distinct complete trinet tables. All 18,096 nested restrictions from four labels through three labels to two agreed with direct restriction.
- All 325 unordered pairs of distinct four-taxon trees matched a separate implementation of classical triplet BUILD. In 120 network profiles, the returned graph preserved all 118 unanimous informative cells encountered. Forty additional tree profiles agreed with direct MinILC optimization; the hard-star objective was also tested.
- Both command-line solvers were exercised on the example with a reticulate leaf. The exact solver uses network enumeration and the polynomial solver uses the block rule.
- The registry metadata and static Lean source checks passed. The Challenge, library and Solution declare eight identical signatures. Eight substantive library proofs and the separate Challenge placeholders are unfinished. Lean compilation, kernel proof checking and comparator execution were deferred.
