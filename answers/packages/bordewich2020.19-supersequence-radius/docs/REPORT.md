# Verification

The pinned Lake build and axiom audit pass for the library and Solution. Local Comparator accepts the Solution against the independent Challenge with Lean, NanoDa and verified Con-Ron. The library and Solution use only propositional extensionality, classical choice and quotient soundness.

## Scope

Lean proves the insertion search, the representative lemma, local cut calculations, alignment transport from cut certificates, bounded center search and the clique reduction including the exact optimum radius. The center sampling theorem assumes the availability of the cut certificates. Section 3 derives them and bounds the profile data on paper. The time bounds and the parameterized hardness of Clique are external to Lean. The insertion bound uses the largest individual insertion budget. The center bound allows arbitrary lengths and unit insertions, deletions and substitutions. The median parameter is the maximum distance to any input at an optimum. The hardness construction permits a growing alphabet and works with or without a radius bound on decision witnesses.

## Argument

The search preserves an embedded witness and extracts violated inputs from a failed tree. The center proof composes alignment columns and factors moved blocks through a common power. The hypothesis cuts of center_sample specifies the required decomposition. The median proof counts lost pairs and exact matches, charges private fillers to their owners, rules out invalid lengths and uses the identity of a full pairing for equal lengths.

## Manuscript and declarations

* Section 2 uses [Scan](../lean/InsertionRadius/Scan.lean), [Search](../lean/InsertionRadius/Search.lean) and [Cert](../lean/InsertionRadius/Cert.lean). The proof starts with any feasible extension and retains a child embedded in it. Failed branches supply the words of an infeasible subfamily.
* Section 3 uses [Sample](../lean/InsertionRadius/Sample.lean) for the key exclusion tree and [Cuts](../lean/InsertionRadius/Cuts.lean) for the free window, the aperiodic shift and period alignment. The [definitions](../lean/InsertionRadius/Defs.lean) describe the local certificate as a concatenation of fixed, erased and periodic spans. [Align](../lean/InsertionRadius/Align.lean) and [Slide](../lean/InsertionRadius/Slide.lean) convert that certificate to a distance bound. The paper supplies the certificate by locating the relevant intervals of an arbitrary shortest alignment. [Sync](../lean/InsertionRadius/Sync.lean) groups leading deletions with the next emission. The executable separates those moves and tries only advancing head symbols.
* Section 4 uses [Metric](../lean/InsertionRadius/Metric.lean) for increasing partial matchings and [Reward](../lean/InsertionRadius/Reward.lean) for their scores. [Grant](../lean/InsertionRadius/Grant.lean) proves inequality (1) for arbitrary candidate words. [Clique](../lean/InsertionRadius/Clique.lean) and [Strings](../lean/InsertionRadius/Strings.lean) prove the threshold equivalence, distinctness and radius statements.

The [insertion tests](../checks/verify.py) enumerate witnesses independently. The [edit tests](../checks/full_edits.py) compare banded scripts with full distance tables, try binary center families exhaustively through word length two and exercise sampling in long periodic and aperiodic regions. The graph tests evaluate the row costs directly.
