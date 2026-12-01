# Source, model and priority audit

Audit date: 29 November 2026 (America/Chicago). Research status: **Partial**.

## Why this question

The repository census used main commit `0960bcc7ac47dc7e28b8be676aaefecac5665507`, 308 fetched refs, all 286 then-visible PR records, the catalogue, and relevant GDL branch contents. There were 229 theoretical rows in the requested family. Searches covered exact question IDs, author names, subject phrases, and earlier GDL work; the coordinating audit identified 24 touched IDs. No dedicated package or earlier approach to `bonizzoni2005.2` was found. A finite search is not a proof that all historical or unpublished work has been found.

The existing [PR 83](https://github.com/vltanh/phylogenetics-open-questions/pull/83) handles `bonizzoni2005.1` under the weak-map MDMT convention. Its clonal-tree result and its explicit LCA/MDMT distinction were inspected. PRs 21, 40 and 45 were screened for related GDL work. This package does not duplicate those questions or transfer an LCA theorem into their different model.

Older-looking alternatives were removed from priority when the source audit found they were already answered: the loss-attribution question `eulenstein1998.1` and the four-taxon LGT question `steel2013-identifying.1`. The selected bounded-copy question has a short exact bridge to known hardness and a useful correction to the catalogue's single-tree boundary.

## Primary literature actually checked

1. **Bonizzoni, Della Vedova, Dondi (2005)**, [DOI](https://doi.org/10.1016/j.tcs.2005.05.016). The final journal full text was not obtained. The [author-posted conference text](https://www.academia.edu/14815572/Reconciling_a_gene_tree_to_a_species_tree_under_the_duplication_cost_model), *Reconciling Gene Trees to a Species Tree* (CIAC 2003), was read for the exact definitions. Its Problem 1 defines single-tree MDP using LCA; its separate mapping section defines MDMT and MDM. The journal Section 7 question and undefined `MDT` acronym are the catalogue's supplied transcription, not independently re-transcribed from the final PDF. This is why the interpretation is explicit and overall status remains Partial.
2. **Blin, Bonizzoni, Dondi, Rizzi, Sikora (2014)**, [DOI](https://doi.org/10.1016/j.tcs.2014.02.025), [open publisher manuscript](https://boa.unimib.it/retrieve/handle/10281/59865/89489/1-s2.0-S0304397514001315-main.pdf). The full 14-page text was retrieved and the construction/definitions in Sections 2–3 checked. Theorem 1 is the credited source APX-hardness theorem. Lemma 1 proves the five trees uniquely labelled. Section 3.1 explicitly keeps scaffold labels `f_1,...,f_(|V|+1)` in every tree. Lemma 4 with `p = 0` rules out source score at most `5|V|+3|E|` on nonempty cubic graphs, because it would extract an empty vertex cover. Thus the source optimum is positive, supplying the needed first L-reduction inequality. The source problem's permissible extra species are removed by the proved score-invariance bridge.
3. **Bansal and Shamir (2011)**, [DOI](https://doi.org/10.1109/TCBB.2010.74). The primary abstract and bibliographic record were checked. This is earlier parameterized/inapproximability context for forest MDP, not the constant-copy source theorem. No claim here relies on a new proof of that paper.
4. **Lafond, Swenson, El-Mabrouk (2012)**, [open primary article](https://pmc.ncbi.nlm.nih.gov/articles/PMC3567949/), [DOI](https://doi.org/10.1186/1748-7188-7-31). Its apparent-duplication definition and the observation that child-label overlap forces duplication for every species tree were checked. That observation is credited as known; the Lean draft derives it explicitly in binary-address coordinates.

The author-publication page for Florian Sikora and later primary literature results were also searched for a subsequent single-tree, bounded-occurrence statement. Query families included the exact titles plus `single gene tree`, `bounded multiplicity`, `occurrences`, `at most five`, `two gene trees`, `four APX`, `MDT`, and the original authors. No explicit single-tree bounded-copy theorem was identified. We nevertheless describe the conclusion as a **direct consequence of 2014 literature**, not an original discovery requiring an exhaustive priority claim.

## Precisely what is established

For an overlap joining plan with `q` input trees, every species-tree score shifts by exactly `q-1`; no species, leaf occurrence, or old event is modified. Counts of apparent duplications also shift by `q-1`. If every input is uniquely labelled, multiplicity is at most `q` and the only apparent duplications are the `q-1` joining vertices.

Applying this to the published five-tree source proves the conventional single-tree threshold problem NP-complete and optimization APX-hard with both multiplicity at most five and exactly four apparent duplications. Every chosen binary backbone shape works. The same feasible species tree serves as source and target solution. All minimizers and additive errors agree, with an optimum shift of four. On positive source optima the L-reduction constants are 5 and 1. The bound on apparent duplications also excludes FPT in that count alone unless P = NP.

The program accepts a broader connected-overlap family by producing a plan and concrete shared-label witnesses. Breadth-first traversal and serialization are ordinary implementation arguments; the formal target verifies the mathematical guarantee of any overlap plan.

## Formalization boundary

The proof library starts with `Tree`, actual leaf occurrences, `ownLoc` binary root addresses, recursive longest common prefixes, and the literal LCA equality predicate. The main lemma proves the automatic event at a shared-label join. It is not an optimization theorem whose input assumes the desired objective identity.

The permitted species-code set is defined from all uniquely labelled binary species trees with exactly the specified species set. General source/target theorems quantify any domain of addresses and specialize directly to that set. The unique-label boundary witness is the input tree itself, with its leaf-address validity proved.

The unused-species bridge includes injectivity and LCP preservation of a concrete local address expansion and score invariance under arbitrary finite sequences. The identification of ordinary pruning with these expansions is stated and proved in prose. The original hardness construction, published APX-hardness, complexity classes, polynomial encoding/time accounting, BFS, and Python refinement are not asserted to be kernel-proved.

## Checks and remaining work

The independent parent-pointer LCA checker and finite optimizer pass; counts are in `checks/results.json`. The generating and coordinating agents reviewed the core LCA/composition arguments and source-family conditions. Exact source signatures, copied definitions, admission scans, official v0.4 schema, PDF layout, and archive bytes are checked by the preparation workflow.

Lean compilation, actual axiom extraction, Comparator/NanoDa and human specialist review remain pending. The allowed axioms in Comparator are a future acceptance policy, not a report from an executed axiom audit. No Palomar submission has occurred.

Open boundaries are multiplicity bounds two through four, the original source's ambiguous acronym if read as anything beyond conventional MDP, and all weak-map MDMT or other-event extensions. No root catalogue files are changed by this one-question package.
