# Research and prior-work record

Question: `cardona2014.2`, DOI <https://doi.org/10.1155/2014/254279>, Section 4.
The 2014 paper conjectures polynomial isomorphism testing for bounded hybrid
indegree without bounding tree outdegree. Its arXiv precursor is from 2009.

## Exclusion and source screen

The repository main branch at `0960bcc7ac47dc7e28b8be676aaefecac5665507` and the
available open/closed PR inventory were checked. No directory or PR for this
question was found. Other network-geometry work, including split multiplicities,
μ-fingerprints and head-move components, was excluded.

Final selection audit (29 November 2026, America/Chicago): a target-specific all-state PR
search for `cardona2014.2` returned zero prior PRs. The parallel `asano2012.2`
candidate was discarded from publication because the corresponding audit found
prior work in PR #10 (certified rectangle RF). The earlier Asano comparison
work is not counted as a new result in this batch.

Primary sources read:

1. Cardona, Llabrés, Rosselló and Valiente, 2014:
   <https://pmc.ncbi.nlm.nih.gov/articles/PMC3996867/>.
   Exact network and isomorphism conventions, source conjecture, and unrestricted
   GI-completeness. The source notes why bounded total degree is an easier case.
2. Luks, 1982, author-hosted full paper:
   <https://ix.cs.uoregon.edu/~luks/iso.pdf>.
   Section 3 Problem 3 gives the colour-automorphism algorithm for Γ_d;
   Lemmas 3.1–3.3 give the closure properties. Section 1.2 supplies standard
   generator operations. The port reduction uses these published results.
3. Kirkpatrick et al., 2012, *Comparing pedigree graphs*,
   <https://doi.org/10.1089/cmb.2011.0254>.
   Their leaf-labelled linear-time algorithm uses gender-distinguished parents.
   It is not a result for freely interchangeable bounded sets of parents.
4. Grohe and Neuen, *Isomorphism for Tournaments of Small Twin Width*,
   <https://doi.org/10.4230/LIPIcs.ICALP.2024.78>, and Arvind, Ponomarenko and Ryabov,
   <https://arxiv.org/abs/2201.12312>, were screened as related group-extension
   literature. Their stated targets are coloured tournaments; no duplicate
   resolution of the phylogenetic conjecture was identified.

Searches covered the exact source title, TSTC bounded indegree isomorphism,
rooted bounded-outdegree digraph isomorphism, and labelled pedigree comparison.
Search engines were consulted on 29 November 2026 (America/Chicago). This is a
bounded source screen, not an exhaustive novelty certification. The group
algorithm itself is classical and is not claimed as new.

## Proof route

Ordinary bounded-total-degree reduction was rejected because outgoing degrees
are unrestricted. Naive enumeration of old-neighbour subsets would create an
exponential orbit domain. Literal incoming ports avoid that issue: there are
at most d per old vertex, and target equality is a Boolean colour on pairs.

The first review identified that acting on port pairs alone can discard
old-vertex permutations with no new ports. The paper now uses the entire
old-plus-port pair domain; its diagonal makes the action faithful. The reference
backend always retained old permutations, and the Lean draft includes
`pair_action_faithful`.

The two-input argument was strengthened to allow disconnected digraphs. The
initial anchor group permits only a simultaneous exchange of all corresponding
labels; anchor reachability propagates a swap to every vertex. No root-orbit
argument for disconnected inputs is used.

## Result and open directions

**Claimed:** complete mathematical resolution of the bounded-indegree source
conjecture, including all finite leaf-labelled DAGs and reachable anchored
digraphs, automorphism generators, witnesses, coset descriptions and counts.

Still needed: independent specialist review and novelty assessment, a practical
generator-based implementation, precise dependence on d, and canonization.
General unbounded indegree and more informative biological metrics remain
outside this question's result. No external submission has been made.

## Integration review, 1 December 2026

The original 2014 PDF was read directly from the local paper library: its Section 4, page 5 conjectures polynomial isomorphism testing with globally bounded hybrid indegree and unrestricted tree outdegree. The literal port reduction addresses that scope. Luks's author-hosted paper was rechecked at Section 3.1, pp. 52–53 (Lemmas 3.1–3.3 and Problem 3); the full colour-automorphism algorithm, rather than only the bounded-total-degree corollary, is the required published background. Kirkpatrick et al., arXiv:1009.0909, Proposition 3.1, pp. 6–7 uses the female/male parent order; that linear-time special case does not establish the freely permutable-parent theorem here. Refreshed searches for the exact conjecture and bounded-indegree leaf-labelled DAG isomorphism found no complete published resolution in the sources examined. This is a bounded screen; the complete new answer remains Claimed.

All 34 original theorem headers and the comparator configuration were compared against the immutable PR archive. The pinned build and all 22 target audits pass; both Comparator kernels accept the independent Solution. Full library and Solution audits each cover 100 declarations and find only standard dependencies. Exact reference/oracle checks were rerun. Generator algorithms, stage assembly, complexity accounting and coset/counting consequences remain explicit paper arguments.
