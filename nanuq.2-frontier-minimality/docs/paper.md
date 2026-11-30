# Frontier minimality and rhombus edge minimality diverge on a five-taxon level-1 cycle

*Mathematical summary; full six-page LaTeX paper in source archive. November 30, 2026. Partial catalogue status; scoped claims pending human review.*

## Model and open question

A split graph is a connected planar outer-labelled graph whose edges are coloured by a prescribed circular split system. Deleting all edges of any colour leaves exactly two connected components, with the labelled taxa in the prescribed split. An outer-labelled graph is frontier-minimal if the outer-face boundary uses the minimum number of edges. NANUQ (Allman, Baños & Rhodes 2019, Proposition 30) proves that this minimum is `|S_c|+2|S_i|`, where `S_c` are all-compatible splits and `S_i` have at least one incompatibility. Dress–Huson's Circular Network Algorithm is known to produce edge-minimum graphs in the class whose bounded faces are split-coloured parallelograms. The article asks whether these optimality notions agree and how unique frontier-minimal realizations are.

## Theorem 1. Separation inside a level-1 cycle

Take a five-component unrooted level-1 cycle with components a,b,c,d,e and a below the hybrid node. Its four nontrivial splits are `ab|cde,abc|de,bc|ade,bcd|ae` (NANUQ Lemma 32), together with five singleton splits. All four nontrivial colours are incompatible with at least one other and all five singleton colours are compatible, so every split graph needs at least 13 frontier edges.

Write the eight core vertex split bits `(A1,A2,B2,B3)` around the boundary as `1100,1101,1111,0111,0101,0001,0000,0100`. The boundary edges have colours `B3,B2,A1,B2,A2,B3,A2,A1`. Attach taxon a to corner 0, b to corner 2, c to corner 3, d to corner 5, e to corner 6 by singleton-colour pendants. The **bare octagon** has 8+5=13 edges, one octagonal bounded face and 13-edge frontier.

Add the legitimate one-bit chords `(1,4,A1)` and `(4,7,B3)`, which divide the octagon into three quadrilaterals `(1,2,3,4), (4,5,6,7), (0,1,4,7)`. Opposite edges of each face have equal colours and the face polygons have parallel opposite sides. This **quadrangular completion** has 15 total edges, yet the same frontier.

*Proof.* Removing each boundary colour produces two connected paths with the required taxon split; each singleton colour deletes a taxon bridge. Adding a one-bit edge cannot merge opposite sides of any split, and the direct finite graph checker verifies connectedness for all nine cuts before and after filling. The explicitly supplied integer coordinates give planar embeddings without proper crossings. Both frontiers attain the source lower bound 13, while only the completion has bounded parallelogram faces. Thus frontier-minimality does not impose quadrangular optimality, even on level-1-derived splits. □

## Proposition 2. The fixed five-cycle quadrangular minimum is unique

Among simple, planar split-coordinate completions with this fixed eight-corner boundary, no extra unlabelled pendant branches and all bounded faces quadrangular, the minimum total edge count is 15 and the completion above is unique.

*Proof.* Remove five taxon pendants and write v,e,f for the disk core vertex count, edge count and bounded quadrangular face count. Euler gives `v−e+f=1`; edge incidence gives `4f=2e−8`; thus `e=2v−6≥10`. Equality permits no extra core vertex and exactly two new chords. Direct examination of all 20 nonconsecutive boundary pairs shows exactly two one-bit chords are possible: 1–4 and 4–7. Both are present in the completion. □

## Theorem 3. Nonuniqueness even among rhombus minima

Take six taxa cyclically ordered a,b,c,d,e,f, with nontrivial splits `A=bcd|aef, B=cde|abf, C=def|abc` and singleton splits. All A,B,C are pairwise incompatible; the frontier lower bound is 6+2·3=12.

Use six core corner bit vectors `000,100,110,111,011,001`. Join them in that cyclic order, with edge-colour word `A,B,C,A,B,C`, and attach six singleton pendants. The bare hexagon has 12 edges and one bounded hexagon. Exactly two absent Q3 cube points exist: `010` and `101`. Adding `010` with edges to alternating corners 0,2,4, or `101` to corners 1,3,5, gives different 15-edge three-rhombus graphs with the same 12-edge frontier and nine taxon-cut splits.

*Proof.* The core edge colours flip one bit, so for each colour deletion the remaining two side graphs are connected; direct finite checks confirm all nine colours. The planar embeddings use bit-to-plane map `s→s_A(2,0)+s_B(1,2)+s_C(−1,2)`. The two degree-three interior vertices have different boundary-labelled neighbor sets and cannot be interchanged by a label-preserving isomorphism. □

## Theorem 4. Exactly two quadrangular minima with this six-taxon boundary

In the fixed six-corner simple split-faithful planar class, every quadrangular realization has at least 15 edges total. There are exactly two edge minimizers, those in Theorem 3.

*Proof.* Deleting pendants leaves a chordless six-cycle because nonadjacent boundary cube states differ in at least two bits. A quadrangular realization therefore needs at least one interior vertex. For a core with v vertices and e edges, Euler `v−e+f=1` and `4f=2e−6` give `e=2v−5`, hence `v≥7` implies `e≥9` and total edges at least 15. Equality allows exactly one interior vertex and three incident spokes to alternating corners. Its bit state must be one of the only two missing cube points, `010` or `101`. Both work. □

## Scope and verification

Both examples satisfy the connected-colour-cut definition NANUQ gives, but the bare five octagon need not be globally cube-isometric for all *unlabelled* vertex pairs. All taxon-pair distances do agree with their split-coordinate distances. The six-taxon example is a circular split system, not asserted level-1-derived. The three-rhombus flip itself is classical; the applications and scoped fixed-boundary counts are claims requiring specialist priority review.

Exact Python checks independently reconstruct all five example graphs from literal edge tables, test each colour deletion, taxon partition, planarity using integer segments, all rhombus faces, frontier counts, and allowable one-bit chords. The 27 matching Lean/Palomar target source drafts are **not compiled or kernel verified**. The general Euler bound and published NANUQ frontier result are mathematical, not formalized targets.

**References:** Allman–Baños–Rhodes, NANUQ (2019), doi:10.1186/s13015-019-0159-2; Dress–Huson, *Constructing splits graphs* (2004), doi:10.1109/TCBB.2004.27.
