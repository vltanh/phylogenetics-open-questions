# A complete cut criterion for ranked anomaly admission

**Research draft.** This is a complete hand argument for the actual ranked multispecies coalescent (MSC), with one sampled lineage per species, a common coalescent clock, and all consecutive speciation intervals strictly positive. Its tree/process representation and coupling bridges are not yet separately encoded in Lean. The companion paper and Lean library identify the exact algebraic and finite-model statements that are formalized as uncompiled proof drafts.

## Result

Let a ranked binary species tree on n labeled taxa be written as its sequence of mergers from youngest to oldest. For each e=1,...,n−2, cut the species tree immediately after its first e mergers. This gives n−e ancestral populations with leaf capacities c₁,...,cₘ.

Read the first e matching mergers in their ranked order. A merger belonging to population i receives the decrement

> the number of lineages still in population i immediately before that merger, minus one.

Thus each population contributes the sequence cᵢ−1,cᵢ−2,...,1, and the cut word wₑ is the interleaving specified by the species ranking. Write it as wₑ,₁,...,wₑ,ₑ.

**Classification.** The following are equivalent:

1. Some strictly positive finite consecutive speciation intervals give an anomalous ranked gene tree.
2. Some cut word has an adjacent strict increase: wₑ,j < wₑ,j+1.
3. An adjacent exchange of two incomparable matching mergers, preserving the species tree's entire unranked labeled topology, is anomalous for some strictly positive finite intervals.

If every cut word is nonincreasing, the matching ranked tree is uniquely most probable at every strictly positive finite interval vector. More precisely, for every other ranked gene tree G and xₑ=exp(−τₑ),

Pₛ(S) − Pₛ(G) ≥ ∏ₑ₌₁ⁿ⁻² (1−xₑ) > 0.

The classification is uniform in n. It strengthens the previously sufficient condition of containing a non-maximally-probable subtree: all ancestral cuts matter, including cuts with more than two nontrivial populations.

## 1. Every feasible prefix selects a submultiset of decrements

Fix a cut with capacities c₁,...,cₘ. Its total pair-merger rate before any gene merger is

Q₀ = Σᵢ binom(cᵢ,2).

If population i has undergone dᵢ gene mergers, it has cᵢ−dᵢ lineages. Therefore

Q(d) = Σᵢ binom(cᵢ−dᵢ,2)
     = Q₀ − Σᵢ [(cᵢ−1)+(cᵢ−2)+...+(cᵢ−dᵢ)].

For a prefix with j gene mergers, Σᵢdᵢ=j. It selects j distinct tokens from the fixed multiset

D = ⊎ᵢ {cᵢ−1,cᵢ−2,...,1}.

If the matching cut word is nonincreasing, its first j entries are j largest tokens. Their sum is at least the sum of the tokens selected by any other feasible j-merger prefix. Consequently, the matching prefix minimizes Q(d) among all feasible prefixes having j mergers. This applies to every cut and every j≤e. The j=e rate is zero for every feasible prefix, so the full-prefix case causes no exception.

The requirement concerns the order of tokens, not the identities of pairs merging within a population. Each specified pair has instantaneous merger rate one.

## 2. Pointwise density domination

Consider a vector u₁<...<uₙ₋₁ of gene merger times, measured backward from the present, avoiding the finitely many speciation times. For a specified ranked labeled gene tree G, its density is zero if a specified merger joins lineages in different species populations. Otherwise its density is

f_G(u) = exp(−∫ Q_G(t;u) dt).

There are no additional pair-rate factors: each specified pair merges at rate one. The integral stops at uₙ₋₁; the survival exponent includes every interval between successive gene/species events. This is the standard finite-path exponential density; its integral over ordered times is the ranked gene-tree probability. It can also be derived directly by multiplying exponential holding densities and cancellation of total-rate factors against specified-pair choices.

Suppose G is feasible at u. During a species cut after e speciation mergers, at most e gene mergers can have occurred, since the n−e populations must each retain at least one lineage. The first j matching mergers, for j≤e, are all descendants of the first e species mergers. Hence the matching ranked gene tree is feasible at the same vector u. This gives inclusion of the rival's feasible domain in the matching domain.

At each time t, both paths have experienced the same number j of gene mergers, because their merger-time vector is the same. Section 1 shows Q_S(t;u)≤Q_G(t;u) whenever all cut words pass. Above the species root, rates are binom(n−j,2) and are identical. Thus f_S(u)≥f_G(u) pointwise, also where the rival is infeasible. Integrating proves Pₛ(S)≥Pₛ(G).

For strictness and the displayed explicit gap, restrict to the region E where exactly one gene merger occurs in each finite consecutive species interval. Inductively, when each previous merger has matched, the next species event introduces exactly one population with two gene lineages; all other populations have one. The probability of its unique merger within that interval is 1−exp(−τₑ). After that merger no further event is possible before the next species divergence. Consequently Pₛ(S and E)=∏ₑ(1−exp(−τₑ)). Every gene-time vector in E is incompatible with every G≠S. Pointwise domination on the complementary region gives the quantitative strict gap.

No assertion about a density conditioned on a high-probability event is used. All comparisons concern unconditional path densities and ordinary integrals.

## 3. A bad cut constructs an anomalous adjacent exchange

Suppose wₑ,j=a<b=wₑ,j+1. Consecutive mergers in the same cut population have decrements decreasing by one, so these two mergers occur in different populations. Their species nodes are therefore incomparable. Exchanging the adjacent ranks is a valid ranked gene tree G with exactly the same unranked labeled topology as S.

Consider a limiting species tree in which every finite interval except the e-th has length zero, and the e-th interval has infinite length. The n original lineages enter the cut populations. All e possible within-population mergers finish before the next species event. The remaining n−e lineages then enter the root population together.

For a particular ranked sequence w of the e specified within-population mergers, its probability is

R(w) = ∏ₖ₌₀ᵉ⁻¹ [Σⱼ₌ₖ₊₁ᵉ wⱼ]⁻¹.

The required subsequent ranked sequence above the root has probability

Hₙ₋ₑ = ∏ₖ₌₂ⁿ⁻ᵉ binom(k,2)⁻¹.

The two paths agree except at the rate immediately after the first swapped merger. If R is the rate immediately before these mergers, S has next rate R−a and G has next rate R−b. Both are positive and R−b<R−a. All other reciprocal-rate factors are common and positive. Therefore the boundary gap

Δ = Hₙ₋ₑ [R(w with a,b exchanged) − R(w)]

is a positive rational number. This proves a strict improvement in the limiting experiment.

## 4. Explicit finite-positive parameters

The limiting argument can be made constructive without expanding any likelihood polynomial. A bad cut forces n≥5: its increasing pair belongs to two distinct populations, one with at least two leaves and the other with at least three. For n≤4 there is no bad cut and no witness construction is needed. Let B=binom(n,2), and let Δ be the boundary gap above. Necessarily 0<Δ≤1 and n−3>0. For every interval other than e, set

x_short = 1 − Δ/[16 B(n−3)],

and for interval e set

x_long = [Δ/(8e)]ᵉ.

These are rational numbers strictly between zero and one. The corresponding lengths −log(x) are finite and strictly positive.

Couple the finite model to the limiting experiment using the same pair-merger clocks whenever their population configurations agree. First, at every time the total merger rate is at most B. Let ε=Δ/[16B(n−3)]. Since ε≤1/2, −log(1−ε)≤2ε. There are n−3 short intervals, so the probability that any merger occurs in them is at most

B(n−3)·2ε = Δ/8.

Second, the long cut has at most e merger waiting times before all cut populations have one lineage. Each waiting time, conditional on the past, is exponential with rate at least one. If their sum exceeds T, some waiting time exceeds T/e. A union bound therefore gives a completion-failure probability at most e exp(−T/e). Here T=−log(x_long), so this is Δ/8.

Off these two bad events, the finite and limiting experiments produce exactly the same ranked gene tree, including the root continuation. Thus their total-variation distance is at most Δ/4. Each individual topology probability changes by at most Δ/4. The finite rival-minus-matching probability gap is at least

Δ−2(Δ/4)=Δ/2>0.

This proves the converse with an explicit witness. In particular, no numerical optimization, branch-length search, or quantifier elimination is needed to decide anomaly admission.

## 5. Quadratic classification and witness output

Store the ranked tree by its n−1 internal nodes, ordered youngest first, and the two children of each node. Compute subtree leaf counts once. For each cut e, maintain, for each previous internal node i≤e, its ancestral population M(i,e). On adding the e-th merger, a previous population pointer changes to e precisely when it equals one of e's children. This requires O(e) updates. Set one lineage counter for every current population to its leaf count, then scan i=1,...,e, emit counter[M(i,e)]−1, and decrement that counter. A strict adjacent increase supplies the exchanged ranks immediately.

The total number of updates, emitted decrements, and comparisons is O(n²), with O(n²) storage for all cut words or O(n) working storage if only the first failure is retained. The latter streaming implementation updates the population pointer list and discards each word after inspection. Input validation from a child-pointer tree is linear; the bitmask CLI also validates literal clades.

Boundary products use O(n) rational factors after a failure is found. Each rate is an integer between 1 and B; Δ has O(n log n) bits. The displayed rational parameter vector therefore has polynomial bit length. The O(n²) statement counts integer arithmetic/comparisons, not unit-cost operations on arbitrarily long input labels. In the usual node-index representation these integers fit in O(log n) bits until the rational witness is formed.

## 6. First improvement over the NMP-subtree test

Use taxa a,b,c,d,e,f with masks 1,2,4,8,16,32. Let S have merger masks

(3,12,28,35,63) = (ab,cd,cde,abf,abcdef).

Every node is maximally probable in the 2014 sibling-interleaving sense. Nevertheless the cut after cde has populations ab,cde,f and word (1,2,1). Swapping ab and cd produces G=(12,3,28,35,63). The limiting probabilities are 1/36 and 1/24, with Δ=1/72.

At the less extreme finite parameter vector

(999/1000,999/1000,1/100,999/1000),

the exact ranked-likelihood recurrence gives the positive gap

106899598332035967659770327667 / 8000000000000000000000000000000.

The general constructive recipe instead gives x_short=51839/51840 and x_long=1/5159780352, and guarantees a gap of at least 1/144. The independent checker verifies this bound exactly.

Exhaustive labeled enumeration gives 30, 1080, and 35910 admitting rankings on five, six, and seven taxa, respectively. At six and seven taxa, 180 and 5670 of these have no NMP subtree. These finite counts are reproducibility checks of the general criterion, not the logical basis of the proof.

## Prior work and formalization boundary

Degnan, Rosenberg and Stadler (2012, DOI 10.1109/TCBB.2012.110) classified unranked shapes admitting some anomalous ranking and developed the two-population interleaving argument. Disanto and Rosenberg (2014, DOI 10.1109/TCBB.2014.2343977) counted ranked trees detected by NMP subtrees and left the complete ranked classification open. Disanto, Miglionico and Narduzzi (2019, DOI 10.1007/s00285-019-01392-x) proved that some globally most probable ranked gene tree shares the species tree's unranked topology. Our adjacent-exchange witnesses are consistent with that theorem; we do not claim that theorem as new.

The new content proposed here is the criterion over every ancestral cut, its necessity and sufficiency, the uniform strict-mode margin, and the polynomial constructive parameter output. A targeted literature search found no prior statement of this criterion; publication priority remains subject to specialist review.

Lean supplies complete uncompiled proof drafts for the weighted token-selection inequality, population-rate telescoping, density/integral monotonicity, strict adjacent-exchange algebra, analytic/error-budget steps, and the literal six-taxon finite recurrence witness. The all-n tree-to-token representation, actual species/gene path construction, and process coupling in this note remain hand proofs. No custom axioms or unproved implementation declarations stand in for them.
