# Correctness of Fitch’s original reconstruction procedure

Fitch asks on p. 415 whether his procedure gives every minimum-change reconstruction and whether every reconstruction it gives is optimal. His output includes the minimum score, the attainable state set at each ancestral node, and compatibility rules for the choices at successive nodes. The model fixes a rooted binary tree, uses unit cost for each unequal-state edge at one site, and gives each tip a nonempty set of admissible states. Fitch analyzes sites independently. [Fitch (1971), pp. 407–413 and 415](https://evoluscope.fr/phylographe/biblio/Fitch1971.pdf)

Hartigan’s Theorem 2 gives the minimum score and the sets of optimal and one-above-optimal subtree states. Theorems 3 and 4 give the globally attainable states and the child states that can be used with each particular parent state. Fitch credited Hartigan’s proof in his 1987 account. Sankoff and Rousseau give the subtree-cost recurrence on p. 241 and specialize it to the unit discrete metric on pp. 242–243. The comparison below applies the recurrence to Fitch’s original rules, with cost zero for every allowed state at an ambiguous tip. [Hartigan (1973), Theorems 2–4](https://doi.org/10.2307/2529676) · [Fitch (1987), *Citation Classic*](https://garfield.library.upenn.edu/classics1987/A1987H855200001.pdf) · [Sankoff and Rousseau (1975), pp. 241–243](https://evoluscope.fr/phylographe/biblio/SankoffRousseau1975.pdf#page=2)

## Preliminary phase and minimum score

Let $D_v(s)$ be the minimum cost in the subtree at node $v$ with its state fixed at $s$. At a tip the initial cost is zero on its given state set and infinite elsewhere. This is the set-valued version of the fixed-tip initialization on p. 241 of Sankoff and Rousseau. Write $m_v=\min_s D_v(s)$ and $U_v=\{s:D_v(s)=m_v\}$. For a parent state $a$, the optimal contribution of the edge to $v$ and the subtree below it is
$$
\min_s \bigl(D_v(s)+\mathbf{1}_{s\ne a}\bigr)=m_v+\mathbf{1}_{a\notin U_v}.
$$
If $a\in U_v$, matching it costs $m_v$. Otherwise any $s\in U_v$ costs $m_v+1$, and integrality forces every other choice to cost at least that much. The costs from the two children add independently when the state at their parent is fixed.

Thus $U_v$ at an internal node consists of states occurring in the maximum number of its two child sets. This gives exactly Fitch’s nonempty-intersection rule and, when they are disjoint, his union rule. The extra cost at $v$ is zero in the intersection case and one in the union case, so the number of unions is the minimum for the whole tree. [Fitch (1971), pp. 408–409](https://evoluscope.fr/phylographe/biblio/Fitch1971.pdf#page=3)

## Final sets and permitted links

For a fixed parent state $a$, the same minimization supplies **all** optimal choices at $v$. If $a\in U_v$, the unique choice is $a$. Otherwise, every $s\in U_v$ is allowed, and keeping $s=a$ is also allowed exactly when $D_v(a)=m_v+1$. For an internal node $v$ with disjoint child sets, every state outside $U_v$ has this excess of one. For an internal node with intersecting child sets, the states with excess one are precisely those belonging to exactly one child set.

The final set at the root is its preliminary set. Let $P$ be the final set at the parent of an internal node $v$. Taking the union of the conditional choices over $a\in P$ gives $P$ if $P\subseteq U_v$ (Fitch’s steps I–II). Otherwise it gives $U_v\cup P$ at a union node (step IV), and $U_v\cup(P\cap(U_{v_1}\cup U_{v_2}))$ at an intersection node with children $v_1,v_2$ (step V). The states added by this refinement are Fitch’s parenthesized states. At an edge to $v$, link rule I forces a match when the parent state is in the preliminary set at $v$. In rule II a link may end at any surviving preliminary state, or at a parenthesized state that matches the parent. These are exactly the conditional minimizers above, restricted to the parent states attainable in an optimum. [Fitch (1971), pp. 410–413](https://evoluscope.fr/phylographe/biblio/Fitch1971.pdf#page=5)

Every global optimum starts with an optimal root state and attains the conditional minimum on each child subtree, because a suboptimal child subtree could be replaced independently with a cheaper one. Conversely, once the root state is optimal, recursively combining any conditional minimizers attains the optimal cost of each child subtree plus its incoming edge and hence the optimal total score. At an ambiguous tip, a parent state in its input set can be matched. A parent state outside that set gives unit cost with any admissible state at that tip. This establishes both directions for complete ancestral assignments, with tip states chosen within their given sets.

The inputs are sitewise allowed sets as defined on p. 407. Fitch discusses coupled codon ambiguities separately on p. 415. [Fitch (1971), pp. 407 and 415](https://evoluscope.fr/phylographe/biblio/Fitch1971.pdf)

Walter M. Fitch posed the question and gave the original rules. John A. Hartigan supplied the published minimum-mutation result. David Sankoff and Pascale Rousseau supplied the recurrence used in the source comparison. OpenAI Codex checked the correspondence and curated this record at the maintainer’s direction.
