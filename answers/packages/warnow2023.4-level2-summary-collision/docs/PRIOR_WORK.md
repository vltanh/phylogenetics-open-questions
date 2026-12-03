# Source and prior work

- Warnow, Evans and Nakhleh, §2.1 and §3.1, define bidirectional contacts
  and (Q(N_r)), and their Theorem 1 explains why QTC recovers this
  support. Theorem 2 assumes vertex-disjoint cycles of length at least
  six. Their §6, p. 12, leaves level two open under WERN 2023. Our
  examples keep the six-cycle lower bound and the bidirectional
  replacement convention. Their rooted descendant unions agree but the
  co-occurrence of clades within histories can differ.
  [WERN 2023 preprint, version 2](https://arxiv.org/abs/2306.06298v2)
- Warnow, Evans, Ringe and Nakhleh define the original language
  substitution parameters by genetic edge and character in §2.3.
  Section 4 sets the transmission probability using a contact
  direction's parameter and the character's borrowability. It also
  rules out state changes on contacts and multiple contacts at a
  vertex. Our explicit one-origin equality uses independently assigned
  gain probabilities conditional on the history. The manuscript does
  not equate this with the inherited edge-parameterized Markov model.
  [WERN 2006 author manuscript](https://www.cs.rice.edu/~nakhleh/Papers/WarnowRevComplete.pdf)
- Gambette, Berry and Paul, Definitions 3–4 and Theorem 3, use
  vertex-disjoint paths in the undirected network. Warnow et al. expressly
  distinguish that quartet set from (Q(N_r)).
  [Gambette et al.](https://doi.org/10.1142/S0219720012500047)
- Gambette and Huber, §5 and Figure 7 in the author preprint, give
  two directed simple level-two networks with equal rooted triplet
  support. This is a relevant precedent for summary ambiguity.
  Their arcs have fixed directions and their example does not establish
  equality of the rooted clade unions over bidirectional WERN switches.
  [Journal article](https://doi.org/10.1007/s00285-011-0456-y),
  [author preprint](https://arxiv.org/abs/0906.4324)
- Holtgrefe et al., Theorem 5.5(a), p. 29, give an equivalence between
  displayed-quartet equality and canonical-form equality in the outer-
  labelled planar, galled, semi-directed level-two class. That theorem
  uses fixed hybrid-parent directions and displayed trees, rather than
  selectable left-to-right and right-to-left transfer along each contact.
  It supplies neither WERN's seven-port collision nor a WERN full-law
  identifiability result.
  [Holtgrefe et al.](https://doi.org/10.1007/s11538-025-01549-4)

The catalogue, history, question-specific GitHub search, and a saved
inventory of 1,425 GitHub PR titles and bodies in all states were
searched on 3 December 2026 for `warnow2023.4` and WERN level-two
variants. No earlier package on this ID was found. The parallel
`warnow2023.2` work asks about genetic-tree estimation from a quartet
objective, whereas the present result compares two labelled level-two
scaffolds with identical summaries.

Initial searches compared rooted clade sets, complete switched-tree
families and edge-multiplicity families on simple seven-port theta
graphs. The two chosen graphs have equal clade unions and differing
tree families. A further screen did not find a common genetic-edge
single-origin fit for the explored shared-parameter cases. The
published result here is the exact summary collision, its sharp
leaf count, an explicit separating pattern, and a conditional
gain-kernel example. Equality of full WERN 2023 observable laws
remains unproved.
