# Choosing between compatibility, contacts and borrowing in perfect phylogenetic networks

[Paper](docs/paper.pdf) · [TeX](docs/paper.tex) · [Proof map](docs/FORMALIZATION.md) · [Verification](VERIFICATION.md)

Minimizing loan events under joint incompatibility and contact budgets recovers every Pareto-efficient triple and tests whether the separate minima coexist. A six-language example has an efficient triple (9,2,11) that every positive linear weighting misses. With unrestricted contemporary contacts, the minimum loan count on a genetic tree is the sum of the character parsimony scores above their convex minima. This bounds the contact placements needed for the search.

## Search a menu of genetic trees

```sh
python3 -B checks/frontier.py checks/example.json
```

[The example](checks/example.json) encodes the varying-tree comparison in the paper. Each pattern is a row of integers in sample order. The optional weights are positive integer multiplicities. In each tree, vertex indices start at zero. The parent of the root is itself. Each genetic parent precedes its child in the date array's time scale. The samples list identifies the leaves in pattern order. The optional allow list specifies the unordered pairs that can exchange states. Without it every pair of distinct contemporaries is eligible.

The [solver](checks/frontier.py) returns a witness for each efficient triple in the supplied menu. Each answer gives the score in the order incompatible characters, contact edges and borrowing events. It specifies the tree index, used contacts and a parent array for each pattern. Repeated copies use the same history. An empty output means no tree in the menu is feasible. To search over placements along undated edges, the paper gives a finite enumeration of topology, subdivision and date choices.

Characters are fully observed and can use different resolutions of the same contacts. Finite dated menus can restrict ancestral and terminal contacts. Arbitrary placements on reduced genetic trees allow subdivisions and contemporary tips. Terminal histories admit a component score, a smallest binary conflict at five leaves and a sharp factor of two at a two-contact minimum. Historical constraints and the choice of budgets are external inputs.

The source question is in [Nakhleh, Ringe and Warnow, Section 7](https://www.cs.rice.edu/~nakhleh/Papers/81.2nakhleh.pdf#page=27). Their Section 3 and Appendix A describe the objectives and parent substitutions.
