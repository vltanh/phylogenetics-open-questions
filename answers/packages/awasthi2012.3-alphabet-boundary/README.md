# Quadratic excess for three-state phylogeny

**Partial answer to `awasthi2012.3`.** For complete unordered characters with at most three states, a deterministic polynomial algorithm achieves length $B+224q^2$ when the optimum is $B+q$ and $B$ sums the observed state counts minus one per character. For alphabet size bounded by a fixed $r\ge 3$ the bound is $B+4(r+6)(r+7)q^2$ in polynomial time when at most $O(\log(n+d+1))$ of the $d$ columns on $n$ taxa have more than three states. Unbounded alphabets preclude even constant uniform slack on perfect input unless $\mathrm P=\mathrm{NP}$.

The deterministic quadratic excess bound covers arbitrary three-state inputs and growing optimal excess. State tree enumeration extends it to a logarithmic number of larger characters at fixed alphabet size. For unbounded alphabets the hardness proof allows slack polynomial in the taxon and state counts times $d^{1-\epsilon}$ for a fixed $0<\epsilon\le 1$ when columns can repeat. The general fixed-alphabet case starting at four states remains open.

[Manuscript](docs/paper.pdf) · [TeX](docs/paper.tex) · [Construction](solve.py) · [Exact checks](check.py) · [Lean statements](lean/palomar/TernaryTree/Solution.lean)

## Why switch the centre of a character?

[Awasthi et al., Section 5](https://doi.org/10.1007/978-3-642-32512-0_3) ask for an additive approximation beyond binary characters. For a three-state character the middle state of its state tree determines which pair of splits to use. With a reference taxon fixed, some choices group both other states into a single branch. Replacing all occurrences of such a grouping by separate branches whenever possible limits the number of places where a split of an unknown optimum can cross the chosen hierarchy.

The [ternary obstruction theorem](https://doi.org/10.1137/090776305) bounds how many columns must be set aside. The remaining columns supply a hierarchy. Each edge of a minimum spanning tree on the observed residual words defines a cut. Choosing the least optimal side of every cut assigns the words consistently at the interfaces between neighbouring vertices.

## Reproduction

Use Python 3.10 or later with assertions enabled. Rows are equal-width lists of integers or strings of state symbols. Output vertices are indexed from zero. Edges have Hamming length and may have length zero. The search option enumerates state trees or an unencoded column for each character with more than three states. Its cost can grow exponentially.

```sh
echo '["000","112","211","022","110","212"]' | python3 -B solve.py
echo '["00","11","22","33","03"]' | python3 -B solve.py --search
python3 -B check.py
cd lean
lake build
lake env lean scripts/Audit.lean
```

The checks enumerate binary topologies with Fitch scoring, compare the least cuts with exhaustive port assignments, test the prescribed marks against sample trees and check replication costs. The construction uses deterministic implication closure and a tree recurrence for each cut.

## Verification

Lean verifies the separator proof from the stable choices in the two hierarchies, including the forcing argument, transfer to changes, separation of terminal ports, and the least-cut cost and consistency. It checks the packing, length, decoding and amplification estimates. The manuscript derives the hierarchy hypotheses from the algorithm and optimum, invokes the ternary obstruction and unrestricted hardness results, and supplies the spanning tour, assembly, runtime and complexity reductions.

The [Challenge](lean/palomar/TernaryTree/Challenge.lean) contains independent statement placeholders for the [comparator](lean/palomar/TernaryTree/comparator.json). The audit covers the library and Solution.

| Declaration in `TernaryTreeChallenge` | Manuscript |
|---|---|
| `exclude` | Lemma 3, exclusion of true clades and differences |
| `descend` | Lemma 3, inheritance of intersection with both parts |
| `witness` | Lemma 3, minimal witness |
| `gap_shape` | Lemma 4, a crossing difference surrounds the cut |
| `gap_hit` | Lemma 4, minimum crossing difference |
| `group_hit` | Lemma 4, exceptional subset inside a union |
| `separator` | Lemma 4, marks for a clade |
| `palette` | Corollary 5, shared exceptions across changes |
| `nested` | Lemma 6, nested least cuts |
| `separate` | Lemma 6, disjoint least cuts |
| `least_exists` | Lemma 6, existence of least cuts |
| `switch` | Lemma 2, conflict after replacing the union |
| `side` | Lemma 4, ports below a marked vertex |
| `branch` | Lemma 4, ports along a child branch |
| `disconnect` | Lemma 4, separation at the common ancestor |
| `price` | Corollary 5, cut from reachable ports |
| `channel` | Corollary 5 and Lemma 6, least cost for a binary colouring |
| `obstruction_budget` | Section 2, disjoint obstruction budget |
| `quadratic` | Theorem 1, length calculation |
| `projection` | Section 7, projection lower bound |
| `replication` | Section 7, replicated optimum |
| `threshold` | Section 7, perfect input decision |
| `amplify` | Section 7, polynomial replication factor |
| `choices` | Lemma 2, role of each selected clade |
| `blocks` | Section 7, Hamming costs by block |
| `amplify_lower` | Section 7, spanning projection cost |
| `diagonal` | Section 7, lifting a labelled tree |
| `decode` | Section 6, decoding a block of factors |
| `search_bound` | Section 6, estimate for larger characters |
