# Bounded-occurrence APX-completeness of MaxCL-k

[Paper](docs/paper.pdf) · [TeX](docs/paper.tex) · [Proof map](docs/FORMALIZATION.md) · [Verification](docs/VERIFICATION.md) · [Source archive](palomar-source.zip)

**Claimed.** At every fixed positive level $k$, maximizing the number of distinct displayed rooted triplets is APX-complete, even with $O(k^2)$ appearances per taxon and a one-blob optimum. This answers the positive-level question of [van Iersel, Kelk and Mnich](https://doi.org/10.1142/S0219720009004308) for general inputs. The construction is sparse.

For an arc $u \to v$ the construction takes a private sink marker $x_i$, two positive profiles of a rigid frame, and the comparison $x_i v \mid u$. If the profiles and comparison are displayed, a relation computed from the network's directed paths puts $u$ before $v$. This works across nested blobs. The optimum is $B_k m+A^*$ for $m$ arcs, $B_k$ distinct guards per arc and maximum forward score $A^*$. An order obtained from any competing network loses at most the network's additive deficit.

The one-blob optimum permits pendant trees. A simple network falls short whenever $A^*>k$.

A subcubic vertex cover instance gives a digraph of maximum total degree three. At level one each source arc gives thirteen distinct requests and each taxon occurs at most eighteen times. On the level-one instances from oriented graphs of maximum total degree three, a polynomial approximation better than $2375/2376$ by a fixed amount would imply P = NP.

## Running an example

```sh
python3 -B algorithms/transfer.py 1 '[[0,1],[1,2],[2,0]]'
python3 -B checks/check.py
```

The [example program](algorithms/transfer.py) constructs requests and a network, scores the network by switching enumeration and recovers a source order by reachability. Use `--mode shared` or `--mode linked` for the anchored variants.

## Verification boundary

The [Lean library](lean/AllLevelsAPX.lean) proves raw graph realizations, counts, frequencies, ancestor restriction, blob saturation, order recovery and the graph reductions. Upper bounds against arbitrary networks take [`FrameRigidity k`](lean/AllLevelsAPX/GeometryDefs.lean) on just the pruned frame labels. The paper derives that fact from published uniqueness and a reduction of unary vertices and small blobs. The optional component estimate uses an explicit cut assumption. The complexity arguments and published inputs are mathematical parts of the paper.

[Source conventions](docs/REPORT.md) · [Theorem table](docs/theorem-map.tsv) · [Palomar project](PALOMAR.md) · [Credits](docs/CREDITS.md)
