# Recognizing hybrid vertices and their parents from character supports

Which observed taxon must be hybrid, and which sampled vertices must be its parents? The [paper](docs/paper.pdf) answers [Willson's recognition question](https://github.com/vltanh/phylogenetics-open-questions/blob/main/questions/willson2008.2.json) for binary mutation tables. The tests assume a normal network, the Simple Homoplasy Model, two parents per hybrid and a new mutation at every nonroot normal vertex. These are Willson's assumptions (A1) through (A4).

**A direct test.** Two supports cross if they intersect and neither contains the other. A hybrid exists exactly when some supports cross. Suppose the only crossing consists of the supports $\{x,p\}$ and $\{x,q\}$. If none of these labels has a private mutation, then $x$ is a hybrid with parents $p,q$. Each has $x$ as its only child. The hybrid itself may be internal.

**A terminal test.** Suppose every parent of a hybrid has a mutation originating there. Then the supports $\{x,p\}$ and $\{x,q\}$, together with equality between the nonprivate part of $M(x)$ and $M(p)\cup M(q)$, characterize a hybrid leaf with these parents, full transmission from both, and no other child of either parent. This allows a parent itself to be hybrid.

**Exact recognition.** Without the activity condition, different networks can explain the same observed table while disagreeing even on whether $x$ is hybrid. Theorem 12 decides which sampled triples are forced in all explanations. The search considers at most $\min(3k-5,k+s-2)$ vertices per network for $k\ge3$ samples and $s$ distinct nonempty character supports. It can require exponential time.

## Run the tests

Use Python 3.10 or later in this directory.

```sh
python3 -B checks/recognize.py checks/crossing.json
python3 -B checks/recognize.py --exact checks/crossing.json
```

The [example](checks/crossing.json) has the following form.

```json
{
  "genomes": {"r": [], "p": ["i"], "q": ["j"], "x": ["i", "j"]},
  "root": "r", "target": "x", "p": "p", "q": "q"
}
```

Use string labels and lists of mutated binary sites relative to the sampled root. Each sample has its own label, even when rows coincide. The default screen uses only `genomes`. Its conclusions are conditional on compatibility. The terminal output additionally requires activity.

The exact mode queries `target` with the proposed parent labels `p` and `q` over all explanations under (A1) through (A4). It returns a status and witnesses for the possible outcomes.

| Status | Meaning |
| --- | --- |
| `forced` | An explanation exists and each explanation has the specified parent pair. |
| `excluded` | An explanation exists and none has that pair. |
| `ambiguous` | Explanations exist both with and without the pair. |
| `incompatible` | No explanation exists. |

Each witness maps sampled labels to vertex indices. The remaining indices are hidden vertices. Its parent sets, genomes and origins are indexed by vertex, and `order` is a topological order.

## Known leaves and attachments

Run `python3 -B checks/solve.py checks/example.json` for a known nonroot leaf. Supply a `target` and observed `genomes`. A `pool` of sampled candidates defaults to all other labels. The forced-parent calls and candidate lists assume this pool contains every actual parent. Pair supports at a hybrid leaf may point to descendants of hidden parents.

For exact insertion, supply `backbone_genomes` for **all** vertices, `arcs` as parent-child pairs, `target` and `target_genome` for the new leaf. An optional `pool` restricts candidate attachment vertices. The backbone must already satisfy (A1) through (A4). Its parents may be hidden from the base set. The normal and hybrid candidate lists give the feasible insertions.

## Proofs and verification

The [source audit](SOURCE_AUDIT.md) locates the question and the assumptions. Consult the [TeX](docs/paper.tex), [proof map](docs/FORMALIZATION.md), [Lean project](lean/README.md) and [verification guide](VERIFICATION.md) for scope and reproduction. The [source archive](submission/palomar-submission.tar.gz) and its [checksum](submission/SHA256SUMS) package the manuscript, formal proof and checks.
