# Minimum tree covers of binary phylogenetic networks

The minimum number of full-taxon tree embeddings that cover every arc equals the maximum of the local minima over bridge components. An inclusion-exclusion calculation over pruned switching masks gives each local minimum. At level \(r\), the value takes \(4^r\operatorname{poly}(r+1)|V|\) time and the constructive algorithm takes \(8^r\operatorname{poly}(r+1)|V|\) time. The bound of \(r+1\) embeddings is sharp. A piece with one destination has a matching algorithm and an arc antichain certificate at any level. [Manuscript](docs/paper.pdf)

Lean verifies the inclusion-exclusion count for actual pruned mask tuples and the local obstruction from two incoming arcs of a reticulation. The manuscript proves bridge gluing, feasibility from mask covers, the sharp level bound, and the chain decomposition for one-destination pieces. [Proof scope](docs/REPORT.md) · [Source archive](palomar-source.zip)

Run `python -m pip install -r checks/requirements.txt` to install the executable checker's dependency, then run `python checks/verify.py`. The solver accepts a JSON graph with a `vertices` list and a list of directed `arcs` on standard input.

```sh
python checks/cover.py <<'JSON'
{"vertices":["r","a","b"],"arcs":[["r","a"],["r","b"]]}
JSON
```
