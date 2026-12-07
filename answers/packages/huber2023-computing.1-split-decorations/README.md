# Taxon splits and local orders for network encodings

For simple unrooted binary networks of level at most two, the distinct bridge splits give a labelled tree skeleton. Each branch has a point, cycle or theta decoration. Each split carries a count of serial two-port diamonds. The code characterizes these networks and gives a rank generating function for every fixed split skeleton. Bounded generators extend the representation to higher levels and nonbinary graphs, with directions recorded for rooted networks. [Manuscript](docs/paper.pdf)

For tree-child directed networks, contract elementary paths before applying the reduced vector feasibility test of Fuentes, Moulton, Huber and Pons. The multiplicity of each vector gives the length of its elementary path on expansion. [Reduced vector test](https://arxiv.org/abs/2609.25177v1)

Lean verifies the directed bridge property, the generator bound, a path-vector recursion and exact local and two-taxon rank coefficients. The manuscript proves the encoding and multiplicity theorems. [Proof scope](docs/REPORT.md) · [Source archive](palomar-source.zip)

The split code uses bits for named taxa and the side away from taxon zero as the split key. The `nodes` map records the decorations and the `diamonds` map records nonzero serial counts.

```sh
python algorithm/splits.py decode algorithm/example.json > graph.json
python algorithm/splits.py encode graph.json
python algorithm/splits.py count algorithm/example.json --rank 6
python checks/verify.py
python checks/mu.py
```
