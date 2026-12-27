# A binary-digit rule for counting all \(B_1\)-maximizing trees

The paper gives the admissible root splits of maximizing shapes and a
recurrence for their exact counts at every size. It uses the
[characterization of Fischer, Hamann and Wicke](https://arxiv.org/abs/2601.15219v3)
to relate the binary grammar to all maximizers. At nine leaves the
grammar has five maximizing shapes.

- [Manuscript](docs/paper.pdf) and [TeX source](docs/paper.tex)
- [Exact split and count implementation](checks/count.py)
- [Lean theorem alignment](lean/palomar/B1Count/formalization.yaml)

To reproduce the nine-leaf count, run from the package directory.

~~~sh
python3 -c 'import sys; sys.path.insert(0, "checks"); from count import counts; print(counts(9)[9])'
~~~

Run Lake in the Lean project with its pinned toolchain.

~~~sh
cd lean
lake build
~~~

Lean proves the split count and carry criterion, the cardinality of the
unordered binary grammar, its height and score formulas, and score
attainment in the original shape model. The manuscript uses the
published maximizing-class theorem to identify all maximizers.

Research directed by The-Anh Vu-Le and developed with OpenAI Codex.
