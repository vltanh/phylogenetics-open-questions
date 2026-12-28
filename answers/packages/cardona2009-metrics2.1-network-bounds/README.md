# A finite formula for the nodal diameter of tree-child time-consistent networks

[Question cardona2009-metrics2.1](../../../questions/cardona2009-metrics2.1.json) · **Claimed** · **AI reviewed and Lean verified**

[Paper](docs/paper.pdf) · [TeX](docs/paper.tex) · [Proof map](docs/FORMALIZATION.md) · [Verification](docs/VERIFICATION.md)

The diameter $D_n$ in [Cardona, Llabrés, Rosselló and Valiente, Section 4, page 460](https://doi.org/10.1109/TCBB.2008.127) has an exact finite formula for every $n\ge 2$. It applies to the full nonbinary class. Each entry is the shortest distance to the **first** leaf from the least common ancestor that dominates at least one of the pair. Distances sum absolute differences over all ordered pairs.

## The formula

[Event arrays](lean/NetworkNodalBounds/Program.lean) record a distinguished line, line birth times and a bit matrix specifying the older lines feeding each birth. On $X=\{0,\ldots,n-1\}$, let $p$ range over the legal arrays of Section 2 of the paper. A [Boolean recurrence](lean/NetworkNodalBounds/Timetable.lean) gives the directed lengths $L_p(i,j)$. For $S\subseteq X^2$, sum $L_p(i,j)$ on $S$ and $2n-L_p(i,j)$ elsewhere, ignoring the diagonal. Write $w_p(S)$ for the total and $Z(S)=\sum_p B^{w_p(S)}$, with $B=2^{n^2}(n\,n^n 2^{n^2})^2+2$. Then

$$
D_n=\left\lfloor \log_B\left(\sum_{S\subseteq X^2}Z(S)Z(X^2\setminus S)\right)\right\rfloor-2n^2(n-1).
$$

The [arithmetic proof](lean/NetworkNodalBounds/Generating.lean) bounds the number of terms below the base. An equivalent [maximum over signs](lean/NetworkNodalBounds/Formula.lean) separates the choices of the networks. The direct formulas take $2^{O(n^2)}$ work. A simpler closed form and sharp asymptotic coefficient remain open.

The [uniform estimate](lean/NetworkNodalBounds/Rows.lean) gives $(4946/3375)n^3+O(n^2)$ as an upper bound. For $n\ge3$ and $m=n-1$, the [fixed-leaf binary family](lean/NetworkNodalBounds/RailReverse.lean) has diameter $2(m^3-m)/3-2(m-1)+\lfloor m^2/2\rfloor$. This gives a lower bound of $(2/3)n^3+O(n^2)$.

## Checking a maximizing pair

The [exhaustive computation](checks/events.py) gives $D_6=88$, $D_7=152$ and $D_8=242$. Binary networks attain each of these values. These evaluations are separate from Lean's proof of the formulas. The [records](checks/diameters.json) encode each birth by its time and a parent mask with bit $i$ for line $i$. Read `label_to_line` in label order starting at zero.

~~~sh
PYTHONPATH=checks python3 -B - <<'PY'
from events import flat, graph, travel_profile
from pathlib import Path
import json
row = json.loads(Path("checks/diameters.json").read_text())[-1]
n = row["leaves"]
def entries(witness):
    matrix = travel_profile(graph(witness["events"]), n)
    return flat(matrix, [line + 1 for line in witness["label_to_line"]])
x, y = map(entries, row["witness"])
value = sum(abs(a - b) for a, b in zip(x, y))
assert value == row["diameter"]
print(value)
PY
~~~

The example prints `242`. To reproduce the upper bound as well, run `python3 -B checks/events.py --check`. The [family checks](checks/verify.py) test the directed lengths and reverse orders against [stored results](checks/results.json).

[Lean project](lean/NetworkNodalBounds.lean) · [Challenge](lean/palomar/NetworkNodalBounds/Challenge.lean) · [Solution](lean/palomar/NetworkNodalBounds/Solution.lean) · [Comparator](lean/palomar/NetworkNodalBounds/comparator.json) · [Metadata](lean/palomar/NetworkNodalBounds/formalization.yaml) · [Source archive](palomar-source.tar.gz) · [Checksum](SHA256SUMS) · [License](lean/LICENSE)

Gabriel Cardona, Mercè Llabrés, Francesc Rosselló and Gabriel Valiente posed the question. The-Anh Vu-Le directed the work. OpenAI Codex assisted with the mathematics, manuscript, formalization and executable checks.
