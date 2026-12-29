"""Compare compiled Lean tables and certificates with the adjacency-list implementation."""

import json
import subprocess
from pathlib import Path

from bound import solve
from verify_bound import fixture, orders


def gene_term(g):
    if isinstance(g, str):
        return "(.tip " + json.dumps(g) + ")"
    return f"(.fork {gene_term(g[0])} {gene_term(g[1])})"


def trace_term(t):
    child = {}
    for edge in t["edges"]:
        child.setdefault(edge["from"], []).append((edge["to"], edge["path"][1:]))

    def term(i):
        u = json.dumps(t["image"][i])
        if i not in child:
            return f"(.tip {u})"
        (a, xs), (b, ys) = child[i]
        return f"(.fork {u} {json.dumps(xs)} {term(a)} {json.dumps(ys)} {term(b)})"

    return term(len(t["image"]) - 1)


def adjacency(table):
    return (
        "(fun v => match v with "
        + " ".join(f"| {json.dumps(k)} => {json.dumps(v)}" for k, v in table.items())
        + " | _ => [])"
    )


def compare():
    root = Path(__file__).resolve().parents[1] / "lean"
    src = ["import SwitchingPruning.DPDefs", "open SwitchingPruning"]
    examples = [
        fixture("network"),
        fixture("gap"),
        {"root": "a", "leaves": ["a"], "arcs": []},
    ]
    for index, example in enumerate(examples):
        order, p, c = orders(example)
        name = f"example{index}"
        r, L = json.dumps(example["root"]), json.dumps(example["leaves"])
        src.append(
            f"def {name} : Input String := ⟨{r}, {L}, {adjacency(c)}, {adjacency(p)}, {json.dumps(order)}⟩"
        )
        genes = (
            ["a", ["a", "a"]]
            if len(order) == 1
            else [
                ["a", "b"],
                ["c", "c"],
                ["b", "c"],
                ["a", ["a", "c"]],
                [["c", "b"], ["c", "a"]],
            ]
        )
        for g in genes:
            result = solve(example | {"gene": g})
            val = result["lower_bound"]
            cert = str(result["trace_certificate"]["exact"]).lower()
            src.append(f"#guard run {name} {gene_term(g)} == some ({val})")
            src.append(f"#guard certify {name} {trace_term(result['trace'])} == {cert}")
        for u, v, k in result["later_charges"]:
            src.append(f'#guard singleChild {name} "{u}" "{v}" == {k}')
    subprocess.run(
        ["lake", "env", "lean", "--stdin"],
        text=True,
        input="\n".join(src) + "\n",
        cwd=root,
        check=True,
    )
    print(
        "Lean and Python agree on removal charges, signed scores and traceback certificates."
    )


if __name__ == "__main__":
    compare()
