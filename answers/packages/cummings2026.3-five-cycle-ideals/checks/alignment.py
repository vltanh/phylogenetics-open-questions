"""Compare the polynomial expressions in the source, appendix and Lean definitions."""

import ast
import operator
from pathlib import Path
import re

import sympy as sp

from ideals import (COORDINATES, a, b, c, d, e, f, g, h, k, s, u, forms, graph_and_numerator,
                    known_affine_relations, common_hypersurfaces)

ROOT = Path(__file__).resolve().parents[1]
LEAN = ROOT / "lean/QuintetIdeals"
OPERATIONS = {ast.Add: operator.add, ast.Sub: operator.sub, ast.Mult: operator.mul,
              ast.Div: operator.truediv, ast.Pow: operator.pow}


def expression(source, values):
    """Read rational polynomial syntax with only the specified symbols."""
    def visit(node):
        if isinstance(node, ast.Name):
            return values[node.id]
        if isinstance(node, ast.Constant) and isinstance(node.value, int):
            return sp.Integer(node.value)
        if isinstance(node, ast.BinOp):
            return OPERATIONS[type(node.op)](visit(node.left), visit(node.right))
        if isinstance(node, ast.UnaryOp) and isinstance(node.op, ast.USub):
            return -visit(node.operand)
        if isinstance(node, ast.Tuple):
            return tuple(visit(x) for x in node.elts)
        raise ValueError(ast.dump(node))

    source = source.replace("^", "**").replace("MvPolynomial.C", "").replace(" : ℂ", "")
    return visit(ast.parse(" ".join(source.split()), mode="eval").body)


def appendix():
    text = (ROOT / "docs/paper.tex").read_text().split(r"\appendix")[1]

    def coordinate(line):
        line = line.strip().rstrip("\\.")
        line = re.sub(r"u_\{([0-9]+)\}", r"u_\1", line)
        line = re.sub(r"([0-9])\s*u_", r"\1*u_", line)
        return expression(line, {str(x): x for x in u})

    affine = re.findall(r"\\ell_[1-6]&?=([^,\\\n]+)", text)
    assert [coordinate(p) for p in affine] == known_affine_relations(0)
    for j in (0, 4, 5):
        section = text.split("Archive index " + str(j) + "}")[1].split(r"\end{align*}")[0]
        observed = re.findall(r"^([a-hk])&=(.*)$", section, re.MULTILINE)
        assert [n for n, _ in observed] == list("abcdefghk")
        assert [coordinate(z) for _, z in observed] == forms(j)


def definition(src, name):
    match = re.search(r"^def " + name + r"\b[^=\n]*:=(.*(?:\n +.*)*)", src, re.MULTILINE)
    if match is None:
        raise ValueError(name)
    return " ".join(match[1].split())


def evaluate(src, name, values):
    values = dict(values)
    body = definition(src, name)
    while body.startswith("let "):
        match = re.fullmatch(r"let (\w+) := (.*?) ((?:let |reducedMap |\(\(b\*|\(a \*).*)", body)
        if not match:
            raise ValueError(body)
        variable, value, body = match.groups()
        values[variable] = expression(value, values)
    if body.startswith("reducedMap !["):
        body = body[len("reducedMap !["):-1]
    return expression(body, values)


def check(phi):
    appendix()
    defs = (LEAN / "Defs.lean").read_text()
    graph = (LEAN / "GraphDefs.lean").read_text()
    common = (LEAN / "CommonDefs.lean").read_text()
    signs = (LEAN / "SignsDefs.lean").read_text()
    reduced = (a, b, c, d, f, k)
    values = {str(r): r for r in reduced}
    for names in (list(values), ["pb", "py", "pt", "px", "pz"]):
        for index, name in enumerate(names):
            assert definition(defs, name) == f"MvPolynomial.X {index}"
    for name in ("s", "numeratorSmall", "numeratorCubic", "numeratorT", "numeratorR"):
        values[name] = evaluate(defs, name, values)
    assert values["s"] == s
    x1, x2, x3, x4, x5 = sp.symbols("x_1:6")
    t = sp.Symbol("t_1")
    for j in (0, 4, 5):
        zs = {0: x1**6, 4: x2**6, 5: t*x1*x2}
        params = {"pb": x4, "py": (1-t)*x5, "pt": t, "px": x2 if j == 5 else x3, "pz": zs[j]}
        result = evaluate(defs, "model" + str(j), params)
        row = dict(zip(u, phi[j]))
        for r, got in zip(reduced, result, strict=True):
            assert sp.expand(got - forms(j)[COORDINATES.index(r)].xreplace(row)) == 0
        relations, num = graph_and_numerator(j)
        assert evaluate(defs, "numerator" + str(j), values) == num
        graph_rule = definition(graph, "graph5" if j == 5 else "graph04")
        substitutions = graph_rule.removeprefix("project ").split()
        for var, eq, sub in zip((e, g, h), relations, substitutions, strict=True):
            assert sp.expand(eq - var + expression(sub, values)) == 0
    F, G, H = common_hypersurfaces()
    assert sp.expand(evaluate(common, "shared4", values) - s*G) == 0
    assert sp.expand(evaluate(common, "shared5", values) - s*H) == 0
    results = evaluate(signs, "residuals",
                       {"s": s, "b": b, "t": values["numeratorT"]/s,
                        "v": values["numeratorR"]/s, "y": values["numeratorSmall"]/s,
                        "m": values["numeratorCubic"]/s, "K": k})
    for z, w in zip(results, (F, G, H), strict=True):
        assert sp.cancel(z - w) == 0
    print("PASS appendix coordinates, Lean coefficient expressions and archived maps")
