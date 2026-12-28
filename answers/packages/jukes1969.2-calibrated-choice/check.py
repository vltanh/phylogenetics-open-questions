"""Exact policy comparisons for Figure 1b of Buchfink, Reuter and Drost (2021)."""
from fractions import Fraction as F
from pathlib import Path
from zipfile import ZipFile
from xml.etree import ElementTree as XML
from hashlib import sha256
from bisect import bisect_right
import sys
import json

DIGEST = "0b8017a82d0d48c62d845b3f0e8fbb14521b3ede93527519d0ef712f0628dd62"


def worksheet(path):
    assert sha256(path.read_bytes()).hexdigest() == DIGEST
    with ZipFile(path) as book:
        strings = [node[0].text for node in XML.fromstring(book.read('xl/sharedStrings.xml'))]
        sheet = XML.fromstring(book.read('xl/worksheets/sheet2.xml')).find('{*}sheetData')
    rows = [{cell.get('r')[0]: cell[0].text for cell in row if len(cell)} for row in sheet]
    assert all(int(row.get("r")) == i for i, row in enumerate(sheet, start=1))
    data = {}
    for a, b in ('AB', 'GH', 'IJ'):
        name = strings[int(rows[0][a])].removesuffix('_Coverage')
        assert strings[int(rows[0][b])] == name + '_Errors/query'
        points = [(F(0), F(0), 0)]
        for i, row in enumerate(rows[1:], start=2):
            assert (a in row) == (b in row)
            if a in row:
                points.append((F(row[b]), F(row[a]), i))
        assert all(x >= 0 and 0 <= y <= 1 for x, y, i in points)
        data[name] = points
    return data


def hull(points):
    """Upper boundary of mixtures at a cost no larger than the budget."""
    stack = []
    for x, y, i in sorted(points, key=lambda t: (t[0], -t[1], t[2])):
        if stack and (x == stack[-1][0] or y <= stack[-1][1]):
            continue
        while len(stack) >= 2:
            a, b, _ = stack[-2]
            c, d, _ = stack[-1]
            if (d-b)*(x-c) > (y-d)*(c-a):
                break
            stack.pop()
        stack.append((x, y, i))
    return stack


def lookup(chain, b):
    j = bisect_right(chain, (b, F(2), 0))-1
    x, y, i = chain[j]
    assert x <= b
    if j == len(chain)-1:
        return y, i, i, F(0)
    z, w, k = chain[j+1]
    t = (b-x)/(z-x)
    return y+t*(w-y), i, k, t


def certificate(chain, points, b):
    v, i, j, t = lookup(chain, b)
    rows = {i: (x, y) for x, y, i in points}
    x, y = rows[i]
    u, w = rows[j]
    assert 0 <= t <= 1 and (1-t)*x+t*u <= b and (1-t)*y+t*w == v
    if i == j:
        assert all(z <= v for _, z, _ in points)
        slope = F(0)
    else:
        assert x <= b < u and y <= w
        slope = (w-y)/(u-x)
        assert all(z <= v+slope*(a-b) for a, z, _ in points)
    return dict(budget=b, value=v, rows=[i, j], mix=t, slope=slope,
                endpoints=[[x, y], [u, w]])


def compare(chain, points, other):
    gap, b, y, i = max((y-lookup(chain, x)[0], x, y, -i) for x, y, i in other)
    top = certificate(chain, points, b)
    assert y == gap+top["value"]
    rows = {i: (x, y) for x, y, i in points}
    for x, y, _ in other:
        v, a, c, t = lookup(chain, x)
        assert 0 <= t <= 1
        assert (1-t)*rows[a][0]+t*rows[c][0] <= x
        assert (1-t)*rows[a][1]+t*rows[c][1] == v
        assert y <= gap+v
    return dict(gap=gap, competitor_row=-i, competitor_value=gap+top['value'], support=top)


def analyze(data):
    result = {}
    for name, points in data.items():
        chain = hull(points)
        fixed = [certificate(chain, points, b) for b in (F(1, 100), F(1), F(10))]
        gaps = {k: compare(chain, points, w) for k, w in data.items() if k != name}
        result[name] = dict(fixed=fixed, gaps=gaps)
    return result


def rational(x):
    return f"({x})"


def rounded(q):
    n = round(10**6*q)
    assert abs(10**6*q-n) < F(1, 2)
    return n


def verify(c, competitor=None):
    b, v, t, r = (F(c[k]) for k in ("budget", "value", "mix", "slope"))
    (x, y), (z, w) = [[F(v) for v in row] for row in c["endpoints"]]
    assert r >= 0 and 0 <= t <= 1 and (1-t)*x+t*z <= b and (1-t)*y+t*w == v
    assert y == v+r*(x-b) and w == v+r*(z-b)
    assert x < b < z or (x == z and y == w and t == r == 0)
    expr = "chord " + " ".join(map(rational, (b, x, y, z, w)))
    if competitor is not None:
        expr = rational(competitor) + " - " + expr
        v = competitor - v
    return f"rounded ({expr}) {rounded(v)}", f"{rounded(v)/10**6:.6f}"


def inspect(root, data):
    lean = (root / "lean/HomologyChoice/Worksheet.lean").read_text(encoding="utf-8")
    tex = (root / "docs/paper.tex").read_text(encoding="utf-8")
    for code, (name, result) in zip("BVU", data.items(), strict=True):
        fixed, gaps = [], []
        for c in result["fixed"]:
            expr, v = verify(c)
            assert expr in lean
            fixed.append(v)
        for rival in data:
            if name == rival:
                gaps.append("0")
                continue
            g = result["gaps"][rival]
            target = F(g["competitor_value"])
            assert target-F(g["support"]["value"]) == F(g["gap"])
            expr, v = verify(g["support"], target)
            assert expr in lean
            gaps.append(v)
        for values in [fixed, gaps]:
            assert "&".join([code, *values]) in tex


if __name__ == "__main__":
    root = Path(__file__).resolve().parent
    results = json.loads((root/"results.json").read_text(encoding="utf-8"))
    inspect(root, results)
    print("The supporting segments, Lean inputs and manuscript tables agree.")
    if len(sys.argv) > 1:
        assert len(sys.argv) == 2
        checked = analyze(worksheet(Path(sys.argv[1])))
        assert json.loads(json.dumps(checked, default=str)) == results
        print("All reported policies satisfy the line and mixture comparisons.")
