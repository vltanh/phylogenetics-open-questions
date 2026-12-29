"""Independent arithmetic checks for the tables and the eight-leaf mixtures."""

from ast import literal_eval
from functools import cache
from math import factorial
from pathlib import Path
import re
import sys
import unittest


root = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(root))
import verify
from verify_eight import mixtures


@cache
def shapes(n, first=0):
    """Generate one ordered clade list per unlabelled binary shape."""
    if n == 1:
        return ((),)
    result = []
    for k in range(1, n // 2 + 1):
        for left in shapes(k, first):
            for right in shapes(n-k, first+k):
                profile = lambda nodes: tuple(x.bit_count() for x in nodes)
                if k == n-k and profile(left) > profile(right):
                    continue
                result.append(left + right + (((1 << n) - 1) << first,))
    return tuple(result)


def permutation(n, rank):
    if n == 0:
        return ()
    i, r = divmod(rank, factorial(n-1))
    order = permutation(n-1, r)
    return order[:i] + (n-1,) + order[i:]


def code(position):
    shape, rank = divmod(position, factorial(8))
    p = permutation(8, rank)
    return sum(1 << sum(1 << p[j] for j in verify.bits(clade))
               for clade in shapes(8)[shape])


def tree_7(source):
    """Read the ordered clades from the parenthesized topology in the table."""
    stack, order = [], []
    for token in source.strip("$"):
        if token == "(":
            stack.append(None)
        elif token == ")":
            b, a, mark = stack.pop(), stack.pop(), stack.pop()
            if mark is not None or a & b:
                raise ValueError(source)
            stack.append(a | b)
            order.append(a | b)
        elif "A" <= token <= "G":
            stack.append(1 << (ord(token) - ord("A")))
        else:
            raise ValueError(source)
    if stack != [127]:
        raise ValueError(source)
    return order[:-1]


def shape_rows():
    for line in mixtures().splitlines():
        source, n, *rest = map(int, line.split())
        if len(rest) != 2*n or not n:
            raise ValueError(line)
        yield source, list(zip(rest[::2], rest[1::2]))


class Certificates(unittest.TestCase):
    def test_lean_inputs(self):
        source = (root / "lean/WickedForests/Defs.lean").read_text()
        examples = {"sixFamily": verify.SIX_WITNESS, "sevenFamily": verify.WITNESS,
                    "eightFamily": verify.EIGHT_WITNESS}
        for name, rows in examples.items():
            data = source.split(f"def {name} : List EdgeList := ", 1)[1].split("\n\n", 1)[0]
            self.assertEqual(literal_eval(data), list(map(list, rows)))

    def test_witness_tables(self):
        source = (root / "docs/paper.tex").read_text()
        for label, sample in [("cert", verify.WITNESS), ("eight", verify.EIGHT_WITNESS)]:
            table = source.split(r"\label{tab:" + label + "}", 1)[0]
            rows = table.rsplit(r"\midrule", 1)[1].split(r"\bottomrule", 1)[0].strip().splitlines()
            self.assertEqual(len(rows), len(sample))
            for row, expected in zip(rows, sample, strict=True):
                _, a, b, *_ = [v.strip() for v in row.rstrip("\\").split("&")]
                clades = tree_7(a) if label == "cert" else literal_eval(a)
                self.assertEqual(tuple(zip(clades, literal_eval(b.strip("$")), strict=True)), expected)

    def test_mixtures(self):
        rows = list(shape_rows())
        self.assertTrue(rows)
        self.assertEqual(sum(w for w, _ in rows[0][1]), 36)
        for source in sorted({s for s, _ in rows}):
            own = code((source + 1) * factorial(8) - 1)
            constraints = [terms for s, terms in rows if s == source]
            rivals = {j: code(j) for c in constraints for w, j in c}
            self.assertNotIn(own, rivals.values())
            allowed = set(verify.bits(own))
            for gene in rivals.values():
                allowed.update(verify.bits(gene))
            counts = verify.history_counts(own, 255, allowed=allowed)
            self.assertTrue(counts)
            for terms in constraints:
                total = sum(w for w, _ in terms)
                self.assertGreater(total, 0)
                for w, j in terms:
                    self.assertGreater(w, 0)
                    self.assertTrue(any(c[rivals[j]] > c[own] for c in counts.values()))
                for c in counts.values():
                    self.assertLessEqual(sum(w*c[rivals[j]] for w, j in terms), total*c[own])

    def test_permutation_and_shapes(self):
        self.assertEqual(len(shapes(8)), 23)
        self.assertEqual(len({permutation(8, i) for i in range(factorial(8))}), factorial(8))
        for n in range(6, 9):
            for shape in shapes(n):
                self.assertEqual(len(shape), n-1)
                self.assertEqual(shape[-1], (1 << n) - 1)


if __name__ == "__main__":
    unittest.main()
