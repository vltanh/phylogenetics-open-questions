"""Check the recovery rule, the ordering convention and the JSON interface."""

from collections import Counter
from itertools import combinations, permutations
import json
from pathlib import Path
import subprocess
import sys
import unittest


root = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(root))
from recover import from_counts, recover


def clades(tree):
    if isinstance(tree, str):
        return frozenset([tree]), set()
    a, l = clades(tree[0])
    b, r = clades(tree[1])
    return a | b, l | r | {a | b}


def expected(order, singleton):
    tree = singleton if singleton else list(order[0])
    for pair in order if singleton else order[1:]:
        tree = [tree, list(pair)]
    return clades(tree)


def chain(leaves):
    tree = leaves[0]
    for leaf in leaves[1:]:
        tree = [tree, leaf]
    return tree


class Recovery(unittest.TestCase):
    def test_all_orders(self):
        pairs = [("a", "f"), ("b", "e"), ("c", "d"), ("g", "h")]
        for k in (2, 3, 4):
            for singleton in ("s", None):
                if singleton is None and k == 2:
                    continue
                labels = sorted({leaf for p in pairs[:k] for leaf in p})
                if singleton:
                    labels.append(singleton)
                for order in permutations(pairs[:k]):
                    counts = Counter({p: 1 for p in combinations(labels, 2)})
                    for i, pair in enumerate(order):
                        counts[pair] = 2+i
                    target = expected(order, singleton)
                    self.assertEqual(clades(from_counts(labels, counts)), target)
                    if singleton is None:
                        counts[order[0]] = counts[order[1]]
                        self.assertEqual(clades(from_counts(labels, counts)), target)
                    counts[order[-1]] = counts[order[-2]]
                    self.assertIsNone(from_counts(labels, counts))

    def test_json_cherries(self):
        trees = [chain("bacds")] + [chain("dcsab")] * 3
        result = ["s", ["a", "b"]]
        result = [result, ["c", "d"]]
        self.assertEqual(recover(trees), result)
        reverse = [[t[1], t[0]] for t in reversed(trees)]
        process = subprocess.run([sys.executable, "-B", str(root / "recover.py")],
                                 input=json.dumps(reverse), text=True,
                                 stdout=subprocess.PIPE, check=True)
        self.assertEqual(json.loads(process.stdout), result)
        self.assertIsNone(recover([chain("bacds"), chain("dcsab")]))
        self.assertIsNone(recover([chain("bacds"), chain("bcads")]))

    def test_tied_partner(self):
        counts = Counter({("a", "b"): 10, ("b", "s"): 10, ("c", "d"): 11})
        self.assertIsNone(from_counts("abcds", counts))

    def test_bad_input(self):
        invalid = [[], [chain("abcd")], [chain("abcdq"), chain("abcde")],
                   [chain("abcde"), chain("abcdb")], [None], [["a", "b", "c"]]]
        for trees in invalid:
            with self.assertRaises(ValueError):
                recover(trees)


if __name__ == "__main__":
    unittest.main()
