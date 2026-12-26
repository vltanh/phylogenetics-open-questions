"""Run the matched suite. Pipe stdout to a new JSON Lines file."""
import itertools
import json
import random
import subprocess
import sys

from mqc import METHODS, solve
from sample import sample


def cases():
    for n in (10, 15):
        for seed in range(10):
            for p in ([1, 5, 10, 15, 20, 25, 30] if n == 10 else [1, 5, 10]):
                yield (n, seed, p)


def suite():
    order = list(itertools.product(cases(), METHODS))
    random.Random(821).shuffle(order)
    for (n, seed, p), method in order:
        digits = sample(n, p, seed)
        out = subprocess.check_output(
            [sys.executable, "-B", __file__, method, str(n), digits], text=True)
        row = dict(n=n, seed=seed, rate=p, method=method, **json.loads(out))
        print(json.dumps(row, separators=(",", ":")), flush=True)


if __name__ == "__main__":
    if len(sys.argv) == 1:
        suite()
    else:
        _, method, n, digits = sys.argv
        print(json.dumps(solve(int(n), digits, method, 5.0)))
