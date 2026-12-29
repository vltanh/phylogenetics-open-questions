"""Parse and score the literal output of the Lean tree generator."""
from pathlib import Path
import subprocess

from verify import admissible, statistics, witness


def parse(s):
    def tree(i):
        if s[i] == ".":
            return (), i + 1
        assert s[i] == "("
        a, i = tree(i + 1)
        b, i = tree(i)
        assert s[i] == ")"
        return (a, b), i + 1
    t, end = tree(0)
    assert end == len(s)
    return t


def main():
    root = Path(__file__).resolve().parents[1]
    runs = subprocess.check_output(
        ["lake", "env", "lean", "--run", "scripts/Witness.lean"],
        cwd=root / "lean", text=True)
    pending = {(n, k) for n in range(66) for k in range(n + 2)}
    for line in runs.splitlines():
        n, k, count, data = line.split()
        n, k = int(n), int(k)
        pending.remove((n, k))
        assert int(count) == sum(admissible(n, j) for j in range(n))
        if admissible(n, k):
            t = parse(data)
            assert statistics(t)[:3] == (n, k, k)
            assert t == witness(n, k)
        else:
            assert data == "none"
    assert not pending
    print("Lean witnesses, rejections and counts agree with direct evaluation.")


if __name__ == "__main__":
    main()
