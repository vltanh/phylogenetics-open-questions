"""Reproduce finite transfer estimates and check optional external evidence."""

import argparse
from fractions import Fraction as F
from hashlib import sha256
from itertools import product
import json
from pathlib import Path
import subprocess

from replay import row_lcs


ROOT = Path(__file__).resolve().parent
DIGEST = "16e42a929577f3078f8e44824e9aaaad0176c185af7641e28af975b0d784d4b2"


def check(condition):
    if not condition:
        raise ValueError("Verification failed")


def finite_bounds():
    # log 2 < 699/1000 by the positive series for exp(699/1000).
    t = F(699, 1000)
    check(1+t+t**2/2+t**3/6 > 2)
    r = F(429603489, 2**30)
    check(2*r > F(4, 5))
    n = 2**30
    check(30*t+F(1, n) < 21)
    bound = (2*((n-24)*r-32)-75600-F(n, 14400))/n
    check(bound > F(80005, 100000))
    N = 335544320
    check(F(N, 2561)+1 <= 2**17 and 17*t < 12)
    slope = 2*r - F(2650, N) - F(1, 10600) - F(800001, 1000000)
    surplus = slope*N-48*r-64-2560-2650*11
    check(slope > 0 and surplus > 290)
    print(f"Finite estimates under the stated drift condition: {bound}, surplus {surplus}")


def reflection():
    for n in range(1, 6):
        totals = [0]*(n+1)
        for word in product((0, 1), repeat=2*n):
            x, y = word[:n], word[n:]
            full = row_lcs(x, y)
            check(full == row_lcs([1-i for i in x], [1-i for i in y]))
            a = [row_lcs(x[:i], y[:n-i]) for i in range(n+1)]
            for i in range(n+1):
                b = row_lcs(y[n-i:][::-1], x[i:][::-1])
                check(a[i]+b <= full)
                totals[i] += a[i]-b
            for k in range(n+1):
                reps = [min(n, i+k) for i in range(0, n+1, 2*k+1)]
                check(max(a) <= k+max(a[i] for i in reps))
        check(not any(totals))
    print("Prefix, suffix, symmetry and grid checks passed.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--scalar", type=Path, help="Compiled scalar-replay.cpp")
    parser.add_argument("--checker", type=Path, help="Compiled verify24.cpp")
    parser.add_argument("--certificate", type=Path, help="Zenodo w24.ecert")
    args = parser.parse_args()
    if args.certificate and not args.checker:
        parser.error("--certificate requires --checker")
    finite_bounds()
    reflection()
    if args.scalar:
        scores = subprocess.check_output(
            [args.scalar.resolve(), ROOT/"sample.bin"], text=True)
        check(list(map(int, scores.splitlines())) ==
              json.loads((ROOT/"sample-results.json").read_text())["scores"])
        print("Full scalar scores agree.")
    if args.checker:
        cmd = [args.checker.resolve()]
        if args.certificate:
            digest = sha256()
            with args.certificate.open("rb") as data:
                while block := data.read(2**22):
                    digest.update(block)
            check(digest.hexdigest() == DIGEST)
            cmd.append(args.certificate.resolve())
        subprocess.run(cmd, check=True)
    if not args.certificate:
        print("External certificate omitted.")


if __name__ == "__main__":
    main()
