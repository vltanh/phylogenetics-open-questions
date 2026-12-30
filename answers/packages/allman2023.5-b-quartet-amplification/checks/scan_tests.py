"""Exercise packed closure, Boolean products, optimal seeds and loss of a bridge."""

from argparse import ArgumentParser
from fractions import Fraction
from itertools import combinations, product
from math import comb, prod
from pathlib import Path
from random import Random
import subprocess

from closure import b_closure, synchronous_closure, quartet
from packed import packed_closure, design, product_pass, solve


def row_string(rows):
    return " ".join(",".join(map(str, q)) for q in rows) or "_"


def split_table(qs, codes):
    table = {}
    lines = []
    for q, value in zip(qs, codes, strict=True):
        left = frozenset((q[0], q[1 + value % 3]))
        right = frozenset(q) - left
        table[q] = frozenset((left, right))
        lines.append([*sorted(left), *sorted(right)])
    return table.__getitem__, row_string(lines)


def compare(taxa, table, seeds, width, splits=None):
    known, rounds = synchronous_closure(taxa, seeds, table)
    actual, info = packed_closure(sorted(seeds), table, width, trace=True)
    active = sorted({x for q in seeds for x in q})
    chunks = [active[j:j+width] for j in range(0, len(active), width)]
    assert actual == known
    assert info["probes"] == 4 * len(known) * len(chunks)
    assert info["reports"] <= 12 * (len(known) - len(seeds))
    assert len(known) == len(info["order"]) and known == set(info["order"])
    assert info["table_queries"] == comb(len(active), 4) - len(seeds)
    if splits is None:
        return
    first = product_pass(taxa, seeds, table)
    current, passes = set(seeds), 0
    while True:
        next_ = product_pass(taxa, current, table)
        if next_ == current:
            break
        passes += 1
        current = next_
        assert current <= known
    assert rounds <= passes <= 2*rounds and current == known
    extra, calls = design(taxa, 3, table)
    assert len(set(extra)) == len(taxa)-3
    assert all({0, 1} <= set(q) for q in extra)
    assert calls == comb(len(taxa)-2, 2)
    assert len(packed_closure(extra, table, width)[0]) == comb(len(taxa), 4)
    return "|".join([str(len(taxa)), splits, row_string(sorted(seeds)), row_string(chunks),
                     row_string(info["order"]), row_string(sorted(first)), row_string(extra),
                     str(info["probes"]), str(info["reports"])]) + "\n"


def growth(rng, n, table):
    taxa = list(range(n))
    rng.shuffle(taxa)
    for k in range(3, n+1):
        extra, calls = design(taxa, k, table)
        assert calls == sum(m-2 for m in range(k, n))
        initial = set(combinations(sorted(taxa[:k]), 4))
        for i, q in enumerate(extra):
            assert set(q) <= set(taxa[:k+i+1])
            assert {taxa[0],taxa[1],taxa[k+i]} <= set(q)
            assert q not in initial
            initial.add(q)
            out, _ = packed_closure(initial, table, width=3)
            assert out == set(combinations(sorted(taxa[:k+i+1]), 4))


def noise():
    for left, right in [(2,2), (2,3), (3,3)]:
        taxa = range(left+right)
        L = set(range(left))
        full = set(combinations(taxa, 4))
        pairs = sorted(q for q in full if len(set(q) & L) == 2)
        true = full - set(pairs)
        assert len(pairs) == comb(left,2)*comb(right,2)
        rates = [Fraction(i+1, len(pairs)+3) for i in range(len(pairs))]
        total = Fraction()
        for event in product((False,True), repeat=len(pairs)):
            observed = true | {q for q, f in zip(pairs, event) if f}
            out, _ = b_closure(observed)
            assert (out == full) == any(event)
            if out == full:
                total += prod(p if f else 1-p for p, f in zip(rates,event))
        assert total == 1 - prod(1-p for p in rates)


def branch_loss(rng):
    for a, b in [([2,1,2],[1,2,1]), ([1,2,1,2],[1,1,2])]:
        left = [i for i,k in enumerate(a) for _ in range(k)]
        right = [i for i,k in enumerate(b) for _ in range(k)]
        groups = left + right
        L = list(range(len(left)))
        R = list(range(len(left), len(groups)))

        def distinct(side, k):
            return [t for t in combinations(side,k) if len({groups[x] for x in t}) == k]

        truth = {quartet((*t,v)) for X,Y in [(L,R),(R,L)]
                 for t in distinct(X,3) for v in Y}
        loss = {quartet((*p,*q)) for p in distinct(L,2) for q in distinct(R,2)}
        assert not (truth & loss)
        assert len(loss) == prod(sum(x*y for x,y in combinations(sizes,2))
                                 for sizes in (a,b))
        qs = list(combinations(range(len(groups)),4))
        for seed in rng.sample(sorted(loss), 5):
            table, _ = split_table(qs,[rng.randrange(3) for _ in qs])
            out, _ = packed_closure(truth | {seed}, table, width=4)
            assert loss <= out
            assert out == synchronous_closure(range(len(groups)),truth | {seed},table)[0]


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--lean",action="store_true")
    opts = parser.parse_args()
    rng = Random(20261129)
    fixtures = []
    taxa = list(range(5))
    qs = list(combinations(taxa,4))
    for j, codes in enumerate(product(range(4),repeat=len(qs))):
        table, splits = split_table(qs,codes)
        seeds = {q for q,c in zip(qs,codes) if c == 3}
        line = compare(taxa,table,seeds,1 + j % 5,splits)
        if j % 41 == 0:
            fixtures.append(line)

    for n in range(4,10):
        taxa = list(range(n))
        qs = list(combinations(taxa,4))
        for j in range(24):
            codes = [rng.randrange(3) for _ in qs]
            table, splits = split_table(qs,codes)
            seeds = set(rng.sample(qs,rng.randrange(len(qs)+1)))
            width = (1,2,3,7,64)[j % 5]
            line = compare(taxa,table,seeds,width,splits)
            if n <= 7 and j < 5:
                fixtures.append(line)
            if j < 2:
                growth(rng,n,table)
            malformed = {q:frozenset(frozenset(pair) for pair in combinations(q,2)
                                    if rng.randrange(2)) for q in qs}
            compare(taxa,malformed.__getitem__,seeds,width)
    assert solve({"taxa":[0,1,2,3],"seeds":[]})["closure"] == []
    for bad in ({"taxa":[0,1,2,2],"seeds":[]},
                {"taxa":[0,1,2,3],"seeds":[[0,1,2,4]]}):
        try:
            solve(bad)
        except ValueError:
            pass
        else:
            raise AssertionError("Invalid fixture accepted")
    noise()
    branch_loss(rng)
    print("PASS masks, product passes, growth at fixed budgets, error probabilities and branch loss")
    if opts.lean:
        root = Path(__file__).resolve().parents[1]
        subprocess.run(["lake","env","lean","-DautoImplicit=false","-DwarningAsError=true",
                        "--run","scripts/TestSmoke.lean"],cwd=root / "lean",
                       input="".join(fixtures),text=True,check=True)


if __name__ == "__main__":
    main()
