"""Estimate support recovery in a displayed-tree sampling experiment."""
import argparse
from bisect import bisect_right
from collections import Counter
from fractions import Fraction
from itertools import accumulate, product
import json
from math import prod
from random import Random
from pathlib import Path

from planar_check import example, graph_table, graph_trials, infer, classify


def experiment(rare, m, repetitions, rng):
    graph = example()
    truth = graph_table(graph)
    tables = list(graph_trials(graph))
    weights = [prod(rare.numerator if bit else rare.denominator-rare.numerator for bit in bits)
               for bits in product((0,1),repeat=len(graph.hybrids))]
    bins = list(accumulate(weights))
    assert len(tables) == len(weights)
    assert bins[-1] == rare.denominator**len(graph.hybrids)
    cells = {q:[[i for i,t in enumerate(tables) if t[q] == b] for b in (1,2,4)]
             for q in truth}
    gap = min(sum(weights[i] for i in cell) for col in cells.values() for cell in col if cell)
    outcomes = {"exact":0,"rejected":0,"different":0}
    dt_exact = 0
    for _ in range(repetitions):
        # Use one switch for every quartet at the same locus.
        draws = Counter(bisect_right(bins, rng.randrange(bins[-1])) for _ in range(m))
        counts = {q:[sum(draws[i] for i in cell) for cell in col] for q,col in cells.items()}
        dt_exact += int(classify(counts,0)[0] == truth)
        table,t = classify(counts)
        try:
            solution = infer(graph.order,table)
        except ValueError:
            assert table != truth
            outcomes["rejected"] += 1
        else:
            assert graph_table(solution) == table
            outcomes["exact" if table == truth else "different"] += 1
    return {"p":str(rare),"gap":str(Fraction(gap,bins[-1])), "m":m, "t":t,
            "replicates":repetitions,**outcomes,"presence_exact":dt_exact}


def tex():
    records = json.loads(Path(__file__).with_name("sampling.json").read_text())
    print(r"\newcommand{\samplerows}{%")
    for i,row in enumerate(records):
        if i and row["p"] != records[i-1]["p"]:
            print(r"\midrule")
        print("{p} & {gap} & {m} & {t} & {exact} & {different} & {rejected} & "
              "{presence_exact}".format(**row), r"\\")
    print("}")


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--tex", action="store_true", help="render the saved results as table rows")
    if cli.parse_args().tex:
        tex()
        return
    rng = Random(20261227)
    print(json.dumps([experiment(p,m,128,rng) for p in (Fraction(1,2),Fraction(1,4))
                      for m in (64,256,1024,4096,16384)],indent=2))


if __name__ == "__main__":
    main()
