"""All split counts for two oriented caterpillars sharing just their two endpoints.

The local leaves on each spine are ordered from the first common end to the
second. A spine split is given by the numbers of private leaves on its first
side. A cherry index (i,j) is one-based on each spine.
"""
import argparse
import json


def spine_counts(p, q, binary=False):
    if p < 0 or q < 0:
        raise ValueError("numbers of private leaves must be nonnegative")
    diagonal = 1 if binary else 2
    table = [[1] * (q + 1) for _ in range(p + 1)]
    for i in range(1, p+1):
        for j in range(1, q+1):
            table[i][j] = table[i-1][j] + table[i][j-1] + diagonal * table[i-1][j-1]
    spine = {(i, j): table[i][j] * table[p-i][q-j]
             for i in range(p+1) for j in range(q+1) if 0 < i+j < p+q}
    cherries = {(i, j): table[i-1][j-1] * table[p-i][q-j]
                for i in range(1,p+1) for j in range(1,q+1)}
    return table[p][q], spine, cherries


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("p", type=int)
    parser.add_argument("q", type=int)
    parser.add_argument("--binary", action="store_true")
    args = parser.parse_args()
    total, sp, ch = spine_counts(args.p, args.q, args.binary)
    print(json.dumps({"parents": total, "strict_spine": [k for k,v in sp.items() if v == total],
                      "majority_spine": [k for k,v in sp.items() if 2*v > total],
                      "strict_cherries": [k for k,v in ch.items() if v == total],
                      "majority_cherries": [k for k,v in ch.items() if 2*v > total]}))
