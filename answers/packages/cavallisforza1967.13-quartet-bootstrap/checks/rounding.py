"""Check the likelihood ratio bounds from Tables 3, 8 and 9 by integer arithmetic."""
from fractions import Fraction as Q
from math import prod


tips = ((0, 0, 0, 0), (9136, 0, 0, 0), (4695, 3895, 0, 0), (379, 428, 4885, 0))
form15 = tips + ((1229, 482, 2065, 694), (4506, 1327, 875, 1609), (4238, 1258, 972, 1698))
form6 = tips + ((2620, 1130, 1467, 1415), (2940, 1251, 1339, 1508), (4325, 971, 1040, 2117))


def differences(table, children):
    for i, pair in enumerate(children, 4):
        for j in pair:
            dx, dy, dz, dt = (a - b for a, b in zip(table[i], table[j]))
            if dt <= 1:
                raise ValueError("Time interval is not separated from zero")
            yield abs(dx), abs(dy), abs(dz), dt


def bound(rows, sign):
    return sum(Q(sum(max(0, u + sign)**2 for u in row[:3]), 10000 * (row[3] - sign))
               for row in rows)


left = tuple(differences(form15, ((0, 3), (1, 2), (4, 5))))
right = tuple(differences(form6, ((0, 3), (4, 2), (5, 1))))
cost = bound(left, -1) - bound(right, 1)
ratio = Q(prod(v[3] + 1 for v in right), prod(v[3] - 1 for v in left))

if __name__ == "__main__":
    if not (cost > Q(4, 5) and ratio < Q(17, 5) and Q(17, 5)**3 < (Q(7, 2) * Q(9, 5))**2):
        raise ArithmeticError("Bounds do not establish the strict likelihood comparison.")
    print(cost, ratio)
