"""Exact modular Jacobian checks for the two known-quartet pair types."""

import json
from itertools import product
from random import Random

PRIME = 1009
FIRST = (0, 1, 2, 3)
SECOND = (0, 2, 1, 3)


def witness(q):
    """Produce signed integer coordinates via a reproducible MT19937 stream."""
    random = Random(713)
    states = range(q)
    result = []
    for _ in range(2):
        w = [[random.randrange(1, PRIME) for _ in states] for _ in states]
        matrices = []
        for _ in range(4):
            rows = []
            for _ in states:
                free = [random.randrange(1, PRIME) for _ in range(q - 1)]
                rows.append(free + [1 - sum(free)])
            matrices.append(rows)
        result.append((w, matrices))
    return result


def params(q):
    pairs = tuple(product(range(q), repeat=2))
    pendant = tuple(product(range(4), range(q), range(q - 1)))
    return pairs, pendant


def component(w, matrices, pattern, split, q):
    """Direct value without differentiation, for cross-checking columns."""
    x = [pattern[leaf] for leaf in split]
    return sum(w[a][b] * matrices[0][a][x[0]] * matrices[1][a][x[1]]
               * matrices[2][b][x[2]] * matrices[3][b][x[3]]
               for a, b in product(range(q), repeat=2)) % PRIME


def jacobian(q, components, splits):
    pairs, pendant = params(q)
    cols = []
    for (w, leaf_matrix), split in zip(components, splits, strict=True):
        rows = []
        for pat in product(range(q), repeat=4):
            obs = [pat[leaf] for leaf in split]
            row = [0] * (len(pairs) + len(pendant))
            for j, (a, b) in enumerate(pairs):
                h = (a, a, b, b)
                factors = [leaf_matrix[k][h[k]][obs[k]] for k in range(4)]
                row[j] = factors[0] * factors[1] * factors[2] * factors[3]
                for leaf, state in enumerate(obs):
                    others = w[a][b]
                    for k, v in enumerate(factors):
                        if k != leaf:
                            others *= v
                    if state == q - 1:
                        affected = ((x, -1) for x in range(q - 1))
                    else:
                        affected = ((state, 1),)
                    for x, sign in affected:
                        f = q*q + (leaf*q + h[leaf])*(q-1) + x
                        row[f] += sign * others
            rows.append([entry % PRIME for entry in row])
        cols.extend(map(list, zip(*rows, strict=True)))
    return cols


def crosscheck(q, components, splits, columns):
    """Every coordinate is affine separately, so an exact unit step checks it."""
    patterns = tuple(product(range(q), repeat=4))
    pairs, pendant = params(q)
    stride = len(pairs) + len(pendant)
    for block, ((w, matrices), split) in enumerate(zip(components, splits, strict=True)):
        original = [component(w, matrices, x, split, q) for x in patterns]
        for j, (a, b) in enumerate(pairs):
            w[a][b] += 1
            expected = [(component(w, matrices, x, split, q) - y) % PRIME
                        for x, y in zip(patterns, original, strict=True)]
            w[a][b] -= 1
            assert columns[block*stride+j] == expected
        for j, (leaf, h, state) in enumerate(pendant):
            row = matrices[leaf][h]
            row[state] += 1
            row[-1] -= 1
            expected = [(component(w, matrices, x, split, q) - y) % PRIME
                        for x, y in zip(patterns, original, strict=True)]
            row[state] -= 1
            row[-1] += 1
            assert columns[block*stride+q*q+j] == expected


def rank(columns):
    basis = {}
    for col in columns:
        for row in range(len(col)):
            value = col[row]
            if not value:
                continue
            if row not in basis:
                scale = pow(value, -1, PRIME)
                basis[row] = [v * scale % PRIME for v in col]
                break
            col = [(a - value*b) % PRIME for a, b in zip(col, basis[row], strict=True)]
    return len(basis)


def normalize(components):
    total = sum(v for w, _ in components for row in w for v in row) % PRIME
    assert total
    inverse = pow(total, -1, PRIME)
    return [([[v * inverse % PRIME for v in row] for row in w], factors)
            for w, factors in components]


def mass_one_columns(q, columns):
    per_component = q*q + 4*q*(q-1)
    weight_columns = set(range(q*q)) | set(range(per_component, per_component + q*q))
    pivot = columns[0]
    return [[(a-b) % PRIME for a, b in zip(col, pivot, strict=True)]
            if j in weight_columns else col for j, col in enumerate(columns) if j != 0]


def cyclic_witness(q):
    states = range(q)
    w = [[pow(1+i+q+j, -1, PRIME) for j in states] for i in states]
    identity = [[int(i == j) for j in states] for i in states]
    shift = [[int((i + 1) % q == j) for j in states] for i in states]
    return [(w, [identity]*4), (w, [identity]*3 + [shift])]


def main():
    result = {}
    for q in (2, 3):
        for second_label, second in (("same", FIRST), ("distinct", SECOND)):
            splits = (FIRST, second)
            components = witness(q)
            full = jacobian(q, components, splits)
            crosscheck(q, components, splits, full)
            unit = jacobian(q, normalize(components), splits)
            a, b = rank(full), rank(mass_one_columns(q, unit))
            assert (a, b) == ((16, 15) if q == 2 else (66, 65))
            result[f"{q}_{second_label}"] = {"unrestricted": a, "mass_one": b}
    for q in (4, 5, 6):
        full = jacobian(q, cyclic_witness(q), (FIRST, SECOND))
        assert rank(full) == len(full)
        result[f"{q}_distinct_cyclic"] = {"unrestricted": len(full)}
    print(json.dumps(result, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
