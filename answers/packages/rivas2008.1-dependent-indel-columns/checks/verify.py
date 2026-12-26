"""Independent finite enumerations and algebra checks on synthetic trees only."""
from collections import defaultdict
from fractions import Fraction as F
from itertools import product
from math import prod
from pathlib import Path
import json
import sys


sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "code"))
from likelihood import GAP, ColumnModel, TreeColumns, advance, dot, reset_kernel, solve


def direct_emission(tree, origin, mask, pattern):
    inside = [False] * len(tree.parents)
    inside[origin] = True
    for v in range(origin + 1, len(tree.parents)):
        inside[v] = inside[tree.parents[v]]
    result = F(0)
    for assignment in product(range(GAP, tree.alphabet_size), repeat=len(tree.parents)):
        if assignment[origin] == GAP:
            continue
        if tuple(assignment[v] for v in tree.sampled) != pattern:
            continue
        probability = tree.birth[origin][assignment[origin]]
        active = dict(zip(tree.active, mask, strict=True))
        for v, value in enumerate(assignment):
            if v == origin:
                continue
            if not inside[v]:
                probability *= int(value == GAP)
                continue
            parent_value = assignment[tree.parents[v]]
            if parent_value == GAP:
                probability *= int(value == GAP)
                continue
            d = active.get(v, tree.deletion[v])
            probability *= d if value == GAP else (1 - d) * tree.substitution[v][parent_value][value]
        result += probability
    return result


def directly_expand(model, length):
    """Generate every latent path and emission and erase gaps after the draw."""
    output = defaultdict(F)
    patterns = tuple(product(range(GAP, model.tree.alphabet_size),
                             repeat=len(model.tree.sampled)))
    blank = (GAP,) * len(model.tree.sampled)
    matrix = model.matrix()
    emissions = tuple(tuple((x, table[s]) for x, table in
                            ((x, model.emission(x)) for x in patterns) if table[s])
                      for s in range(len(model.states)))

    def visit(path, origin, probability, depth):
        if depth == length:
            output[path] += probability * model.stop[origin]
            return
        for nxt, transition in enumerate(matrix[origin]):
            if transition:
                for x, value in emissions[nxt]:
                    visit(path + (x,), nxt, probability * transition * value, depth + 1)

    for src, mass in enumerate(model.initial):
        if mass:
            visit((), src, mass, 0)

    erased = defaultdict(F)
    for path, probability in output.items():
        hidden = 0
        maximum = 0
        for x in path:
            if x == blank:
                hidden += 1
                maximum = max(maximum, hidden)
            else:
                hidden = 0
        word = tuple(x for x in path if x != blank)
        erased[word, maximum] += probability
    return erased


def exact_rank(matrix):
    rows = [list(row) for row in matrix]
    rank = 0
    for col in range(len(rows[0])):
        pivot = next((i for i in range(rank, len(rows)) if rows[i][col]), None)
        if pivot is None:
            continue
        rows[pivot], rows[rank] = rows[rank], rows[pivot]
        for i in range(rank + 1, len(rows)):
            scale = rows[i][col] / rows[rank][col]
            rows[i] = [x - scale * y for x, y in zip(rows[i], rows[rank], strict=True)]
        rank += 1
    return rank


def main():
    two = (F(2, 5), F(3, 5))
    subst = ((F(1, 3), F(2, 3)), (F(3, 4), F(1, 4)))
    gamma = F(3, 8)
    mixed_tree = TreeColumns((-1, 0, 0, 1, 1), (2, 3, 4), (two,) * 5,
                             (subst,) * 5, (gamma,) * 5, (1, 4))
    cases = 0
    for o, a, b in product(range(5), (0, 1), (0, 1)):
        total = F(0)
        for x in product(range(GAP, 2), repeat=3):
            prune = mixed_tree.emission(o, (a, b), x)
            assert prune == direct_emission(mixed_tree, o, (a, b), x), (o, a, b, x)
            total += prune
            cases += 1
        assert total == 1
    counts = {"pruning_vs_vertex_assignments": cases}

    # A sampled ancestor and descendant reproduce equations (12) and (15).
    p, xi = F(2, 7), F(3, 10)
    pair = TreeColumns((-1, 0), (0, 1), (two, tuple(reversed(two))),
                       (subst,) * 2, (gamma,) * 2)
    pair_model = ColumnModel(pair, (0, 1), p, (xi, xi), ((F(1),),) * 2, ())
    alphabet = tuple(x for x in product(range(GAP, 2), repeat=2) if x != (GAP, GAP))
    count = 0
    for n in range(4):
        for word in product(alphabet, repeat=n):
            terms = []
            root_letters = 0
            for x, y in word:
                if x == GAP:
                    terms.append(xi * pair.birth[1][y])
                else:
                    root_letters += 1
                    weight = gamma if y == GAP else (1 - gamma) * subst[x][y]
                    terms.append(p * (1 - xi) * two[x] * weight)
            expected = (1 - p) * (1 - xi) * prod(terms)
            assert pair_model.likelihood(word)[0] == expected
            # The conditional branch law has one geometric factor per root slot.
            prior = (1 - p) * p ** root_letters * prod(two[x] for x, _ in word if x != GAP)
            branch = ((1 - xi) ** (root_letters + 1) * xi ** (n - root_letters)
                      * prod(pair.birth[1][y] if x == GAP else
                             gamma if y == GAP else (1 - gamma) * subst[x][y]
                             for x, y in word))
            assert expected == prior * branch
            count += 1
    counts["native_pairwise_words"] = count

    # Multiple insertion origins with arbitrary persistence retain the root prior.
    body = TreeColumns((-1, 0, 0), (1, 2), ((F(1),),) * 3,
                       (((F(1),),),) * 3, (F(1, 4),) * 3, (1,))
    count = 0
    for p, a, b, c in product((F(1, 4), F(2, 3)),
                               (F(0), F(1, 5), F(4, 5)),
                               (F(1, 8), F(2, 5)), (F(1, 9), F(8, 9))):
        model = ColumnModel(body, (0, 1, 2), p, (a, b, c),
                            ((F(1, 3), F(2, 3)), (F(1), F(0)), (F(1, 4), F(3, 4))),
                            (F(1, 2),))
        u = model.origin_matrix
        rhs = tuple(tuple(F(i == j) for j in range(3)) for i in range(3))
        closure = solve(tuple(tuple(F(i == j) - (u[i][j] if j else 0)
                                    for j in range(3)) for i in range(3)), rhs)
        stop = tuple(model.stop[2 * i] for i in range(3))
        alpha = (F(1), F(0), F(0))
        for n in range(9):
            row = advance(alpha, closure)
            assert dot(row, stop) == (1 - p) * p ** n
            alpha = (dot(row, tuple(row[0] for row in u)), F(0), F(0))
            count += 1
    counts["geometric_root_coefficients"] = count

    # There are fully extinct root and inserted columns. Compare all fibres
    # within a per-run truncation to enumeration by total latent length.
    case = ColumnModel(body, (0, 1), F(1, 2), (F(1, 5), F(3, 5)),
                       ((F(1),),) * 2, (F(2, 3),))
    mass = tuple(F(i + 1, 13) for i in range(len(case.states)))
    matrix = case.matrix()
    assert case.step(mass) == advance(mass, matrix)
    assert case.step(mass, backward=True) == tuple(dot(row, mass) for row in matrix)
    direct = defaultdict(F)
    for length in range(9):
        for key, value in directly_expand(case, length).items():
            direct[key] += value
    count = 0
    for n in range(3):
        for word in product(((-1, 0), (0, -1), (0, 0)), repeat=n):
            exact, _ = case.likelihood(word)
            for k in range(3):
                truncated, bound = case.likelihood(word, k)
                assert truncated == sum(direct[word, j] for j in range(k + 1))
                assert 0 <= exact - truncated <= bound
                count += 1
    counts["hidden_fibre_and_error_checks"] = count
    assert case.likelihood(())[0] > case.stop[0]

    # At observed length exactly two, each pattern reports its full mask.
    ranks = {}
    erased_ranks = {}
    for k in range(1, 6):
        gammas = tuple(F(i + 1, i + 3) for i in range(k))
        rho = tuple(F(1, i + 2) for i in range(k))
        kernels = tuple(reset_kernel(d, a) for d, a in zip(gammas, rho, strict=True))
        masks = tuple(product((0, 1), repeat=k))
        values = tuple(tuple((1 - p) * p * p *
                             prod((d if a else 1 - d) * kernel[a][b]
                                  for d, kernel, a, b in zip(gammas, kernels, left, right,
                                                             strict=True))
                             for right in masks) for left in masks)
        ranks[str(k)] = exact_rank(values)
        assert ranks[str(k)] == 2 ** k
        joint = tuple(tuple(prod(kernel[a][b] for kernel, a, b in
                                 zip(kernels, left, right, strict=True))
                            for right in masks) for left in masks)
        pi = tuple(prod(d if b else 1 - d for d, b in zip(gammas, mask, strict=True))
                   for mask in masks)
        a = len(masks) - 1
        denom = 1 - p * joint[a][a]
        hidden = tuple(tuple((p * pi[i] + p**2 * pi[a] * joint[a][i] / denom) *
                             (p * joint[i][j] + p**2 * joint[i][a] * joint[a][j] / denom) *
                             ((1 - p) + p * joint[j][a] * (1 - p) / denom)
                             for j in range(a)) for i in range(a))
        erased_ranks[str(k)] = exact_rank(hidden)
        assert erased_ranks[str(k)] == 2 ** k - 1
        for d, kernel in zip(gammas, kernels, strict=True):
            assert d * kernel[1][1] > d * d
    counts["length_two_ranks"] = ranks
    counts["erased_length_two_ranks"] = erased_ranks
    print(json.dumps(counts, indent=2))


if __name__ == "__main__":
    main()
