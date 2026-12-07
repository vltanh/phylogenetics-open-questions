"""Check the quartet and independent-locus moment identities with fractions."""

from fractions import Fraction as Q
from itertools import permutations, product

SIZE = 4
IDX = range(SIZE)
UNIFORM = [Q(1, 4)] * SIZE


def matrix(f):
    return [[f(i, j) for j in IDX] for i in IDX]


def multiply(a, b):
    return matrix(lambda i, j: sum(a[i][k] * b[k][j] for k in IDX))


def transpose(a):
    return matrix(lambda i, j: a[j][i])


def determinant(a):
    return sum(
        (-1) ** sum(p[i] > p[j] for i in IDX for j in IDX if i < j)
        * a[0][p[0]] * a[1][p[1]] * a[2][p[2]] * a[3][p[3]]
        for p in permutations(IDX)
    )


def transition(alpha, target):
    return matrix(lambda i, j: alpha * (i == j) + (1 - alpha) * target[j])


def joint_stationary(strength):
    return matrix(
        lambda i, j: UNIFORM[i] * (
            strength * (i == j) + (1 - strength) * UNIFORM[j]
        )
    )


targets = [
    [Q(3, 8), Q(1, 8), Q(1, 4), Q(1, 4)],
    [Q(1, 8), Q(3, 8), Q(1, 4), Q(1, 4)],
] * 2
leaf_kernels = [transition(Q(1, 2), t) for t in targets]
pairs = {}
for a in IDX:
    for b in range(a + 1, SIZE):
        cherry = a // 2 == b // 2
        root_joint = joint_stationary(Q(2, 3) * (1 if cherry else Q(31, 32)))
        pair = multiply(multiply(transpose(leaf_kernels[a]), root_joint), leaf_kernels[b])
        assert all(sum(pair[i]) == (UNIFORM[i] + targets[a][i]) / 2 for i in IDX)
        det = determinant(pair)
        trace = sum(pair[i][i] for i in IDX)
        assert det > 0
        assert trace == (Q(47, 128) if cherry else Q(97, 256) if (a - b) % 2 == 0 else Q(93, 256))
        pairs[a, b] = det


def pairing(ab, cd):
    return pairs[ab] * pairs[cd]


true = pairing((0, 1), (2, 3))
across_same = pairing((0, 2), (1, 3))
across_different = pairing((0, 3), (1, 2))
assert true > across_same == across_different > 0
assert true / across_same == Q(32, 31) ** 6

p, q = leaf_kernels[:2]
pq = multiply(p, q)
assert pq != multiply(q, p)
f = joint_stationary(Q(2, 3))
g = joint_stationary(Q(1, 2))
h = joint_stationary(Q(1, 3))
first = determinant(g) / (determinant(p) ** 2 * determinant(f))
second = determinant(h) / (determinant(q) ** 2 * determinant(g))
total = determinant(h) / (determinant(pq) ** 2 * determinant(f))
assert first * second == total

for size in (2, 3, 4, 5, 6):
    prob = Q(1, 3)
    means = product((0, 1), repeat=size)
    mixed_expectation = 0
    var_expectation = 0
    for sample in means:
        count = sum(sample)
        weight = prob ** count * (1 - prob) ** (size - count)
        sample_mean = Q(count, size)
        sample_var = sum((x - sample_mean) ** 2 for x in sample) / (size - 1)
        mixed_expectation += weight * (sample_mean - prob) * sample_var
        var_expectation += weight * sample_var
    third_central = prob * (1 - prob) ** 3 + (1 - prob) * (-prob) ** 3
    assert mixed_expectation == third_central / size
    assert var_expectation == prob * (1 - prob)
print("Exact quartet traces, LogDet products, noncommuting path transport, and independent-locus mixed moments passed")
