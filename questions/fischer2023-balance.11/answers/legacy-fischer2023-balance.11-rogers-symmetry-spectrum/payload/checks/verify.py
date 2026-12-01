"""Check the full spectrum by shape enumeration and by constructing spines."""

def values_at_order(n):
    """The closed formula for both spectra."""
    values = set(range(n.bit_count() - 1, max(0, n - 2) + 1))
    if n.bit_count() == 1:
        values.discard(1)
    return values


def enumerate_shapes(last):
    """The row for order n has one pair of scores for each unordered shape."""
    rows = [[], [(0, 0)]]
    for n in range(2, last + 1):
        result = []
        for a in range(1, n // 2 + 1):
            b = n - a
            for i, (j_left, s_left) in enumerate(rows[a]):
                start = i if a == b else 0
                for k in range(start, len(rows[b])):
                    j_right, s_right = rows[b][k]
                    result.append((j_left + j_right + (a != b),
                                   s_left + s_right + (a != b or i != k)))
        rows.append(result)
    return rows


def witness(n, target):
    """Construct the perfect-block spine described in the paper."""
    if target == 0:
        return perfect(n)
    if n.bit_count() == 1:
        blocks = [n // 2, n // 4, n // 4]
    else:
        blocks = [1 << i for i in range(n.bit_length()) if n & (1 << i)]
    while len(blocks) < target + 1:
        block = min(b for b in blocks if b > 1)
        blocks.remove(block)
        blocks.extend([block // 2] * 2)

    largest = max(blocks)
    blocks.remove(largest)
    smaller = min(blocks)
    blocks.remove(smaller)
    tree = perfect(largest), perfect(smaller)
    for block in blocks:
        tree = tree, perfect(block)
    return tree


def perfect(n):
    if n == 1:
        return None
    half = perfect(n // 2)
    return half, half


def score_and_shape(tree):
    """Compute the leaf count, indices and unordered shape of a literal tree."""
    if tree is None:
        return 1, 0, 0, 'x'
    a, ja, sa, ca = score_and_shape(tree[0])
    b, jb, sb, cb = score_and_shape(tree[1])
    left, right = sorted((ca, cb))
    return a + b, ja + jb + (a != b), sa + sb + (ca != cb), f'({left}{right})'


def main():
    rows = enumerate_shapes(20)
    assert len(rows[20]) == 293547
    for n, row in enumerate(rows[1:], 1):
        expected = values_at_order(n)
        assert {j for j, _ in row} == expected
        assert {s for _, s in row} == expected
        assert {j for j, s in row if j == s} == expected
    print(f'Enumerated {sum(map(len, rows)):,} unordered shapes through 20 leaves.')

    total = 0
    for n in range(1, 129):
        for target in values_at_order(n):
            size, j, s, _ = score_and_shape(witness(n, target))
            assert (size, j, s) == (n, target, target)
            total += 1
    print(f'Tested {total:,} literal simultaneous witnesses through 128 leaves.')


if __name__ == '__main__':
    main()
