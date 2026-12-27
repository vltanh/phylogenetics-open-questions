"""Replay the exact BTA stage-zero witness and its cut-preserving completions."""

ROWS = ("AAKQLWAA", "LWKQCCCC", "GGGGLWKQ", "CCCCKQLWGGGG")
PRIVATE = ("D", "E", "F", "H")
FIRST_PAIRS = ((0, 1), (2, 3))
SECOND_PAIRS = ((0, 2), (1, 3))


def optimal_pairs(a, b, match=8, mismatch=-5, gap=-3):
    scores = [[0] * (len(b) + 1) for _ in range(len(a) + 1)]
    choices = [[[] for _ in line] for line in scores]
    counts = [[0 for _ in line] for line in scores]
    counts[0][0] = 1

    for i, line in enumerate(scores):
        for j in range(len(line)):
            if i == j == 0:
                continue
            options = []
            if i and j:
                score = match if a[i - 1] == b[j - 1] else mismatch
                options.append((scores[i - 1][j - 1] + score, i - 1, j - 1))
            if i:
                options.append((scores[i - 1][j] + gap, i - 1, j))
            if j:
                options.append((scores[i][j - 1] + gap, i, j - 1))
            best = max(v for v, _, _ in options)
            line[j] = best
            choices[i][j] = [(x, y) for v, x, y in options if v == best]
            counts[i][j] = sum(counts[x][y] for x, y in choices[i][j])

    # Collect every exact-match column on any optimal path.
    at_end = (len(a), len(b))
    reachable = [at_end]
    seen = set()
    equal_steps = set()
    while reachable:
        i, j = reachable.pop()
        if (i, j) in seen:
            continue
        seen.add((i, j))
        for x, y in choices[i][j]:
            if x == i - 1 and y == j - 1 and a[x] == b[y]:
                equal_steps.add((x, y))
            reachable.append((x, y))

    i, j = at_end
    alignment = []
    while i or j:
        x, y = choices[i][j][0]
        alignment.append((a[x] if x < i else "-", b[y] if y < j else "-"))
        i, j = x, y
    rows = tuple("".join(chars) for chars in zip(*reversed(alignment)))
    return scores[-1][-1], counts[-1][-1], equal_steps, rows


def runs(a, b):
    """Yield maximal exact diagonal runs and starting alignment columns."""
    start = 0
    while start < len(a):
        if a[start] == "-" or a[start] != b[start]:
            start += 1
            continue
        end = start + 1
        while end < len(a) and a[end] == b[end] and a[end] != "-":
            end += 1
        yield a[start:end], start
        start = end


def occurrences(row, word, center, theta=5):
    return [
        start for start in range(max(0, center - theta), min(len(row), center + theta + 1))
        if row.startswith(word, start)
    ]


def stage_zero(input_rows, pairs, scoring):
    used = set()
    full = {}
    details = []
    for i, j in pairs:
        assert i not in used and j not in used
        used.update((i, j))
        score, count, steps, rows = optimal_pairs(input_rows[i], input_rows[j], *scoring)
        details.append((score, count, set(input_rows[i][x] for x, _ in steps)))
        for word, column in runs(*rows):
            channel = [occurrences(row, word, column) for row in input_rows]
            if all(channel):
                assert all(len(options) == 1 for options in channel)
                full[word] = tuple(options[0] for options in channel)
    assert len(pairs) == 1 or used == set(range(len(input_rows)))
    return full, details


def complete(input_rows, word, starts):
    lefts = tuple(row[:start] for row, start in zip(input_rows, starts))
    rights = tuple(row[start + len(word):] for row, start in zip(input_rows, starts))
    left_width = max(map(len, lefts))
    right_width = max(map(len, rights))
    padded = tuple(left.ljust(left_width, "-") + word + right.ljust(right_width, "-")
                   for left, right in zip(lefts, rights))
    assert all(row.replace("-", "") == orig for row, orig in zip(padded, input_rows))
    assert all(row[left_width:left_width + len(word)] == word for row in padded)
    return padded


def can_keep_both(starts_a, width_a, starts_b, width_b):
    return (all(a + width_a <= b for a, b in zip(starts_a, starts_b)) or
            all(b + width_b <= a for a, b in zip(starts_a, starts_b)))


def check_witness(padding, scoring):
    rows = tuple(char * padding + row + char * padding for char, row in zip(PRIVATE, ROWS))
    first, first_checks = stage_zero(rows, FIRST_PAIRS, scoring)
    second, second_checks = stage_zero(rows, SECOND_PAIRS, scoring)
    assert stage_zero(rows, FIRST_PAIRS[:1], scoring)[0] == first
    assert stage_zero(rows, SECOND_PAIRS[:1], scoring)[0] == second
    assert first == {"KQ": tuple(padding + x for x in (2, 2, 6, 4))}
    assert second == {"LW": tuple(padding + x for x in (4, 0, 4, 6))}
    assert [result[2] for result in first_checks] == [set("KQ"), {"G"}]
    assert [result[2] for result in second_checks] == [set("LW"), {"C"}]
    assert first_checks[0][1] == second_checks[0][1] == 1
    if padding == 0 and scoring == (8, -5, -3):
        assert first_checks == [(-14, 1, set("KQ")), (-4, 1, {"G"})]
        assert second_checks == [(-14, 1, set("LW")), (-4, 1, {"C"})]
    a, b = first["KQ"], second["LW"]
    assert all(abs(start-a[0]) < 5 for start in a)
    assert all(abs(start-b[0]) < 5 for start in b)
    assert all(u + 2 <= v or v + 2 <= u for u, v in zip(a, b))
    assert not can_keep_both(a, 2, b, 2)
    first_alignment, second_alignment = complete(rows, "KQ", a), complete(rows, "LW", b)
    assert first_alignment != second_alignment
    return first_alignment, second_alignment


if __name__ == "__main__":
    scoring_variants = ((8, -5, -3), (6, -3, -2), (9, 0, -1), (10, -6, -4))
    paddings = (0, 1, 5, 12, 30)
    for padding in paddings:
        for scoring in scoring_variants:
            check_witness(padding, scoring)
    first, second = check_witness(0, scoring_variants[0])
    print(f"{len(scoring_variants) * len(paddings)} exact stage-zero and completion replays")
    print("KQ completion:", *first, sep="\n")
    print("LW completion:", *second, sep="\n")
