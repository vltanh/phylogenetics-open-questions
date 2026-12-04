"""Compute order-preserving quartet alignment sensitivity using exact rationals."""

import argparse
import json
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, product
from pathlib import Path

SPLITS = ("ab|cd", "ac|bd", "ad|bc")
NUCLEOTIDES = "ACGT"


def column_patterns(rows):
    letters = [tuple(sorted(set(row) | {"-"})) for row in rows]
    return tuple("".join(col) for col in product(*letters) if any(x != "-" for x in col))


@lru_cache(maxsize=None)
def site_mass(split, q, column):
    """JC69 with given pendant copy parameters followed by the central one."""
    partner = split + 1

    def trans(p, a, b):
        return (1 - p) / 4 + (p if a == b else 0)

    return sum(
        Fraction(1, 4) * trans(q[4], x, y) *
        product_probability(
            trans(q[i], x if i in (0, partner) else y, b)
            for i, b in enumerate(column) if b != "-"
        )
        for x, y in product(NUCLEOTIDES, repeat=2)
    )


def product_probability(values):
    result = Fraction(1)
    for value in values:
        result *= value
    return result


def mate_table(ref):
    n = len(ref)
    pref = [0] * n
    mate = [[{} for _ in row.replace("-", "")] for row in ref]
    for col in zip(*ref):
        observed = [i for i in range(n) if col[i] != "-"]
        for i, j in combinations(observed, 2):
            mate[i][pref[i]][j] = pref[j]
            mate[j][pref[j]][i] = pref[i]
        for i in observed:
            pref[i] += 1
    return mate


def step_cost(prefix, used, mate):
    lost = 0
    spurious = 0
    for i in used:
        partners = mate[i][prefix[i]]
        for j, index in partners.items():
            if index >= prefix[j] and (j not in used or index != prefix[j]):
                lost += 1
        for j in used:
            if j > i and partners.get(j) != prefix[j]:
                spurious += 1
    return lost, spurious


def exact_window(ref, scores, loss_cap, false_cap):
    """Map exact budget pairs to maximal ratio and a witnessing column path."""
    raw = tuple(row.replace("-", "") for row in ref)
    stop = tuple(map(len, raw))
    start = (0,) * len(raw)
    mate = mate_table(ref)
    subsets = [
        frozenset(i for i in range(len(raw)) if code >> i & 1)
        for code in range(1, 1 << len(raw))
    ]
    best = {start: {(0, 0): (Fraction(1), None)}}
    for pos in product(*(range(n + 1) for n in stop)):
        if pos not in best:
            continue
        for used in subsets:
            if any(pos[i] >= stop[i] for i in used):
                continue
            dl, df = step_cost(pos, used, mate)
            col = "".join(raw[i][p] if i in used else "-" for i, p in enumerate(pos))
            new_pos = tuple(p + (i in used) for i, p in enumerate(pos))
            new = best.setdefault(new_pos, {})
            for prior, (score, _) in best[pos].items():
                lost = prior[0] + dl
                spurious = prior[1] + df if false_cap is not None else 0
                if lost > loss_cap or (false_cap is not None and spurious > false_cap):
                    continue
                budget = lost, spurious
                new_score = score * scores[col]
                if budget not in new or new_score > new[budget][0]:
                    new[budget] = new_score, (pos, prior, col)

    def recover(budget):
        reverse = []
        pos = stop
        while pos != start:
            pos, budget, col = best[pos][budget][1]
            reverse.append(col)
        return tuple(reversed(reverse))

    return {budget: (ans[0], recover(budget)) for budget, ans in best.get(stop, {}).items()}


def anchored_profile(ref, scores, loss_cap, false_cap=None, anchors=()):
    """Fix selected reference columns and their prefix/suffix cuts."""
    result = {(0, 0): (Fraction(1), ())}
    end = 0
    for at in (*anchors, len(ref[0])):
        window = tuple(row[end:at] for row in ref)
        segment = exact_window(window, scores, loss_cap, false_cap)
        anchor = () if at == len(ref[0]) else ("".join(row[at] for row in ref),)
        anchor_score = Fraction(1) if not anchor else scores[anchor[0]]
        combined = {}
        for (l, f), (s, c) in result.items():
            for (dl, df), (t, d) in segment.items():
                budget = l + dl, f + df
                if budget[0] > loss_cap or (false_cap is not None and budget[1] > false_cap):
                    continue
                value = s * t * anchor_score
                if budget not in combined or value > combined[budget][0]:
                    combined[budget] = (value, c + d + anchor)
        result = combined
        end = at + 1
    return result


def worst_ratio(ref, scores, loss_cap, false_cap=None, anchors=()):
    profile = anchored_profile(ref, scores, loss_cap, false_cap, anchors)
    return max(profile.values(), key=lambda result: result[0])


def ratio_table(ref, split, model, rival, rival_model):
    return {
        c: site_mass(rival, rival_model, c) / site_mass(split, model, c)
        for c in column_patterns(ref)
    }


def profile_box(ref, split, model, rival, loss_cap, false_cap, anchors, depth):
    """Bracket max alignment ratio to an arbitrary JC69 fit on the rival."""
    patterns = column_patterns(ref)
    target = {c: site_mass(split, model, c) for c in patterns}
    cube = tuple(product((Fraction(0), Fraction(1)), repeat=5))
    table = {c: tuple(site_mass(rival, q, c) / target[c] for q in cube) for c in patterns}

    @lru_cache(maxsize=None)
    def maximum(scores):
        return worst_ratio(ref, dict(zip(patterns, scores)), loss_cap, false_cap, anchors)

    def visit(values, low_q, high_q, level):
        lower, witness = maximum(tuple(sum(values[c]) / 32 for c in patterns))
        upper, _ = maximum(tuple(max(values[c]) for c in patterns))
        center = tuple((a + b) / 2 for a, b in zip(low_q, high_q))
        if upper <= 1 or lower > 1 or level == depth:
            return lower, upper, witness, center
        coordinate = level % 5
        bit = 1 << (4 - coordinate)
        smaller, larger = {}, {}
        for c in patterns:
            left, right = list(values[c]), list(values[c])
            for i in range(32):
                if not (i & bit):
                    j = i | bit
                    midpoint = (values[c][i] + values[c][j]) / 2
                    left[j] = right[i] = midpoint
            smaller[c], larger[c] = tuple(left), tuple(right)
        midpoint = center[coordinate]
        cut_lower = high_q[:coordinate] + (midpoint,) + high_q[coordinate + 1 :]
        cut_upper = low_q[:coordinate] + (midpoint,) + low_q[coordinate + 1 :]
        one = visit(smaller, low_q, cut_lower, level + 1)
        two = visit(larger, cut_upper, high_q, level + 1)
        best = max(one, two, key=lambda bound: bound[0])
        return best[0], max(one[1], two[1]), best[2], best[3]

    return visit(table, (Fraction(0),) * 5, (Fraction(1),) * 5, 0)


def validate_input(data):
    ref = tuple(data["rows"])
    if len(ref) != 4 or not ref[0] or any(len(r) != len(ref[0]) for r in ref):
        raise ValueError("Supply four nonempty aligned rows of equal length.")
    if any(set(r) - set("ACGT-") for r in ref) or any(set(c) == {"-"} for c in zip(*ref)):
        raise ValueError("Use ACGT and '-', with at least one residue in every column.")
    anchors = tuple(data.get("anchors", []))
    if (any(type(i) is not int or not 0 <= i < len(ref[0]) for i in anchors)
            or anchors != tuple(sorted(set(anchors)))):
        raise ValueError("Anchors must be unique increasing zero-based column numbers.")
    cap = data["max_loss"]
    false = data.get("max_false_pairs")
    if type(cap) is not int or cap < 0 or false is not None and (
        type(false) is not int or false < 0
    ):
        raise ValueError("Pair budgets must be nonnegative integers.")
    split = data["target"]
    rival = data["rival"]
    if (type(split) is not int or type(rival) is not int
            or split not in range(3) or rival not in range(3) or split == rival):
        raise ValueError("Specify distinct target and rival integers between zero and two.")
    target_q = tuple(Fraction(str(q)) for q in data.get("target_q", ["1/2"] * 5))
    rival_q = tuple(Fraction(str(q)) for q in data.get("rival_q", ["1/2"] * 5))
    if len(target_q) != 5 or any(not 0 <= q < 1 for q in target_q):
        raise ValueError("Supply five target parameters in [0,1).")
    if len(rival_q) != 5 or any(not 0 <= q <= 1 for q in rival_q):
        raise ValueError("Supply five rival parameters in [0,1].")
    return ref, anchors, cap, false, split, rival, target_q, rival_q


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path, help="JSON input with four aligned rows and budgets")
    parser.add_argument("--profile-depth", type=int, help="bisect up to this depth over rival JC69 parameters")
    args = parser.parse_args()
    try:
        ref, anchors, cap, false, split, rival, t, r = validate_input(json.loads(args.input.read_text()))
        scores = ratio_table(ref, split, t, rival, r)
        profile = anchored_profile(ref, scores, cap, false, anchors)
        ratio, witness = max(profile.values(), key=lambda ans: ans[0])
        result = {
            "target": SPLITS[split],
            "rival": SPLITS[rival],
            "fixed_model_maximum_ratio": str(ratio),
            "fixed_model_witness_rows": ["".join(row) for row in zip(*witness)],
            "least_lost_pairs_for_tie_or_flip": min(
                (l for (l, _), (score, _) in profile.items() if score >= 1), default=None
            ),
            "least_lost_pairs_for_strict_flip": min(
                (l for (l, _), (score, _) in profile.items() if score > 1), default=None
            ),
        }
        if args.profile_depth is not None:
            if args.profile_depth < 0:
                raise ValueError("Profile depth must be nonnegative.")
            low, high, witness, fit = profile_box(ref, split, t, rival, cap, false, anchors, args.profile_depth)
            result["rival_profile_ratio_interval"] = [str(low), str(high)]
            result["rival_profile_lower_witness_rows"] = ["".join(row) for row in zip(*witness)]
            result["rival_profile_lower_witness_q"] = list(map(str, fit))
        print(json.dumps(result, indent=2))
    except (OSError, TypeError, ValueError, KeyError, ZeroDivisionError) as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    main()
