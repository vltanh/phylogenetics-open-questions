"""Replay the fixed binary LCS experiment with Python 3.10 or newer."""

import argparse
import hashlib
import itertools
import json
from fractions import Fraction
from pathlib import Path

CHECKS = Path(__file__).resolve().parent


def bits(data):
    return tuple((byte >> bit) & 1 for byte in data for bit in range(8))


def bit_lcs(left, right):
    """Allison–Dix representation of the prefix-score row differences."""
    masks = [0, 0]
    for position, bit in enumerate(right):
        masks[bit] |= 1 << position
    row = 0
    for bit in left:
        candidates = row | masks[bit]
        shift = (row << 1) | 1
        row = candidates & ~(candidates - shift)
    return row.bit_count()


def row_lcs(left, right):
    """Independent scalar dynamic program for small cross-checks."""
    row = [0] * (len(right) + 1)
    for left_bit in left:
        diagonal = 0
        for j, right_bit in enumerate(right, start=1):
            above = row[j]
            row[j] = diagonal + 1 if left_bit == right_bit else max(above, row[j - 1])
            diagonal = above
    return row[-1]


def reference_check():
    words = [
        word for length in range(7)
        for word in itertools.product((0, 1), repeat=length)
    ]
    for left, right in itertools.product(words, repeat=2):
        if bit_lcs(left, right) != row_lcs(left, right):
            raise ValueError(f"Scorers disagree on {left} and {right}")
    return len(words) ** 2


def score_capture(plan, capture):
    word_bits = plan["word_bits"]
    word_bytes = word_bits // 8
    pair_bytes = 2 * word_bytes
    pair_count = plan["pair_count"]
    if word_bits <= 0 or word_bits % 8 or len(capture) != pair_bytes * pair_count:
        raise ValueError("Capture does not match the fixed plan")

    scores = []
    for start in range(0, len(capture), pair_bytes):
        left = bits(capture[start:start + word_bytes])
        right = bits(capture[start + word_bytes:start + pair_bytes])
        if bit_lcs(left[:96], right[:96]) != row_lcs(left[:96], right[:96]):
            raise ValueError(f"Prefix check failed at byte {start}")
        scores.append(bit_lcs(left, right))

    total = sum(scores)
    denominator = word_bits * pair_count
    mean = Fraction(total, denominator)
    margin = Fraction(plan["lower_confidence_margin"])
    coefficient = Fraction(2 * word_bits**2 * pair_count, 2 * word_bits - 1)
    threshold = Fraction(plan["test_threshold"])
    threshold_excess = max(mean - threshold, Fraction(0))
    return {
        "sample_sha256": hashlib.sha256(capture).hexdigest(),
        "exact_score_sum": total,
        "normalizing_bits": denominator,
        "mean": str(mean),
        "mean_decimal": float(mean),
        "confidence_lower_endpoint": str(mean - margin),
        "confidence_lower_endpoint_decimal": float(mean - margin),
        "confidence_error_exponent": str(denominator * margin**2),
        "complement_error_exponent": str(coefficient * margin**2),
        "complement_observed_exponent": str(coefficient * threshold_excess**2),
        "rejects_at_fixed_margin": mean >= threshold + margin,
        "observed_threshold_error_exponent": str(denominator * threshold_excess**2),
        "independent_scalar_prefix_checks": len(scores),
        "scores": scores,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--record", action="store_true", help="Write the computed replay record")
    args = parser.parse_args()
    plan = json.loads((CHECKS / "sample-plan.json").read_text())
    record = score_capture(plan, (CHECKS / "sample.bin").read_bytes())
    record["exhaustive_small_word_pairs"] = reference_check()
    result = CHECKS / "sample-results.json"
    if args.record:
        result.write_text(json.dumps(record, indent=2) + "\n")
    elif json.loads(result.read_text()) != record:
        raise SystemExit("The replay differs from the recorded data")
    print(json.dumps({key: value for key, value in record.items() if key != "scores"}, indent=2))


if __name__ == "__main__":
    main()
