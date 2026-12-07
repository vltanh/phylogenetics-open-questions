"""Exact finite and geometric-background likelihood ratios for affine local alignments."""

import argparse
from dataclasses import dataclass
from fractions import Fraction as Q
import json
from math import lcm, log2
from pathlib import Path
from random import Random


@dataclass(frozen=True)
class Affine:
    """Weights of opening (first residue) and extending in the two directions."""

    open_x: Q
    ext_x: Q
    open_y: Q
    ext_y: Q
    ordered: bool = False

    def __post_init__(self):
        if min(self.open_x, self.open_y, self.ext_x, self.ext_y) <= 0:
            raise ValueError("All gap weights must be positive")


def check_background(background):
    if sum(background.values()) != 1 or min(background.values(), default=0) <= 0:
        raise ValueError("A background must be normalized and positive on its alphabet")


def lattice(m, n, pair_weight, gap, hit_weight, multiple=True, maximize=False):
    """Weighted nonoverlapping local paths, including exactly one empty annotation.

    If maximize is true, use max-product; otherwise use sum-product.
    Callers can supply the pair factors expected under independent input letters.
    """
    if hit_weight <= 0 or min(m, n) < 0:
        raise ValueError("Use nonnegative lengths and a positive hit weight")
    agg = max if maximize else sum
    prev = [(0, 0, 0, 0)] * (n + 1)
    for i in range(m):
        row = [(0, 0, 0, 0)]
        for j in range(n):
            diag_m, diag_x, diag_y, diag_p = prev[j]
            above_m, above_x, _, above_p = prev[j + 1]
            left_m, left_x, left_y, left_p = row[-1]
            restart = hit_weight * diag_p if multiple else 0
            at_match = pair_weight(i, j) * agg((1, restart, diag_m, diag_x, diag_y))
            at_x = agg((gap.open_x * above_m, gap.ext_x * above_x))
            switch = gap.open_y * left_x if gap.ordered else 0
            at_y = agg((gap.open_y * left_m, gap.ext_y * left_y, switch))
            if maximize:
                prefix = max(left_p, above_p, at_match)
            else:
                prefix = left_p + above_p - diag_p + at_match
            row.append((at_match, at_x, at_y, prefix))
        prev = row
    return agg((1, hit_weight * prev[-1][-1]))


def sequence_weight(x, y, substitutions, gap, hit_weight, multiple=True, maximize=False):
    return lattice(len(x), len(y), lambda i, j: substitutions[x[i], y[j]], gap,
                   hit_weight, multiple, maximize)


def conditioned_normalizer(x, n, target_background, substitutions, gap, hit_weight, multiple=True):
    """Normalizer for fixed query x and target length n, averaging out target letters."""
    check_background(target_background)
    averaged = [sum(p * substitutions[a, b] for b, p in target_background.items()) for a in x]
    return lattice(len(x), n, lambda i, j: averaged[i], gap, hit_weight, multiple)


def joint_conditioned_normalizer(m, n, px, py, substitutions, gap, hit_weight, multiple=True):
    """Normalizer averaging both strings at fixed lengths."""
    check_background(px)
    check_background(py)
    match_weight = sum(p * q * substitutions[a, b] for a, p in px.items() for b, q in py.items())
    return lattice(m, n, lambda i, j: match_weight, gap, hit_weight, multiple)


class GeometricOdds:
    """An independent-length null and an exactly normalized alternative on marked paths."""

    def __init__(self, px, py, ax, ay, substitutions, gap, hit_weight, multiple=True):
        check_background(px)
        check_background(py)
        if not 0 < ax < 1 or not 0 < ay < 1 or hit_weight <= 0:
            raise ValueError("Length continuations must lie in (0,1) and hit weight be positive")
        self.px, self.py, self.ax, self.ay = px, py, ax, ay
        self.bx, self.by = ax * gap.ext_x, ay * gap.ext_y
        if max(self.bx, self.by) >= 1:
            raise ValueError("A single gap-run generating series diverges at this null")
        gx = ax * gap.open_x / (1 - self.bx)
        gy = ay * gap.open_y / (1 - self.by)
        self.match = {(a, b): ax * ay * p * q * substitutions[a, b]
                      for a, p in px.items() for b, q in py.items()}
        if min(self.match.values()) <= 0:
            raise ValueError("Use strictly positive substitution weights")
        r = sum(self.match.values())
        separators = {"": 1, "X": gx, "Y": gy}
        if gap.ordered:
            separators["XY"] = gx * gy
        self.repeat = {block: r * weight for block, weight in separators.items()}
        continuation = sum(self.repeat.values())
        if continuation >= 1:
            raise ValueError("Core score weights diverge at this geometric null")
        self.core_mass = r / (1 - continuation)
        self.spacer_mass = 1 / ((1 - ax) * (1 - ay))
        self.v = hit_weight * self.spacer_mass * self.core_mass
        self.multiple = multiple
        if multiple and self.v >= 1:
            raise ValueError("The sum over multiple hits diverges at this geometric null")
        self.normalizer = 1 / (1 - self.v) if multiple else 1 + self.v
        self.repeat[None] = 1 - continuation

    def null_prob(self, x, y):
        mass = (1 - self.ax) * (1 - self.ay)
        for a in x:
            mass *= self.ax * self.px[a]
        for b in y:
            mass *= self.ay * self.py[b]
        return mass

    def sample(self, rng):
        """Return two words and a tuple of (start-x, start-y, core operation string) records."""
        h = geom(self.v, rng) if self.multiple else int(bernoulli(self.v / (1 + self.v), rng))
        xs, ys, hits = [], [], []

        def emit_row(out, frequencies, count):
            out.extend(weighted_choice(frequencies, rng) for _ in range(count))

        def spacer():
            emit_row(xs, self.px, geom(self.ax, rng))
            emit_row(ys, self.py, geom(self.ay, rng))

        spacer()
        for _ in range(h):
            i, j = len(xs), len(ys)
            operations = []
            while True:
                a, b = weighted_choice(self.match, rng)
                xs.append(a)
                ys.append(b)
                operations.append("M")
                block = weighted_choice(self.repeat, rng)
                if block is None:
                    break
                if "X" in block:
                    k = 1 + geom(self.bx, rng)
                    emit_row(xs, self.px, k)
                    operations.extend("X" * k)
                if "Y" in block:
                    k = 1 + geom(self.by, rng)
                    emit_row(ys, self.py, k)
                    operations.extend("Y" * k)
            hits.append((i, j, "".join(operations)))
            spacer()
        return "".join(xs), "".join(ys), tuple(hits)


def bernoulli(probability, rng):
    return rng.randrange(probability.denominator) < probability.numerator


def geom(probability, rng):
    length = 0
    while bernoulli(probability, rng):
        length += 1
    return length


def weighted_choice(weight, rng):
    denominator = lcm(*(Q(value).denominator for value in weight.values()))
    counts = [(key, int(value * denominator)) for key, value in weight.items()]
    draw = rng.randrange(sum(count for _, count in counts))
    for key, count in counts:
        if draw < count:
            return key
        draw -= count
    raise AssertionError("Positive weights must support a draw")


def read_background(path):
    values = json.loads(path.read_text(), parse_float=Q)
    if not isinstance(values, dict) or any(
        len(symbol) != 1 or symbol != symbol.upper() for symbol in values
    ):
        raise ValueError("Use a JSON object keyed by single uppercase symbols")
    if any(type(value) not in (int, str, Q) for value in values.values()):
        raise ValueError("Background probabilities must be numbers or rational strings")
    try:
        background = {symbol: Q(value) for symbol, value in values.items()}
    except (ValueError, ZeroDivisionError) as error:
        raise ValueError("Invalid rational background probability") from error
    check_background(background)
    return background


def read_matrix(path, base):
    lines = [line.split() for line in path.read_text().splitlines()
             if line.strip() and not line.lstrip().startswith("#")]
    if not lines:
        raise ValueError("The substitution matrix is empty")
    alphabet = lines[0]
    rows = lines[1:]
    if (len(set(alphabet)) != len(alphabet) or {row[0] for row in rows} != set(alphabet)
            or len(rows) != len(alphabet)
            or any(len(row) != len(alphabet) + 1 for row in rows)):
        raise ValueError("The matrix must be square with matching row and column labels")
    return {(row[0], a): base ** int(score)
            for row in rows for a, score in zip(alphabet, row[1:])}


def read_fasta(path):
    with path.open() as stream:
        name, fragments = None, []
        for line in stream:
            line = line.strip()
            if not line:
                continue
            if line.startswith(">"):
                if name is not None:
                    yield name, "".join(fragments).upper()
                tokens = line[1:].split()
                if not tokens:
                    raise ValueError("A FASTA header must have an ID")
                name, fragments = tokens[0], []
            elif name is None:
                raise ValueError("FASTA sequence before its first header")
            else:
                fragments.append(line)
        if name is not None:
            yield name, "".join(fragments).upper()


def bit_score(ratio):
    return log2(ratio.numerator) - log2(ratio.denominator)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("query")
    parser.add_argument("target", nargs="?")
    parser.add_argument("--targets-fasta", type=Path)
    parser.add_argument("--candidate-ids", type=Path, help="One ID per line, as in BLAST outfmt 6 sseqid")
    parser.add_argument("--matrix", type=Path, help="Integer substitution matrix in BLAST text format")
    parser.add_argument("--background", type=Path, help="JSON object mapping symbols to probabilities")
    parser.add_argument("--alphabet", default="ACGT")
    parser.add_argument("--match", type=int, default=1)
    parser.add_argument("--mismatch", type=int, default=-1)
    parser.add_argument("--gap-open", type=int, default=3)
    parser.add_argument("--gap-extend", type=int, default=1)
    parser.add_argument("--base", type=Q, default=Q(2))
    parser.add_argument("--hit-weight", type=Q, default=Q(1, 4))
    parser.add_argument("--single", action="store_true")
    parser.add_argument("--ordered-gaps", action="store_true")
    parser.add_argument("--geometric", nargs=2, type=Q, metavar=("QUERY", "TARGET"))
    parser.add_argument("--seed", type=int, default=0)
    args = parser.parse_args()
    if args.base <= 1 or min(args.gap_open, args.gap_extend) < 0:
        parser.error("Use base > 1 and nonnegative gap penalties")
    if (args.target is None) == (args.targets_fasta is None):
        parser.error("Give a target word or --targets-fasta")
    if args.hit_weight <= 0:
        parser.error("Use a positive hit weight")
    if args.candidate_ids and args.targets_fasta is None:
        parser.error("--candidate-ids requires --targets-fasta")
    x = args.query.upper()
    opening = args.base ** (-args.gap_open - args.gap_extend)
    extension = args.base ** -args.gap_extend
    gap = Affine(opening, extension, opening, extension, args.ordered_gaps)
    try:
        letters = sorted(set(args.alphabet.upper()))
        p = read_background(args.background) if args.background else {a: Q(1, len(letters)) for a in letters}
        check_background(p)
        score = (read_matrix(args.matrix, args.base) if args.matrix else
                 {(a, b): args.base ** (args.match if a == b else args.mismatch)
                  for a in p for b in p})
        if any((a, b) not in score for a in p for b in p):
            raise ValueError("The substitution matrix must cover the background alphabet")
        options = score, gap, args.hit_weight, not args.single
        if set(x) - p.keys():
            raise ValueError("The query must use the background alphabet")
        law = GeometricOdds(p, p, *args.geometric, *options) if args.geometric else None
        lengths = {}

        def score_target(y):
            if set(y) - p.keys():
                raise ValueError("The target must use the background alphabet")
            if law:
                z = law.normalizer
            else:
                if len(y) not in lengths:
                    lengths[len(y)] = conditioned_normalizer(x, len(y), p, *options)
                z = lengths[len(y)]
            forward = sequence_weight(x, y, *options) / z
            viterbi = sequence_weight(x, y, *options, maximize=True) / z
            return forward, viterbi, z

        if args.target is not None:
            forward, viterbi, z = score_target(args.target.upper())
            sampled = law.sample(Random(args.seed)) if law else None
            result = {"log2_normalizer": bit_score(z), "forward_bits": bit_score(forward),
                      "viterbi_path_bits": bit_score(viterbi), "geometric_sample": sampled}
        else:
            selected = None
            if args.candidate_ids:
                selected = {line.split()[0] for line in args.candidate_ids.read_text().splitlines()
                            if line.strip()}
            hits = []
            found = set()
            for name, y in read_fasta(args.targets_fasta):
                if selected is None or name in selected:
                    if name in found:
                        raise ValueError(f"Duplicate target ID {name}")
                    found.add(name)
                    forward, viterbi, _ = score_target(y)
                    hits.append((forward, name, viterbi))
            if selected is not None and found != selected:
                raise ValueError(f"Missing FASTA ID {min(selected - found)}")
            hits.sort(key=lambda hit: (-hit[0], hit[1]))
            result = [{"id": name, "forward_bits": bit_score(forward),
                       "viterbi_path_bits": bit_score(viterbi)}
                      for forward, name, viterbi in hits]
    except (KeyError, ValueError, OSError) as error:
        parser.error(str(error))
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
