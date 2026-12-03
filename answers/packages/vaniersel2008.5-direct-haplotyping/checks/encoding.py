"""Affine-space recognition and homozygous tagging for the PH reduction."""

from dataclasses import dataclass
from itertools import combinations, product


def dot(left: int, right: int) -> int:
    return (left & right).bit_count() % 2


def span_basis(vectors):
    """Row echelon basis, keyed by the highest set bit of each row."""
    basis = {}
    for vector in vectors:
        while vector:
            pivot = vector.bit_length() - 1
            if pivot not in basis:
                basis[pivot] = vector
                break
            vector ^= basis[pivot]
    return basis


def in_span(vector, basis):
    while vector:
        pivot = vector.bit_length() - 1
        if pivot not in basis:
            return False
        vector ^= basis[pivot]
    return True


@dataclass(frozen=True)
class Affine:
    offset: int
    directions: tuple[int, ...]

    def contains(self, vector):
        return in_span(vector ^ self.offset, span_basis(self.directions))

    def intersect(self, other):
        """Solve for coefficients of one point in both affine spaces."""
        vectors = self.directions + other.directions
        offset = self.offset ^ other.offset
        width = max([offset.bit_length()] + [v.bit_length() for v in vectors])
        solution = solve(len(vectors), [
            (sum(((v >> pos) & 1) << j for j, v in enumerate(vectors)),
             (offset >> pos) & 1)
            for pos in range(width)
        ])
        if solution is None:
            return None
        return Affine(self.offset ^ combine(self.directions, solution.offset),
                      tuple(combine(self.directions, v) for v in solution.directions))

    def issubset(self, other):
        basis = span_basis(other.directions)
        return (in_span(self.offset ^ other.offset, basis)
                and all(in_span(v, basis) for v in self.directions))


def combine(vectors, coefficients):
    result = 0
    for j, vector in enumerate(vectors):
        if (coefficients >> j) & 1:
            result ^= vector
    return result


def solve(width, equations):
    """Solve mask·x = rhs over F2, returning an affine space or None."""
    basis = {}
    for mask, rhs in equations:
        while mask:
            pivot = mask.bit_length() - 1
            if pivot not in basis:
                basis[pivot] = mask, rhs
                break
            other, value = basis[pivot]
            mask ^= other
            rhs ^= value
        if not mask and rhs:
            return None

    def fill(initial, homogeneous):
        for pivot, (mask, rhs) in sorted(basis.items()):
            if dot(initial, mask) != (0 if homogeneous else rhs):
                initial |= 1 << pivot
        return initial

    return Affine(fill(0, False), tuple(fill(1 << c, True)
                                       for c in range(width) if c not in basis))


def compatibility(row):
    return Affine(sum(1 << c for c, entry in enumerate(row) if entry == "1"),
                  tuple(1 << c for c, entry in enumerate(row) if entry == "2"))


def phase_masks(rows):
    """Coordinates of each site's relative phase for its row, with zero anchors."""
    positions = []
    next_bit = 0
    for row in rows:
        sites = [c for c, entry in enumerate(row) if entry == "2"]
        positions.append({site: 1 << (next_bit + j)
                          for j, site in enumerate(sites[1:])})
        next_bit += max(0, len(sites) - 1)
    return positions, next_bit


def perfect_phases(rows, positions, width):
    equations = []
    parity = ({("0", "0"), ("1", "1")}, {("0", "1"), ("1", "0")})
    for i, j in combinations(range(len(rows[0]) if rows else 0), 2):
        background = set()
        owners = []
        for row, relative in zip(rows, positions):
            if row[i] == row[j] == "2":
                owners.append(relative.get(i, 0) ^ relative.get(j, 0))
            else:
                left = "01" if row[i] == "2" else row[i]
                right = "01" if row[j] == "2" else row[j]
                background.update(product(left, right))
        if len(background) == 4:
            return None
        if owners:
            reference = owners[0]
            equations.extend((reference ^ owner, 0) for owner in owners[1:])
            for p in (0, 1):
                if parity[1 - p] <= background:
                    equations.append((reference, 1 - p))
    return solve(width, equations)


def allowed_endpoints(row, positions, phase):
    cube = compatibility(row)

    def unpack(vector):
        return sum(1 << col for col, mask in positions.items() if vector & mask)

    generators = [unpack(vector) for vector in phase.directions]
    # Complementing the endpoint on every heterozygous site retains relative phase.
    generators.append(sum(cube.directions))
    return Affine(cube.offset ^ unpack(phase.offset), tuple(span_basis(generators).values()))


@dataclass(frozen=True)
class Encoding:
    status: str
    target: tuple[str, ...] = ()
    tags: tuple[str, ...] = ()
    allowed: tuple[Affine, ...] = ()


def tag_encoding(rows):
    """Return a target matrix or which mathematical hypothesis failed."""
    positions, width = phase_masks(rows)
    phase = perfect_phases(rows, positions, width)
    if phase is None:
        return Encoding("infeasible")
    projection_dimensions = sum(
        len(span_basis(v & sum(relative.values()) for v in phase.directions))
        for relative in positions
    )
    if projection_dimensions != len(phase.directions):
        return Encoding("coupled")

    allowed = tuple(allowed_endpoints(row, relative, phase)
                    for row, relative in zip(rows, positions))
    cubes = tuple(map(compatibility, rows))
    pairs = list(combinations(range(len(rows)), 2))
    components = list(range(len(rows)))
    for i, j in pairs:
        if allowed[i].intersect(allowed[j]) is not None:
            old, new = components[j], components[i]
            components = [new if label == old else label for label in components]
    for i, j in pairs:
        if components[i] != components[j]:
            continue
        shared = cubes[i].intersect(cubes[j])
        if shared is not None and not (shared.issubset(allowed[i]) and shared.issubset(allowed[j])):
            return Encoding("shared forbidden endpoint")

    labels = {label: i for i, label in enumerate(sorted(set(components)))}
    bits = (len(labels) - 1).bit_length() if labels else 0
    tags = tuple(format(labels[label], f"0{bits}b") if bits else "" for label in components)
    return Encoding("encoded", tuple(row + tag for row, tag in zip(rows, tags)), tags, allowed)


def lift_explanation(width, encoding, selected_pairs):
    """Extend each selected endpoint by the shared tag of its row."""
    if encoding.status != "encoded":
        raise ValueError("this matrix did not meet the tagging criterion")
    return {endpoint | (int(tag[::-1] or "0", 2) << width)
            for tag, pair in zip(encoding.tags, selected_pairs, strict=True)
            for endpoint in pair}


def decode_explanation(rows, encoding, selected_pairs):
    """Convert one selected PH pair per tagged row to an MPPH explanation."""
    if encoding.status != "encoded":
        raise ValueError("this matrix did not meet the tagging criterion")
    repaired = set()
    for row, allowed, pair in zip(rows, encoding.allowed, selected_pairs, strict=True):
        # Column zero is stored in the least significant position.
        suffix_mask = (1 << len(row)) - 1
        endpoints = [endpoint & suffix_mask for endpoint in pair]
        if not allowed.contains(endpoints[0]):
            first = allowed.offset
            second = first ^ sum(1 << c for c, entry in enumerate(row) if entry == "2")
            endpoints = [first, second]
        repaired.update(endpoints)
    return repaired
