"""Exact checks for full substitution matrices with affine gap costs."""
from fractions import Fraction
from itertools import combinations, product


def symmetric(alphabet, triangle):
    matrix = {}
    rows = triangle.strip().splitlines()
    assert len(rows) == len(alphabet)
    for i, row in enumerate(rows):
        values = [int(x) for x in row.split()]
        assert len(values) == len(alphabet) - i
        for a, value in zip(alphabet[i:], values):
            matrix[alphabet[i], a] = matrix[a, alphabet[i]] = value
    return matrix


DNA = "ACGT"
HOXD70 = symmetric(DNA, """
91 -114 -31 -123
100 -125 -31
100 -114
91
""")
# Canonical amino acids, upper triangle of the BLOSUM62 distribution.
# https://github.com/biopython/biopython/blob/master/Bio/Align/substitution_matrices/data/BLOSUM62
PROTEIN = "ARNDCQEGHILKMFPSTWYV"
BLOSUM62 = symmetric(PROTEIN, """
4 -1 -2 -2 0 -1 -1 0 -2 -1 -1 -1 -1 -2 -1 1 0 -3 -2 0
5 0 -2 -3 1 0 -2 0 -3 -2 2 -1 -3 -2 -1 -1 -3 -2 -3
6 1 -3 0 0 0 1 -3 -3 0 -2 -3 -2 1 0 -4 -2 -3
6 -3 0 2 -1 -1 -3 -4 -1 -3 -3 -1 0 -1 -4 -3 -3
9 -3 -4 -3 -3 -1 -1 -3 -1 -2 -3 -1 -1 -2 -2 -1
5 2 -2 0 -3 -2 1 0 -3 -1 0 -1 -2 -1 -2
5 -2 0 -3 -3 1 -2 -3 -1 0 -1 -3 -2 -2
6 -2 -4 -4 -2 -3 -3 -2 0 -2 -2 -3 -3
8 -3 -3 -1 -2 -1 -2 -1 -2 -2 2 -3
4 2 -3 1 0 -3 -2 -1 -3 -1 3
4 -2 2 0 -3 -2 -1 -2 -1 1
5 -1 -3 -1 0 -1 -3 -2 -2
5 0 -2 -1 -1 -1 -1 1
6 -4 -2 -2 1 3 -1
7 -1 -1 -4 -3 -2
4 1 -3 -2 -2
5 -2 -2 0
11 2 -3
7 -1
4
""")


def margins(alphabet, matrix, opening, extension, marker):
    """Margins for the four strict inequalities, in doubled normalized units."""
    e = {a: 2 * extension + matrix[a, a] for a in alphabet}
    g = 2 * opening
    differences, atoms, crosses = [], [], []
    for a, b in combinations(alphabet, 2):
        c = matrix[a, a] + matrix[b, b] - 2 * matrix[a, b]
        differences.append(c - abs(e[a] - e[b]))
        atoms.append(e[a] + e[b] + 2 * g - c)
        if marker in (a, b):
            crosses.append(c - max(e[a], e[b]))
    return min(differences), min(atoms), min(crosses), g - e[marker]


def best_summaries(x, y, matrix, extension, opening):
    """Maximize raw matrix score less extension per space and opening per run.
    Ties retain all distinct triples (diagonal score, gap positions, gap runs).
    Fractions are scaled once before the dynamic program.
    """
    from math import lcm
    e, g = Fraction(extension), Fraction(opening)
    den = lcm(e.denominator, g.denominator)
    ei, gi = int(e * den), int(g * den)

    def best(vectors):
        scored = {v: den * v[0] - ei * v[1] - gi * v[2] for v in vectors}
        maximum = max(scored.values(), default=None)
        return {v for v, score in scored.items() if score == maximum}

    def step(states, mode, gain=0):
        for previous, summaries in enumerate(states):
            for score, spaces, runs in summaries:
                yield (score + gain, spaces + (mode != 0), runs + (mode != 0 and mode != previous))

    prev = []
    for i in range(len(x) + 1):
        row = []
        for j in range(len(y) + 1):
            if i == j == 0:
                row.append(({(0, 0, 0)}, set(), set()))
                continue
            pair = best(step(prev[j-1], 0, matrix[x[i-1], y[j-1]])) if i and j else set()
            delete = best(step(prev[j], 1)) if i else set()
            insert = best(step(row[-1], 2)) if j else set()
            row.append((pair, delete, insert))
        prev = row
    return best(set.union(*prev[-1]))


# Ungapped CG9935-RA introns from Dewey et al., doi:10.1371/journal.pcbi.0020073.
FLY = ("GTAAGTTTGTTTATATTTTTTTTTTTTTGAAGTGACAAATAGCACTTATAAATATACTTAG",
       "GTTCGTTAACACATGAAATTCCATCGCCTGATTGTTCACTATCTAACTAACGAATTTTAG")


# Canonical human hemoglobin alpha and beta, UniProt P69905 and P68871, SV 2.
GLOBIN = (
    "MVLSPADKTNVKAAWGKVGAHAGEYGAEALERMFLSFPTTKTYFPHFDLSHGSAQVKGHG"
    "KKVADALTNAVAHVDDMPNALSALSDLHAHKLRVDPVNFKLLSHCLLVTLAAHLPAEFTP"
    "AVHASLDKFLASVSTVLTSKYR",
    "MVHLTPEEKSAVTALWGKVNVDEVGGEALGRLLVVYPWTQRFFESFGDLSTPDAVMGNPK"
    "VKAHGKKVLGAFSDGLAHLDNLKGTFATLSELHCDKLHVDPENFRLLGNVLVCVLAHHFG"
    "KEFTPPVQAAYQKVVAGVANALAHKYH",
)


def optimal_pair_support(x, y, matrix, extension, opening):
    """Return the optimal score, number of paths, and intersection/union sizes
    of their sets of aligned residue pairs. All terminal gaps are charged.
    """
    def best(entries):
        entries = [entry for entry in entries if entry is not None]
        if not entries:
            return None
        score = max(value for value, _ in entries)
        return score, sum(count for value, count in entries if value == score)

    def extend(states, mode, increment):
        return best((entry[0] + increment - (opening if mode and mode != old else 0),
                     entry[1])
                    for old, entry in enumerate(states) if entry is not None)

    def prefixes(a, b):
        table = []
        previous = []
        for i in range(len(a) + 1):
            row = []
            for j in range(len(b) + 1):
                if i == 0 and j == 0:
                    row.append(((0, 1), None, None))
                    continue
                diagonal = extend(previous[j-1], 0, matrix[a[i-1], b[j-1]]) if i and j else None
                deletion = extend(previous[j], 1, -extension) if i else None
                insertion = extend(row[j-1], 2, -extension) if j else None
                row.append((diagonal, deletion, insertion))
            table.append([best(states) for states in row])
            previous = row
        return table

    prefix = prefixes(x, y)
    suffix = prefixes(x[::-1], y[::-1])
    score, paths = prefix[-1][-1]
    possible = required = 0
    for i, a in enumerate(x):
        for j, b in enumerate(y):
            before, left_count = prefix[i][j]
            after, right_count = suffix[len(x)-1-i][len(y)-1-j]
            # A diagonal terminates a gap run on either side. Every optimal
            # path through it splits uniquely into these two shorter paths.
            if before + matrix[a, b] + after == score:
                possible += 1
                required += (left_count * right_count == paths)
    return score, paths, required, possible


def search_radius(rows, matrix, center, e, g):
    """Start with a box of relative radius one. Every strict improvement
    at a corner supplies a smaller rational radius at which the paths tie.
    """
    radius = Fraction(1)
    while True:
        old = radius
        for se, sg in product((-1, 1), repeat=2):
            et, gt = e * (1 + se * radius), g * (1 + sg * radius)
            for score, spaces, runs in best_summaries(*rows, matrix, et, gt):
                ds, dl, dr = score-center[0], spaces-center[1], runs-center[2]
                if ds - et*dl - gt*dr > 0:
                    crossing = Fraction(ds - e*dl - g*dr, se*e*dl + sg*g*dr)
                    radius = min(radius, crossing)
        if old == radius:
            return radius


def check_switch():
    # Each oriented substitution occurs once. The marker A also occurs
    # three times inside each payload.
    pairs = [p for a, b in combinations(DNA, 2) for p in ((a,b), (b,a))]
    pairs += [("C",""), ("","C")]
    guards = ("GCCTCCCT GTCGTGCC CCTCCCGC TTGTGCTG CCTTCCTG GCCCTTCG CCTCTTGG "
              "TCCTGGCG GTTCTCTG GTGGTGCG TTTCCGGG CTCGTCTT GTGTTCTC").split()
    front, back = "TTGTTGTCTTTGCCCCTTGTC", "GCGCGGTGCCGCCTTTGCCCG"
    def wrap(parts):
        return front + parts[0] + "".join(h + a for h, a in zip(guards, parts[1:])) + back
    p, q = map(wrap, zip(*pairs))
    x, y = "A"*144 + p, q + "A"*144
    assert sorted(x) == sorted(y) and len(x) == 303 and p.count("A") == 3
    marker, core = (13104, 318, 2), (13065, 290, 4)
    for g, target in ((400, {core}), (Fraction(801,2), {core,marker}), (401,{marker})):
        assert best_summaries(x,y,HOXD70,30,g) == target
    cheap = {(a, b): 6 if a == b else -3 for a, b in product(DNA, repeat=2)}
    for length in (141, 142, 143):
        low_marker = (6*(length+3), 312, 8)
        low_core = (840, 2*(length+1), 4)
        alternatives = {low_marker, low_core}
        score = lambda v: v[0]-v[1]-v[2]
        target = {v for v in alternatives if score(v) == max(map(score, alternatives))}
        assert best_summaries("A"*length+p,q+"A"*length,cheap,1,1) == target
    print("303-base full-matrix switch: tie at gap opening 400.5.")


def check():
    check_switch()
    for args in ((DNA, HOXD70, 400, 30, "A"), (PROTEIN, BLOSUM62, 11, 1, "P")):
        values = margins(*args)
        assert values == ((244, 1470, 93, 649) if args[0] == DNA else (2, 40, 4, 13))
        print(f"{len(args[0])} letters, marker {args[-1]}, doubled margins {values}")
    e, g = 30, 400
    center = best_summaries(*FLY, HOXD70, e, g)
    assert center == {(263, 5, 2)}
    base, = center
    radius = search_radius(FLY, HOXD70, base, e, g)
    assert radius == Fraction(141, 710)
    for se, sg in product((-1, 1), repeat=2):
        best = best_summaries(*FLY, HOXD70, e*(1+se*radius), g*(1+sg*radius))
        assert best == (center | {(1401, 39, 3)} if se == sg == -1 else center)
    print(f"Fly introns: unique {base}; exact relative stability radius {radius}.")
    globin = best_summaries(*GLOBIN, BLOSUM62, 1, 11)
    assert globin == {(324, 9, 3), (335, 9, 4)}
    assert best_summaries(*GLOBIN, BLOSUM62, 1, Fraction(1099,100)) == {(335,9,4)}
    assert best_summaries(*GLOBIN, BLOSUM62, 1, Fraction(1101,100)) == {(324,9,3)}
    assert optimal_pair_support(*FLY, HOXD70, 30, 400) == (-687, 1, 58, 58)
    assert optimal_pair_support(*GLOBIN, BLOSUM62, 1, 11) == (282, 3, 136, 144)
    print("Fly introns: one optimal path with 58 aligned pairs.")
    print("Human globins: three optimal paths, 136 shared pairs and 144 possible pairs.")


if __name__ == "__main__":
    check()
