"""Paired support collapse experiment on simulated DNA and estimated gene trees."""
import argparse
import csv
import hashlib
import itertools
import math
from pathlib import Path
from concurrent.futures import ProcessPoolExecutor
import random
import re
import subprocess
import sys
from tempfile import TemporaryDirectory

TAXA = "ABCDEFGHO"
TREE = "((((A,B),(C,D)),((E,F),(G,H))),O);"
DONOR = "(((B,(C,D)),(((A,E),F),(G,H))),O);"
CASES = list(itertools.product((3, 10), (1, 3), (100, 500), range(32)))
LOCI = 100
CUTOFFS = ("0", "0.75")


def population(lines, start, end, rng):
    """Run a rate-one-per-pair coalescent on a population interval."""
    while len(lines) > 1:
        n = len(lines)
        start -= math.log1p(-rng.random()) / math.comb(n, 2)
        if start >= end:
            break
        a = lines.pop(int(n * rng.random()))
        b = lines.pop(int((n - 1) * rng.random()))
        lines.append((start, (a, b)))
    return lines


def gene(d, gamma, rng):
    pop = {i: [(0, i)] for i in TAXA}
    destination = "E" if rng.random() < gamma else "B"
    pop[destination] += pop["A"]
    pairs = [population(pop["B"], .5, .5+d, rng), pop["C"]+pop["D"],
             population(pop["E"], .5, .5+d, rng), pop["F"], pop["G"]+pop["H"]]
    a = population(pairs[0], .5+d, .5+2*d, rng)
    b = population(pairs[1], .5+d, .5+2*d, rng)
    c = population(pairs[2]+pairs[3], .5+d, .5+2*d, rng)
    e = population(pairs[4], .5+d, .5+2*d, rng)
    left = population(a+b, .5+2*d, .5+3*d, rng)
    right = population(c+e, .5+2*d, .5+3*d, rng)
    group = population(left+right, .5+3*d, 1.5+3*d, rng)
    return population(group+pop["O"], 1.5+3*d, math.inf, rng)[0]


def alignment(tree, sites, rng):
    leaves = {}

    def descend(node, seq):
        age, children = node
        if isinstance(children, str):
            leaves[children] = ''.join("ACGT"[b] for b in seq)
            return
        for child in children:
            # JC69 with mean 0.04 substitutions per site per coalescent unit.
            q = -.75 * math.expm1(-4 * .04 * (age - child[0])/3)
            descend(child, [(b+1+int(3*rng.random())) % 4 if rng.random() < q else b
                            for b in seq])

    descend(tree, [int(4*rng.random()) for _ in range(sites)])
    return f"{len(TAXA)} {sites}\n" + ''.join(f"{i} {leaves[i]}\n" for i in TAXA)


def estimate(task):
    case, fasttree, folder = task
    depth, minor, sites, rep = case
    seed = 15390000 + CASES.index(case)
    rng = random.Random(seed)
    data = ''.join(alignment(gene(depth/10, minor/10, rng), sites, rng)
                   for _ in range(LOCI))
    result = subprocess.run([fasttree, "-quiet", "-nt", "-seed", str(seed), "-n", str(LOCI)],
                            input=data, text=True, check=True, capture_output=True)
    assert len(result.stdout.splitlines()) == LOCI
    with (folder / f"{seed}.nwk").open('x') as out:
        out.write(result.stdout)
    return seed, hashlib.sha256(result.stdout.encode()).hexdigest()

def parse(text):
    """Read the subset of Newick printed by FastTree and CAMUS into nested tuples."""
    position = 0

    def node():
        nonlocal position
        if text[position] == '(':
            children = []
            while text[position] in '(,':
                position += 1
                children.append(node())
            assert text[position] == ')'
            position += 1
            tree = tuple(children)
        else:
            match = re.match(r'[A-HO]|#H1', text[position:])
            assert match
            tree = match.group()
            position += len(tree)
        match = re.match(r'(#H1|[0-9.]+)?(?::[0-9.eE+-]+)?', text[position:])
        position += len(match.group())
        label = match[1]
        if label == '#H1':
            assert len(tree) == 1
            return ('hybrid', tree[0])
        if label is not None:
            return ('support', float(label), tree)
        return tree

    answer = node()
    assert text[position:] == ';'
    return answer


def nodes(tree):
    yield tree
    if isinstance(tree, tuple):
        for child in tree:
            yield from nodes(child)


def clusters(tree, cutoff=0):
    """Encode proper nontrivial clusters as masks, retaining unannotated edges."""
    parts = set()

    def get(t):
        if t is None:
            return 0
        if isinstance(t, str):
            return 1 << TAXA.index(t)
        support = 1
        if t[0] == 'support':
            _, support, t = t
        bits = 0
        for child in t:
            mask = get(child)
            assert not bits & mask
            bits |= mask
        if support >= cutoff and 1 < bits.bit_count() < len(TAXA):
            parts.add(bits)
        return bits

    assert get(tree) == 2**len(TAXA)-1
    return frozenset(parts)


BASE = parse(TREE)
FIXED = clusters(BASE)
TRUE = FIXED | clusters(parse(DONOR))
FOURS = [sum(q) for q in itertools.combinations([1 << i for i in range(len(TAXA))], 4)]
SPLITS = {mask: {(q, min(mask & q, q ^ (mask & q))) for q in FOURS
                 if (mask & q).bit_count() == 2} for mask in range(2**len(TAXA))}


def quartets(parts):
    return set().union(*(SPLITS[m] for m in parts))


CONSTRAINT = quartets(FIXED)


def moves():
    """Map each alternative tree to the quartet gain set and softwired error."""
    choices = {FIXED}
    edges = list(nodes(BASE))[1:]
    for source, target in itertools.permutations(edges, 2):
        if source in nodes(target):
            continue

        def regraft(t):
            if t == target:
                return None
            sub = tuple(map(regraft, t)) if isinstance(t, tuple) else t
            return (sub, target) if t == source else sub

        choices.add(clusters(regraft(BASE)))
    assert clusters(parse(DONOR)) in choices
    return {c: (quartets(c)-CONSTRAINT, len((c | FIXED) ^ TRUE)) for c in choices}


CANDIDATES = moves()


def alternative(tree):
    """Resolve the incoming edges of the returned hybrid independently."""
    if tree == TREE:
        return FIXED
    ext = parse(tree)
    hybrid, = (t[1] for t in nodes(ext) if isinstance(t, tuple) and t[0] == 'hybrid')
    assert list(nodes(ext)).count('#H1') == 1

    def choose(t, donor):
        if t == '#H1':
            return hybrid if donor else None
        if isinstance(t, str):
            return t
        if t[0] == 'hybrid':
            return None if donor else hybrid
        return tuple(choose(c, donor) for c in t)

    parents = [clusters(choose(ext, b)) for b in (False, True)]
    parents.remove(FIXED)
    alt, = parents
    assert alt in CANDIDATES
    return alt


def filters(trees, cutoff):
    """Enumerate the possible filtered inputs at t=1/2, including tied leaders."""
    counts = {}
    for tree in trees:
        for q, split in quartets(clusters(tree, cutoff)):
            record = counts.setdefault(q, {})
            record[split] = record.get(split, 0) + 1
    options = []
    for q, record in counts.items():
        ordered = sorted(record.values(), reverse=True) + [0, 0]
        a, b, c = ordered[:3]
        if b > 3*c:
            options.append([{(q, s): n for s, n in record.items() if n >= b}])
        else:
            options.append([{(q, s): n} for s, n in record.items() if n == a])
    for selection in itertools.product(*options):
        yield {key: val for part in selection for key, val in part.items()
               if key not in CONSTRAINT}


def optimize(trees, cutoff):
    """Enumerate all optimal placements, choosing the tree when gain is zero."""
    possible = set()
    for weights in filters(trees, cutoff):
        gains = {alt: sum(weights.get(q, 0) for q in delta)
                 for alt, (delta, _) in CANDIDATES.items()}
        best = max(gains.values())
        if best == 0:
            possible.add((0, FIXED))
        else:
            possible.update((best, alt) for alt, g in gains.items() if g == best)
    return possible


def fit(binary, genes, cutoff):
    with TemporaryDirectory(dir=genes.parent) as work:
        root = Path(work)
        (root / 'tree').write_text(TREE+'\n')
        run = subprocess.run([binary, '-o', 'fit', '-n', '1', '-q', '2', '-t', '0.5',
                              '-s', cutoff, 'tree', genes], cwd=root, text=True,
                             capture_output=True, check=True)
    rows = list(csv.reader(run.stdout.splitlines()))[1:]
    assert rows[0][2] == TREE
    if len(rows) == 1:
        return 0, TREE
    assert rows[1][0] == '1'
    gain = int(re.search(r'dp scored (\d+) at root with 1 edges', run.stderr)[1])
    return gain, rows[1][2]


def check_case(task):
    case, binary, folder, saved_pair = task
    seed = 15390000 + CASES.index(case)
    genes = (folder / f"{seed}.nwk").resolve()
    digest = hashlib.sha256(genes.read_bytes()).hexdigest()
    trees = list(map(parse, genes.read_text().splitlines()))
    assert len(trees) == LOCI
    rows = []
    for cutoff, saved in zip(CUTOFFS, saved_pair, strict=True):
        possible = optimize(trees, float(cutoff))
        assert (int(saved[9]), alternative(saved[10])) in possible
        gain, net = fit(binary, genes, cutoff)
        alt = alternative(net)
        assert (gain, alt) in possible, (seed, cutoff, gain, net, {g for g, _ in possible})
        losses = [CANDIDATES[c][1] for _, c in possible]
        rows.append([*case, seed, digest, cutoff, min(losses), max(losses),
                     gain, net, CANDIDATES[alt][1]])
    return rows

WITNESSES = (15390160, 15390184)


def matrix(folder):
    """Every distinct alternative tree, its extra clades and raw gains."""
    inputs = []
    for seed in WITNESSES:
        data = (folder / f"{seed}.nwk").read_text().splitlines()
        trees = list(map(parse, data))
        for cutoff in CUTOFFS:
            unique, = filters(trees, float(cutoff))
            inputs.append(unique)
    rows = []
    for alt in sorted(CANDIDATES, key=lambda x: sorted(x)):
        delta, _ = CANDIDATES[alt]
        gains = [sum(w.get(q, 0) for q in delta) for w in inputs]
        rows.append(f"({sorted(alt-FIXED)}, {', '.join(map(str, gains))})")
    return "[\n    " + ",\n    ".join(rows) + "]"


HEAD = "depth10 minor10 sites replicate seed sha256 cutoff minimum maximum gain network loss".split()
ROOT = Path(__file__).resolve().parents[1]
SAVED = ROOT / 'checks' / 'pairs.csv'


def summarize(rows):
    pairs = {}
    for case, a, b in zip(CASES, rows[::2], rows[1::2], strict=True):
        assert a[:6] == b[:6] and tuple(map(int, a[:4])) == case
        assert int(a[4]) == 15390000 + CASES.index(case)
        assert (a[6], b[6]) == CUTOFFS
        for line in (a, b):
            lo, hi, gain = map(int, line[7:10])
            loss = int(line[11])
            alt = alternative(line[10])
            assert (gain == 0) == (alt == FIXED)
            assert CANDIDATES[alt][1] == loss and 0 <= lo <= loss <= hi
        pairs.setdefault(case[:3], []).append((a, b))
    stats = []
    for key, group in pairs.items():
        before = [int(a[-1]) for a, b in group]
        after = [int(b[-1]) for a, b in group]
        result = (sum(before), sum(after), before.count(0), after.count(0),
                  sum(int(b[8]) < int(a[7]) for a, b in group),
                  sum(int(b[7]) > int(a[8]) for a, b in group))
        stats.append(result)
        print(*key, *result)
    return stats


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--fasttree', type=Path)
    parser.add_argument('--camus', type=Path)
    parser.add_argument('--work', type=Path, help='new directory for regenerated trees and results')
    parser.add_argument('--jobs', type=int, default=4)
    args = parser.parse_args()
    with SAVED.open() as fp:
        reader = csv.reader(fp)
        assert next(reader) == HEAD
        recorded = list(reader)
    assert summarize(recorded) == [
        (148, 160, 0, 0, 0, 4), (121, 138, 3, 4, 0, 4),
        (128, 102, 3, 5, 2, 1), (105, 58, 3, 9, 0, 0),
        (30, 14, 20, 25, 2, 0), (24, 16, 25, 27, 2, 1),
        (3, 1, 29, 31, 0, 0), (3, 1, 29, 31, 0, 0)]
    if not (args.fasttree or args.camus or args.work):
        return
    if not (args.fasttree and args.camus and args.work):
        parser.error('supply --fasttree, --camus and --work together')
    ft, binary = (p.resolve(strict=True) for p in (args.fasttree, args.camus))
    path = args.work.resolve()
    path.mkdir(parents=True)
    with ProcessPoolExecutor(max_workers=args.jobs) as pool:
        list(pool.map(estimate, [(case, ft, path) for case in CASES]))
        pairs = pool.map(check_case, [(case, binary, path, recorded[2*i:2*i+2])
                                      for i, case in enumerate(CASES)])
        with (path / 'replay.csv').open('x') as out:
            writer = csv.writer(out, lineterminator='\n')
            writer.writerow(HEAD)
            for pair in pairs:
                writer.writerows(pair)
    with (path / 'replay.csv').open() as fp:
        replay = list(csv.reader(fp))[1:]
    summarize(replay)
    # The optimizer may choose a different tied edge or quartet order.
    for saved, fresh in zip(recorded, replay, strict=True):
        assert saved[:9] == fresh[:9], (saved, fresh)
    assert matrix(path) in (ROOT / 'lean/CamusCollapse/ExperimentData.lean').read_text()


if __name__ == '__main__':
    if not __debug__:
        sys.exit('run without -O so assertions are active')
    main()
