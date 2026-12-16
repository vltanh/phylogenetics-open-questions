"""Matched multilocus experiment on balanced species quartets with stationary binary sites."""
from itertools import combinations, product
from math import sqrt
import numpy as np


PAIRS = ((0, 1), (2, 3), (0, 2), (1, 3), (0, 3), (1, 2))
RATES = (.002, .05, .25, 1., 4., 16.)
SITES = 200
LOCI = 512
REPS = 1600


def kingman(n, f, rng):
    """Pairwise merger times measured after the two sister populations form."""
    local = rng.exponential(size=(n, 2))
    times = np.zeros((n, 6))
    for left, right in product((False, True), repeat=2):
        ix = np.flatnonzero(((local[:, 0] < f) == left) & ((local[:, 1] < f) == right))
        if not len(ix):
            continue
        groups = []
        for i, joined in enumerate((left, right)):
            if joined:
                times[ix, i] = local[ix, i]
                groups.append(3 << (2*i))
            else:
                groups.extend([1 << (2*i), 2 << (2*i)])
        ancestral = np.tile(np.array(groups, dtype=np.int8), (len(ix), 1))
        time = np.full(len(ix), float(f))
        rows = np.arange(len(ix))
        for k in range(len(groups), 1, -1):
            pairs = np.array(list(combinations(range(k), 2)))
            time += rng.exponential(1/len(pairs), size=len(ix))
            i, j = pairs[rng.integers(len(pairs), size=len(ix))].T
            a, b = ancestral[rows, i], ancestral[rows, j]
            for col, (x, y) in enumerate(PAIRS):
                separated = (((a >> x) & (b >> y)) | ((a >> y) & (b >> x))) & 1
                mask = separated.astype(bool)
                times[ix[mask], col] = time[mask]
            ancestral[rows, i] = a | b
            ancestral[rows, j] = ancestral[:, k-1]
    assert np.all(times > 0)
    return times


def split_law(times, rate):
    """Conditional probabilities for informative patterns. Complementary columns are grouped."""
    rho = np.exp(-rate * times).reshape(-1, 3, 2)
    fourth = rho.prod(axis=2).max(axis=1)
    paired = rho.sum(axis=2)
    probabilities = (1 + fourth[:, None] + 2*paired - paired.sum(axis=1, keepdims=True))/8
    assert probabilities.min() >= -1e-13 and probabilities.sum(axis=1).max() <= 1+1e-13
    return np.maximum(probabilities, 0)


def gene_estimates(times, rate, rng):
    p = split_law(times, rate)
    pmf = np.column_stack((p, 1-p.sum(axis=1)))
    # Split counts are the sufficient statistic for binary quartet parsimony.
    votes = rng.multinomial(SITES, pmf)[:, :3]
    return (votes + rng.random(votes.shape)).argmax(axis=1)


def species_loss(estimates):
    """Integrate over uniform random decisions at a species-level tie."""
    counts = np.stack([(estimates == i).sum(axis=1) for i in range(3)], axis=1)
    tied = counts == counts.max(axis=1, keepdims=True)
    return 1 - tied[:, 0]/tied.sum(axis=1)


def summaries(tau, f, seed):
    by_design = {}
    for batch in range(REPS//80):
        rng = np.random.default_rng([1648, seed, batch])
        times = tau + kingman(80*LOCI, f, rng)
        true = (times.argmin(axis=1)//2).reshape(80, LOCI)
        base = gene_estimates(times, RATES[0], rng).reshape(80, LOCI)
        control = species_loss(base)
        def collect(name, trees):
            loss = species_loss(trees)
            by_design.setdefault(name, []).append(np.stack((
                (trees != true).mean(axis=1), loss, loss-control), axis=1))
        collect('true_gene', true)
        collect('conserved', base)
        for rate in RATES[1:]:
            faster = gene_estimates(times, rate, rng).reshape(80, LOCI)
            mixed = np.concatenate([base[:, :LOCI//2], faster[:, LOCI//2:]], axis=1)
            collect(f'mix_{rate:g}', mixed)
            collect(f'all_{rate:g}', faster)
    for name, blocks in by_design.items():
        sample = np.concatenate(blocks)
        assert len(sample) == REPS
        gene, species, delta = sample.mean(axis=0)
        se = sample[:, 2].std(ddof=1)/sqrt(REPS)
        yield f'{tau:g},{f:g},{name},{gene:.6f},{species:.6f},{delta:.6f},{se:.6f}'


def experiment():
    rows = ['tau,f,design,gene_error,species_error,change,paired_se']
    for seed, (tau, f) in enumerate(product((.2, 2.), (.04, .08))):
        rows.extend(summaries(tau, f, seed))
    return '\n'.join(rows)


if __name__ == '__main__':
    print(experiment())
