"""JC69 stress test on a scaffold with disputed local cherries. Requires NumPy."""
from collections import defaultdict
from math import exp, sqrt
from statistics import mean, stdev
import numpy as np


def generate(k, sites, rng):
    """The pendant triples attach to a spine rooted beside the outgroup cherry."""
    def edge(parent, length):
        redraw = rng.random(sites) < 1 - exp(-4 * length / 3)
        return np.where(redraw, rng.integers(0, 4, sites, dtype=np.uint8), parent)

    state = rng.integers(0, 4, sites, dtype=np.uint8)
    leaves = np.empty((3*k+3, sites), dtype=np.uint8)
    outgroup = edge(state, .05)
    leaves[0] = edge(outgroup, .10)
    leaves[1] = edge(outgroup, .10)
    bits = rng.integers(0, 2, k)
    for i in reversed(range(k)):
        a = 3*i+3
        root = edge(state, .06)
        cherry = edge(root, .04)
        leaves[a] = edge(cherry, .12)
        leaves[a+1+bits[i]] = edge(cherry, .12)
        leaves[a+2-bits[i]] = edge(root, .16)
        if i:
            state = edge(state, .015)
    leaves[2] = edge(state, .10)
    return bits, leaves


def scores(matrix, supports, batch=128):
    """Batched distances to rank ten, indexing each answer by the partner of leaf zero."""
    for start in range(0, len(supports), batch):
        batch_q = supports[start:start+batch]
        a, b, c, d = matrix[np.array(batch_q).T]
        pattern = (64*a + 16*b + 4*c + d).astype(np.int64)
        pattern += 256*np.arange(len(a))[:, None]
        freq = np.bincount(pattern.ravel(), minlength=256*len(a)).reshape(-1,4,4,4,4)
        flat = np.stack([freq.swapaxes(2, j).reshape(-1,16,16) for j in (2,3,4)])
        s = np.linalg.svd(flat / matrix.shape[1], compute_uv=False)
        for row in np.linalg.norm(s[:, :, 10:], axis=2).T:
            yield row


def assessment(bits, votes):
    """Expected local error and rate of local MQSST ties under fair tie breaking."""
    margin = (votes[:,0]-votes[:,1]) * (1-2*bits)
    ties = np.mean(margin == 0)
    return float(np.mean(margin < 0)+.5*ties), float(ties)


def evaluate(k, rep, lengths=(1024, 8192)):
    n = 3*k+3
    bits, leaves = generate(k, max(lengths), np.random.default_rng([1544, k, rep]))
    rng = np.random.default_rng([1545, k, rep])
    guided, local = [], []
    for i in range(k):
        a = 3*i+3
        outside = rng.choice(n-4, size=4, replace=False)+1
        guided.extend((a, a+1, a+2, int(x)) for x in [0, *np.where(outside >= a, outside+3, outside)])
        # The common guide spine orders the blocks by distance from each disputed node.
        neighbors = sorted((j for j in range(k) if i != j), key=lambda j: (abs(i-j), j))
        local.extend((a, a+1, a+2, 3*j+3) for j in neighbors[:5])
    unif = set()
    while len(unif) < 5*k:
        unif.add(tuple(sorted(map(int, rng.choice(n, 4, replace=False)))))
    # Only four-sets containing a whole pendant triple affect comparisons.
    relevant = []
    for q in sorted(unif):
        for a in q:
            if a and a % 3 == 0 and a+1 in q and a+2 in q:
                out, = set(q)-{a, a+1, a+2}
                relevant.append((a, a+1, a+2, out))
    for length in lengths:
        data = leaves[:, :length]
        votes = np.zeros((k, 2), dtype=int)
        for q, row in zip(relevant, scores(data, relevant), strict=True):
            j = int((row <= min(row)+1e-12).argmax())
            if j < 2:
                votes[q[0]//3-1, j] += 1
        yield (length, 'uniform5'), assessment(bits, votes)
        for name, supports in [('guided', guided), ('local', local)]:
            values = np.array(list(scores(data, supports))).reshape(k, 5, 3)
            # Resolve numerical ties by the first minimum in the declared order.
            winner = (values <= values.min(axis=2, keepdims=True)+1e-12).argmax(axis=2)
            for size in (1, 5):
                votes = np.stack([(winner[:, :size] == j).sum(axis=1) for j in (0, 1)], axis=1)
                yield (length, name+str(size)), assessment(bits, votes)


def results(reps=24):
    lines = ['taxa,sites,design,local_error,se,tie_rate']
    for k in (66, 333):
        samples = defaultdict(list)
        for rep in range(reps):
            for key, outcome in evaluate(k, rep):
                samples[key].append(outcome)
        for (length, design), sample in sorted(samples.items()):
            loss, tied = zip(*sample)
            lines.append(f'{3*k+3},{length},{design},{mean(loss):.6f},'
                         f'{stdev(loss)/sqrt(reps):.6f},{mean(tied):.6f}')
    return '\n'.join(lines)


if __name__ == '__main__':
    print(results())
