"""Check the compressed process against unrestricted LCS and published Table 2."""
from collections import Counter
from itertools import product
from tail import START, step, transfer, tail_counts, p_value
from radius_two import fast_count


def lcs(x, y):
    previous = [0]*(len(y)+1)
    for a in x:
        row = [0]
        for j, b in enumerate(y):
            row.append(previous[j]+1 if a == b else max(previous[j+1], row[-1]))
        previous = row
    return previous[-1]


def verify_pair(x, y, d):
    # The concrete labels for an appended pair must be interpreted in the same
    # relabelling as the current suffix pair. Extend its current dictionary.
    state = START
    for i, (a, b) in enumerate(zip(x, y)):
        renaming = {}
        for c in x[max(0,i-d):i]+y[max(0,i-d):i]+(a, b):
            renaming.setdefault(c, len(renaming))
        state = step(state, renaming[a], renaming[b], d)
        if state is None:
            return False
    return True


if __name__ == "__main__":
    pairs = tests = 0
    for q, nmax in [(1, 6), (2, 6), (3, 4), (4, 3)]:
        for n in range(nmax+1):
            words = list(product(range(q), repeat=n))
            hist = Counter()
            for x, y in product(words, repeat=2):
                deficiency = n-lcs(x, y)
                hist[deficiency] += 1
                pairs += 1
                for d in range(min(3, n)+1):
                    assert verify_pair(x, y, d) == (deficiency <= d)
                    tests += 1
            for d in range(min(n, 3)+1):
                count = list(tail_counts(transfer(q, d), n))[-1]
                assert count == sum(hist[j] for j in range(d+1))
    for q, n, level, value in [(2,10,8,.95313),(2,10,7,.67637),(4,6,4,.98002),(4,6,3,.76373)]:
        assert abs(float(1-p_value(n,q,level+1))-value) < .000006
    print("Unrestricted LCS oracle:",pairs,"ordered word pairs,",tests,"band/event comparisons.")
    print("Fu–Lou Table 2: four cumulative probabilities agree to printed rounding.")
    n, q = 100, 4
    print("q=4, n=100, radius=2 exact pair count:", fast_count(q, n))
