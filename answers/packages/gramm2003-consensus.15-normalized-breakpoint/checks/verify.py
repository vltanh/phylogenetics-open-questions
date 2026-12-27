"""Check the branching estimates numerically and the input shortcut on small signed medians."""
from itertools import combinations_with_replacement, permutations, product
from math import exp, expm1, log


def half_scaled_log_base(k):
    low, high = 0.0, 2*log(k)
    for _ in range(100):
        mid = (low + high)/2
        # F - 1 with expm1 avoids cancellation when k is large.
        mass_minus_one = exp(-2*(1-1/k)*mid) + expm1(-2*mid/k) + exp(-mid)
        if mass_minus_one > 0:
            low = mid
        else:
            high = mid
    return (low + high)/2


def adj(word):
    oriented = {min((a,b),(-b,-a)) for a,b in zip(word,word[1:])}
    return oriented | {('start',word[0]),('end',word[-1])}


def check_profiles():
    checked = 0
    for n in (1,2,3):
        words = [tuple(a*b for a,b in zip(order, signs))
                 for order in permutations(range(1,n+1)) for signs in product((1,-1), repeat=n)]
        sets = [adj(word) for word in words]
        table = [[len(a-b) for b in sets] for a in sets]
        first = words.index(tuple(range(1,n+1)))
        for tail in combinations_with_replacement(range(len(words)), 2):
            profile = (first,*tail)
            scores = [sum(row[i] for i in profile) for row in table]
            best = min(scores)
            best_input = min(scores[i] for i in profile)
            for d in range(len(profile)):
                assert (best <= d) == (best_input <= d)
            checked += 1
    return checked


def main():
    keys = sorted(set(range(3,3001)) | {10**j for j in range(4,201)})
    for k in keys:
        t = half_scaled_log_base(k)
        z = 2*t/k
        assert log(k)/4 <= t <= 2*log(k)
        assert 1-1e-12 <= z*exp(t) <= (1+z)*(1+exp(-(1-2/k)*t)) + 1e-12
    errors = [abs(half_scaled_log_base(10**j) - log(10**j)
                  + log(log(10**j)) + log(2)) for j in (10,20,50,100,200)]
    assert all(b < a for a,b in zip(errors,errors[1:]))
    print(f"{len(keys)} branching roots, {check_profiles()} signed median profiles")
    print("Second-order residual at k=10**200:", format(errors[-1],".5f"))


if __name__ == "__main__":
    main()
