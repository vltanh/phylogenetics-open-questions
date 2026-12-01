"""Compare the reduced solver with unrestricted search through all original medians."""
from collections import deque
from functools import lru_cache
from itertools import combinations_with_replacement, permutations, product
from random import Random
from median import condense, distances, inflate, solve


def all_words(n):
    return [tuple(v*s for v,s in zip(order, signs))
            for order in permutations(range(1,n+1)) for signs in product((1,-1),repeat=n)]


@lru_cache(maxsize=600)
def direct_distances(source):
    queue = deque([source])
    seen = {source: 0}
    while queue:
        word = queue.popleft()
        for left in range(len(word)):
            for right in range(left, len(word)):
                edited = list(word)
                for j in range(left, right+1):
                    edited[j] = -word[right+left-j]
                v = tuple(edited)
                if v not in seen:
                    seen[v] = seen[word]+1
                    queue.append(v)
    return seen


fast = lru_cache(maxsize=600)(distances)


def check(profile):
    tables = [direct_distances(w) for w in profile]
    optimum = min(sum(t[w] for t in tables) for w in tables[0])
    small, blocks = condense(profile)
    assert [inflate(w, blocks) for w in small] == list(profile)
    assert len(blocks) <= 2*optimum+1
    for b in {None, optimum, max(0,optimum-1)}:
        sol = solve(profile, b, fast)
        if b is not None and b < optimum:
            assert sol is None
        else:
            assert sol["score"] == optimum == sum(t[sol["median"]] for t in tables)


def main():
    count = 0
    for n in range(4):
        first = tuple(range(1,n+1))
        for pair in combinations_with_replacement(all_words(n), 2):
            check((first,) + pair)
            count += 1
    rng = Random(1803)
    states = all_words(4)
    for _ in range(75):
        check(tuple(rng.choices(states, k=rng.randrange(1,8))))
        count += 1
    for d in range(1,51):
        first = tuple(range(1,2*d+2))
        second = tuple(-v if v%2 == 0 else v for v in first)
        assert len(condense((first,second))[1]) == 2*d+1
    print(f"{count} unrestricted-versus-condensed profile comparisons; 50 sharp families checked")


if __name__ == "__main__":
    main()
