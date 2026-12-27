"""Replay the exact decoder on heterogeneous terminal-emission examples."""

from collections import Counter
from random import Random

from decode import decode, hamming


def orbit(alignment):
    def partition(column):
        names = {}
        return tuple(names.setdefault(value, len(names)) for value in column)

    return Counter(partition(column) for column in zip(*alignment, strict=True))


def main():
    random = Random(462091)
    trials = 0
    for letters in (2, 3, 4, 5):
        for sites in (1, 2, 3):
            for replicate in range(4):
                # Conditional distributions depend on both leaf and site.
                data = []
                for leaf in range(96):
                    data.append([
                        random.choices(range(letters), weights=[
                            1 + int((leaf * leaf + state + t + replicate) % letters == 0)
                            for state in range(letters)
                        ])[0]
                        for t in range(sites)
                    ])
                assert orbit(decode(hamming(data), sites, letters)) == orbit(data)
                trials += 1
    try:
        decode(hamming([[0, 0], [0, 0]]), 2, 4)
    except ValueError:
        pass
    else:
        raise AssertionError("rank-deficient input was accepted")
    print(f"Recovered all {trials} labelled synthetic partition families exactly")


if __name__ == "__main__":
    main()
