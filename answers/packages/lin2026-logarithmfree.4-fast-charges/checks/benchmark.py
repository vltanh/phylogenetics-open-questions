"""Compare indexed and directly scanned charges under the same recurrence."""

from statistics import median
from time import perf_counter
import json

from verify import ROOT, direct_charge, direct_choices
import fast_charges


class DirectIndex:
    def __init__(self, classes, table):
        self.classes = classes
        self.table = table
        self.tables = {}
        self.term_updates = 0

    def charge(self, split):
        left, right = direct_choices(self.classes, split)
        return direct_charge(left, right, self.table)


def main():
    example = json.loads((ROOT / "examples/merge.json").read_text())
    _, forest, table = fast_charges.read_input(example)
    original = fast_charges.ChargeIndex
    measurements = {}
    try:
        for index in (original, DirectIndex):
            fast_charges.ChargeIndex = index
            runs = []
            for _ in range(3):
                start = perf_counter()
                score, _, _ = fast_charges.optimize(forest, table)
                runs.append(perf_counter() - start)
                assert score == 3131
            measurements[index.__name__] = {"seconds": runs, "median_seconds": median(runs)}
    finally:
        fast_charges.ChargeIndex = original
    print(json.dumps(measurements, indent=2))


if __name__ == "__main__":
    main()
