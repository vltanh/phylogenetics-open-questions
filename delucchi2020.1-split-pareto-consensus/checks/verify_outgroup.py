#!/usr/bin/env python3
"""Independent finite audit of the new outgroup maps; never invokes Lean."""
import json
from pathlib import Path
from verify import rooted_trees, clusters, restrict


def valid(h, full):
    assert full in h and 0 not in h
    assert all(1 << i in h for i in range(full.bit_length()) if full >> i & 1)
    assert all(c & full == c for c in h)
    assert all(a & b in (0, a, b) for a in h for b in h)


def add_outgroup(h, full, outgroup):
    return h | {outgroup, full | outgroup}


def root_at_outgroup(h, full, outgroup):
    return frozenset((full ^ c) if c & outgroup else c for c in h) - {0}


def main():
    tree_checks = restriction_checks = identity_checks = 0
    for n in range(1, 6):
        full, outgroup = (1 << n) - 1, 1 << n
        for tree in rooted_trees(full):
            h = clusters(tree)
            added = add_outgroup(h, full, outgroup)
            valid(added, full | outgroup)
            assert root_at_outgroup(added, full | outgroup, outgroup) == h
            identity_checks += 1
            for subset in range(1, full + 1):
                assert restrict(added, subset | outgroup) == add_outgroup(
                    restrict(h, subset), subset, outgroup)
                restriction_checks += 1
        if n >= 2:
            outgroup = 1 << (n - 1)
            rest = full ^ outgroup
            for tree in rooted_trees(full):
                h = clusters(tree)
                rerooted = root_at_outgroup(h, full, outgroup)
                valid(rerooted, rest)
                tree_checks += 1
                for subset in range(1, rest + 1):
                    assert restrict(rerooted, subset) == root_at_outgroup(
                        restrict(h, subset | outgroup), subset | outgroup, outgroup)
                    restriction_checks += 1
    report = {"status": "passed", "added_tree_identity_checks": identity_checks,
              "rerooted_tree_validity_checks": tree_checks,
              "literal_restriction_commutation_checks": restriction_checks,
              "taxa_in_enumerated_input_trees": "one through five",
              "lean_execution": "not run", "DHP_obstruction_reproved": False}
    path = Path(__file__).with_name("outgroup_verification.json")
    path.write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
