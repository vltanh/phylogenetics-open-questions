"""Exact minimum occupied mutation vertices for a rooted FlexTree export."""
import argparse
from collections import defaultdict
from dataclasses import dataclass
import json
from pathlib import Path


class Infeasible(ValueError):
    """The rooted genotype data and parent domains have no compatible tree."""


@dataclass
class Result:
    parents: tuple
    haplotypes: tuple
    row_ends: tuple
    components: tuple
    visits: int


def flex_domains(columns, partitions):
    """Overapproximate all final BuildPPHTree parents and alternate L labels.

    columns maps each mutation to a fixed parent, f-parents, or partition ID.
    partitions maps each partition ID to its two f-parents. The genotype
    constraints in solve restore the correlations relaxed by this adapter.
    """
    alternates = {0: frozenset()}
    choices = {}
    for i, row in enumerate(columns, 1):
        def earlier(parent):
            if type(parent) is not int or not 0 <= parent < i:
                raise ValueError("parents must strictly precede the mutation")
            return parent

        if "parent" in row:
            p = earlier(row["parent"])
            choices[i] = {p}
            alternates[i] = alternates[p]
        elif "partition" in row:
            parents = {earlier(p) for p in partitions[row["partition"]]["parents"]}
            if len(parents) != 2:
                raise ValueError("a partition needs two distinct parents")
            choices[i] = parents
            # An earlier member can settle this column before its own iteration.
            alternates[i] = frozenset(parents.union(*(alternates[p] for p in parents)))
        else:
            p0, p1 = row["f_parents"]
            p0 = earlier(p0)
            other = alternates[p0] if p1 is None else {earlier(p1)}
            choices[i] = {p0} | set(other)
            alternates[i] = frozenset(choices[i])
            if len(choices[i]) < 2:
                raise ValueError("a flexible entry needs a distinct alternate parent")
    return choices


def prepare(rows, n, domains):
    groups = []
    constraints = defaultdict(dict)
    tags = defaultdict(list)
    candidates = {i: set(range(i) if domains is None else domains[i]) for i in range(1, n + 1)}
    fixed_ends = set()
    for number, row in enumerate(rows):
        ones = {i for i, value in enumerate(row, 1) if value == 1}
        hetero = {i for i, value in enumerate(row, 1) if value == 2}
        bottom = max(ones, default=0)
        groups.append((ones, hetero, bottom))
        fixed_ends.add(max(ones | hetero, default=0))
        pair_key = 2 * number + 1
        for i in ones:
            candidates[i].intersection_update(ones | {0})
            tags[i].append(pair_key - 1)
        for v in ones | {0}:
            constraints[v][pair_key - 1] = 1
        for i in hetero:
            candidates[i].intersection_update(hetero | {bottom})
            tags[i].append(pair_key)
        if hetero:
            constraints[bottom][pair_key] = 2
            for v in hetero:
                constraints[v][pair_key] = 1
    return groups, constraints, tags, candidates, fixed_ends


def connected_domains(domains):
    targets = defaultdict(list)
    for child, options in domains.items():
        for p in options:
            targets[p].append(child)
    unseen = set(domains)
    while unseen:
        i = min(unseen)
        unseen.remove(i)
        stack = [i]
        parents = set()
        for site in stack:
            for p in domains[site]:
                if p in parents:
                    continue
                parents.add(p)
                new = [j for j in targets[p] if j in unseen]
                unseen.difference_update(new)
                stack.extend(new)
        yield stack, parents


def endpoint_pairs(groups, parents):
    result = []
    for ones, hetero, bottom in groups:
        if not hetero:
            result.append((bottom, bottom))
            continue
        degrees = {i: 1 for i in hetero}
        for i in hetero:
            p = parents[i]
            degrees[p] = degrees.get(p, 0) + 1
        ends = tuple(sorted(v for v, d in degrees.items() if d == 1))
        if len(ends) != 2:
            raise Infeasible("the heterozygous edges do not form a path")
        result.append(ends)
    return tuple(result)


def haplotype_masks(parents):
    values = [0]
    for i, p in enumerate(parents[1:], 1):
        values.append(values[p] | (1 << (i - 1)))
    return values


def solve(rows, allowed=None, additionally_forced=()):
    """Optimize the rooted sorted matrix, with optional FlexTree parent domains."""
    if not rows:
        raise ValueError("at least one genotype row is required")
    n = len(rows[0])
    if any(len(row) != n or any(value not in (0, 1, 2) for value in row) for row in rows):
        raise ValueError("each genotype must have the same length and use 0, 1, 2")
    rows = tuple(dict.fromkeys(tuple(row) for row in rows))
    if allowed is not None:
        if set(allowed) != set(range(1, n + 1)):
            raise ValueError("parent domains must cover every mutation ID")
        allowed = {i: set(values) for i, values in allowed.items()}
        if any(type(p) is not int or not 0 <= p < i
               for i, values in allowed.items() for p in values):
            raise ValueError("parents must strictly precede the mutation")
    groups, constraints, tags, domains, ending_sites = prepare(rows, n, allowed)
    if any(not options for options in domains.values()):
        raise Infeasible("a mutation has no permissible parent")
    supplied_ends = set(additionally_forced)
    if any(type(v) is not int or not 0 <= v <= n for v in supplied_ends):
        raise ValueError("forced ends must be vertex IDs")
    parents = [None] * (n + 1)
    counts = defaultdict(lambda: defaultdict(int))

    def permitted(i, p):
        return all(counts[p][key] < constraints[p][key] for key in tags[i])

    def assign(i, p, sign):
        for key in tags[i]:
            counts[p][key] += sign

    active = {}
    for i, options in domains.items():
        if len(options) == 1:
            p = next(iter(options))
            if not permitted(i, p):
                raise Infeasible("mandatory parents exceed a path degree bound")
            parents[i] = p
            assign(i, p, 1)
        else:
            active[i] = options
    options = {i: {p for p in values if permitted(i, p)} for i, values in active.items()}
    if any(not values for values in options.values()):
        raise Infeasible("no parent remains after mandatory assignments")

    visits = 0
    sizes = []
    for sites, targets in connected_domains(options):
        sizes.append(len(sites))
        best = len(targets) + 1
        choice = {}
        selected = {}
        target_odd = {v: {key for key in constraints[v] if key % 2} for v in targets}
        effects = {i: set(tags[i]) for i in sites}

        def degree_odd(p, key):
            """red outdegree + known red edge incident toward root is odd."""
            base = 2 - constraints[p][key]
            return (counts[p][key] + base) % 2 == 1

        def lower_bound(remaining):
            mutable = defaultdict(set)
            for site, opts in remaining.items():
                for p in opts:
                    mutable[p].update(effects[site])
            return sum(p in ending_sites or any(
                key not in mutable[p] and degree_odd(p, key)
                for key in target_odd[p]) for p in targets)

        def search(remaining):
            nonlocal best, visits, selected
            visits += 1
            lower = lower_bound(remaining)
            if lower >= best:
                return
            if not remaining:
                best = lower
                selected = dict(choice)
                return
            site = min(remaining, key=lambda q: (len(remaining[q]), -len(tags[q]), q))
            for p in sorted(remaining[site], reverse=True):
                assign(site, p, 1)
                choice[site] = p
                rest = {q: {v for v in opts if v != p or permitted(q, p)}
                        for q, opts in remaining.items() if q != site}
                if all(rest.values()):
                    search(rest)
                del choice[site]
                assign(site, p, -1)

        search({i: options[i] for i in sites})
        if len(selected) != len(sites):
            raise Infeasible("a connected parent-choice component has no solution")
        for i, p in selected.items():
            parents[i] = p
            assign(i, p, 1)
    row_ends = endpoint_pairs(groups, parents)
    masks = haplotype_masks(parents)
    for (ones, hetero, _), (u, v) in zip(groups, row_ends):
        assert masks[u] & masks[v] == sum(1 << (i - 1) for i in ones)
        assert masks[u] ^ masks[v] == sum(1 << (i - 1) for i in hetero)
    used = {v for pair in row_ends for v in pair}
    if not ending_sites <= used:
        raise AssertionError("a row's last active site must be occupied")
    if not supplied_ends <= used:
        raise ValueError("a supplied ending site is absent from the optimal tree")
    return Result(tuple(parents), tuple(sorted(masks[v] for v in used)), row_ends,
                  tuple(sizes), visits)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("problem", type=Path)
    args = parser.parse_args()
    problem = json.loads(args.problem.read_text())
    domains = None
    if "columns" in problem:
        domains = flex_domains(problem["columns"], problem.get("partitions", {}))
    try:
        result = solve(problem["rows"], domains, problem.get("forced_ends", ()))
    except Infeasible as exc:
        print(json.dumps({"feasible": False, "reason": str(exc)}))
        return
    print(json.dumps({"feasible": True, **vars(result)}))


if __name__ == "__main__":
    main()
