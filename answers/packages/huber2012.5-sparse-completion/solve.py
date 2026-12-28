"""Exact weighted agreement and counting by cuts and pair contexts."""
from functools import cache
from itertools import product

from grammar import (domain, enumerate_terms, join, labels, relabel, rules,
                     singleton, tip)


def check(taxa, data):
    if len(taxa) < 3 or any(type(x) is not int for x in taxa):
        raise ValueError("Use at least three distinct integer taxa")
    rows = []
    for t, w in data:
        xs = sorted(labels(t))
        if len(set(xs)) != 3 or len(xs) != 3 or not set(xs) <= taxa:
            raise ValueError("A report needs distinct taxa from the ground set")
        if type(w) is not int or w < 0:
            raise ValueError("Use nonnegative integer weights")
        if t not in enumerate_terms("N", frozenset(xs)):
            raise ValueError("Use a canonical 1-nested trinet")
        rows.append((frozenset(xs), t, w))
    return rows


def cut_bill(rows, inside, left):
    """Twice the weight lost by splitting a required root unit."""
    return 2 * sum(w for xs, t, w in rows if xs <= inside and
                   any((group := set(labels(u))) & left and group - left
                       for u in t[1]))


def optimum(taxa, data, *, cuts=True):
    """Return minimum discarded weight, exact multiplicity and up to two witnesses."""
    ground = frozenset(taxa)
    rows = check(ground, data)

    @cache
    def solve(sort, xs, ctx):
        if len(xs) == 1:
            return 0, 1, (singleton(sort, min(xs)),)
        external = dict(zip(sorted(ground - xs), ctx))

        def split_cost(rule):
            op, parts = rule
            if cuts and op.endswith("sum"):
                return cut_bill(rows, xs, parts[0][1])
            return 0

        best, count, examples = None, 0, []
        for op, parts in sorted(rules(sort, xs), key=split_cost):
            if best is not None and split_cost((op, parts)) > 2 * best:
                break
            loss = 0
            if len(parts) == 2:
                (ls, left), (rs, right) = parts
                for triple, t, w in rows:
                    a, b = triple & left, triple & right
                    if len(a) == len(b) == 1:
                        x, y = min(a), min(b)
                        z, = triple - xs
                        pair = join(op, singleton(ls, int(x > y)),
                                    singleton(rs, int(x < y)))
                        table = external[z]
                        full = table[domain(sort).index(pair)]
                        if relabel(full, {0: min(x, y), 1: max(x, y), 2: z}) != t:
                            loss += w
            if best is not None and loss > best:
                continue

            def context(i, child):
                cs, sub = child
                if len(sub) < 2:
                    return ()

                def entry(z, trace):
                    args = [trace]
                    if len(parts) == 2:
                        sibling = parts[1-i][0]
                        args.insert(1-i, singleton(sibling, 2) if z in xs else ())
                    parent = join(op, *args)
                    if z in xs:
                        return parent if sort == "N" else normalize(sort, parent)
                    return external[z][domain(sort).index(parent)]

                return tuple(tuple(entry(z, t) for t in domain(cs))
                             for z in sorted(ground - sub))

            results = [solve(*child, context(i, child)) for i, child in enumerate(parts)]
            value = loss + sum(s for s, _, _ in results)
            if best is None or value < best:
                best, count, examples = value, 0, []
            if value == best:
                multiplicity = 1
                for _, k, _ in results:
                    multiplicity *= k
                count += multiplicity
                for args in product(*(a for _, _, a in results)):
                    if len(examples) == 2:
                        break
                    examples.append(join(op, *args))
        return best, count, tuple(examples)

    result = solve("N", ground, ())
    solve.cache_clear()
    return result


def normalize(sort, trace):
    """All marked leaves are local, and every sibling above is empty."""
    from grammar import chain, cycle, root

    if sort in ("F", "U"):
        return root(trace)
    if sort == "L":
        return chain(trace)
    if sort == "S":
        return root(cycle((), trace))
    raise ValueError(sort)


def completions(taxa, reports):
    """Return the count and witnesses for simultaneous exact display."""
    loss, count, examples = optimum(taxa, [(t, 1) for t in reports])
    return (0, ()) if loss else (count, examples)
