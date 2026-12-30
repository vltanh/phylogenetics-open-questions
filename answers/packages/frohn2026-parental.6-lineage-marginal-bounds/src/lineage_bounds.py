"""Local lineage marginals and conditional optima on junction trees."""

from collections import defaultdict
from dataclasses import dataclass
from itertools import combinations, product
from math import inf


@dataclass(frozen=True)
class Factor:
    scope: tuple

    def local(self, assignment):
        own = assignment[-1]
        if len(assignment) == 1:
            return 0
        if own.bit_count() > sum(a.bit_count() for a in assignment[:-1]):
            return inf
        inherited = 0
        for parent in assignment[:-1]:
            inherited |= parent
        return (own & ~inherited).bit_count()


class Problem:
    """The input's labels are integers, with None at unnamed internal vertices."""

    def __init__(self, graph, alphabet):
        from collections import deque

        self.graph = graph
        self.bits = {label: 1 << i for i, label in enumerate(sorted(set(alphabet)))}
        if not self.bits or any(label is not None and label not in self.bits
                                for label in graph.labels):
            raise ValueError("the alphabet must include every observed state")
        size = len(graph.labels)
        if not 0 <= graph.root < size:
            raise ValueError("missing root vertex")
        parent = [[] for _ in graph.labels]
        children = [[] for _ in graph.labels]
        for u, v in graph.edges:
            if not (0 <= u < size and 0 <= v < size) or u in parent[v]:
                raise ValueError("invalid or duplicate arc")
            parent[v].append(u)
            children[u].append(v)
        if any((label is None) != bool(children[v]) for v, label in enumerate(graph.labels)):
            raise ValueError("label every leaf and no internal vertex")
        if any(len(incoming) > 2 for incoming in parent):
            raise ValueError("the factor implementation assumes binary input")
        if any(bool(parent[v]) != (v != graph.root) for v in range(size)):
            raise ValueError("expected one root")
        indegree = list(map(len, parent))
        ready = deque([graph.root])
        paths = [0] * size
        paths[graph.root] = 1
        visited = 0
        while ready:
            u = ready.popleft()
            visited += 1
            for v in children[u]:
                paths[v] = min(len(self.bits), paths[v] + paths[u])
                indegree[v] -= 1
                if indegree[v] == 0:
                    ready.append(v)
        if visited != size:
            raise ValueError("expected an acyclic input")

        domain = []
        for v, label in enumerate(graph.labels):
            if label is None:
                domain.append(tuple(sum(bits) for length in range(1, paths[v]+1)
                                    for bits in combinations(self.bits.values(), length)))
            else:
                domain.append((self.bits[label],))
        self.domain = tuple(domain)
        self.factor = tuple(Factor(tuple(incoming) + (v,)) for v, incoming in enumerate(parent))

    def pin_bit(self, vertex, state):
        if not 0 <= vertex < len(self.domain) or self.graph.labels[vertex] is not None:
            raise ValueError("expected an internal vertex")
        return self.bits[state]

    def moral_graph(self):
        graph = [set() for _ in self.domain]
        for term in self.factor:
            for a, b in combinations(term.scope, 2):
                graph[a].add(b)
                graph[b].add(a)
        return graph


def factor_bound(problem, pins=()):
    """Full intersection-consistency bound on the original scopes of size ≤ 3."""
    domains = [set(domain) for domain in problem.domain]
    for vertex, state, included in pins:
        bit = problem.pin_bit(vertex, state)
        domains[vertex] = {mask for mask in domains[vertex] if bool(mask & bit) == included}

    regions = []
    for factor in problem.factor:
        rows = [(config, factor.local(config))
                for config in product(*(sorted(domains[v]) for v in factor.scope))]
        regions.append((factor.scope, rows))
    return _region_bound(regions)


def _region_bound(regions):
    import numpy as np
    from scipy.optimize import linprog
    from scipy.sparse import coo_array

    costs = []
    normalizations = []
    projection = defaultdict(list)
    for scope, allowed in regions:
        columns = []
        subs = [tuple(sorted(s)) for length in range(1, len(scope)+1)
                for s in combinations(scope, length)]
        views = {s: defaultdict(list) for s in subs}
        index = {v: i for i, v in enumerate(scope)}
        for config, charge in allowed:
            if charge == inf:
                continue
            col = len(costs)
            costs.append(charge)
            columns.append(col)
            for subset in subs:
                key = tuple(config[index[v]] for v in subset)
                views[subset][key].append(col)
        if not columns:
            return inf
        normalizations.append(columns)
        for subset, view in views.items():
            projection[subset].append(view)

    rows, cols, coefficients, rhs = [], [], [], []

    def equation(added, removed, total):
        row = len(rhs)
        rhs.append(total)
        for column in added:
            rows.append(row)
            cols.append(column)
            coefficients.append(1)
        for column in removed:
            rows.append(row)
            cols.append(column)
            coefficients.append(-1)

    for columns in normalizations:
        equation(columns, (), 1)
    for first, *later in projection.values():
        for second in later:
            for key in first.keys() | second.keys():
                equation(first.get(key, ()), second.get(key, ()), 0)
    matrix = coo_array((np.asarray(coefficients, dtype=float), (rows, cols)),
                       shape=(len(rhs), len(costs))).tocsr()
    result = linprog(costs, A_eq=matrix, b_eq=rhs, bounds=(0, None), method="highs")
    if result.status == 2:
        return inf
    if not result.success:
        raise RuntimeError(result.message)
    return result.fun


@dataclass(frozen=True)
class Elimination:
    order: tuple
    bag: tuple
    parent: tuple

    @property
    def width(self):
        return max(map(len, self.bag)) - 1


def ordered_elimination(problem, order):
    """Triangulate the moral graph along the supplied permutation."""
    edges = problem.moral_graph()
    order = tuple(order)
    if len(order) != len(edges) or set(order) != set(range(len(edges))):
        raise ValueError("expected an elimination permutation")
    rank = {v: i for i, v in enumerate(order)}
    bag = [None] * len(edges)
    parent = [None] * len(edges)
    for v in order:
        later = sorted(edges[v], key=rank.__getitem__)
        bag[v] = (v, *later)
        if later:
            parent[v] = later[0]
        for u in later:
            edges[u].remove(v)
        for u, w in combinations(later, 2):
            edges[u].add(w)
            edges[w].add(u)
    return Elimination(order, tuple(bag), tuple(parent))


def width_two(problem):
    """A width-two decomposition by minor-preserving degree-two elimination."""
    edges = problem.moral_graph()
    size = len(edges)
    pending = [v for v, neighbors in enumerate(edges) if len(neighbors) <= 2]
    order = []
    alive = set(range(size))
    bag = [None] * size
    while pending:
        v = pending.pop()
        if v not in alive:
            continue
        later = sorted(edges[v])
        if len(later) > 2:
            continue
        alive.remove(v)
        order.append(v)
        bag[v] = (v, *later)
        if len(later) == 2:
            a, b = later
            edges[a].add(b)
            edges[b].add(a)
        for u in later:
            edges[u].remove(v)
            if len(edges[u]) <= 2:
                pending.append(u)
    if alive:
        raise ValueError("moral treewidth exceeds two")
    rank = {v: i for i, v in enumerate(order)}
    parent = [min(B[1:], key=rank.__getitem__, default=None) for B in bag]
    return Elimination(tuple(order), tuple(bag), tuple(parent))


class _TreePasses:
    """Cached up and down messages with each bag's own vertex in position zero."""

    def __init__(self, problem, decomposition, assigned, pins=()):
        self.problem = problem
        self.decomposition = decomposition
        order, bags, parent = decomposition.order, decomposition.bag, decomposition.parent
        self.root = order[-1]
        size = len(order)
        self.rows, self.local = [], []
        self.condition = [{} for _ in order]
        for v, symbol, value in pins:
            bit = problem.pin_bit(v, symbol)
            if (not isinstance(value, bool)
                    or self.condition[v].get(bit, value) != value):
                raise ValueError("expected consistent Boolean pins")
            self.condition[v][bit] = value
        self.message, self.witness = [{} for _ in order], [{} for _ in order]
        self.finite, self.missing = [], []
        self.parent_view = [None] * size
        self.key = [None] * size
        for v, bag in enumerate(bags):
            index = {u: i for i, u in enumerate(bag)}
            self.rows.append(tuple(product(*(problem.domain[u] for u in bag))))
            self.local.append([
                sum(term.local(tuple(config[index[u]] for u in term.scope))
                    for term in assigned[v])
                for config in self.rows[v]
            ])
            self.finite.append([0] * len(self.rows[v]))
            self.missing.append([0] * len(self.rows[v]))
        for v, p in enumerate(parent):
            shared = () if p is None else tuple(u for u in bags[v] if u in bags[p])
            index = [bags[v].index(u) for u in shared]
            self.key[v] = [tuple(row[i] for i in index) for row in self.rows[v]]
            if p is not None:
                index = [bags[p].index(u) for u in shared]
                self.parent_view[v] = [tuple(row[i] for i in index) for row in self.rows[p]]
        for v in order:
            self._refresh(v)
            if parent[v] is not None:
                self._propagate(v, old=None)
        self.last_touched = len(order)

    def _inside_rows(self, v):
        required = sum(bit for bit, include in self.condition[v].items() if include)
        forbidden = sum(bit for bit, include in self.condition[v].items() if not include)
        for i, row in enumerate(self.rows[v]):
            if self.local[v][i] == inf or self.missing[v][i]:
                continue
            if row[0] & required != required or row[0] & forbidden:
                continue
            yield i, row, self.local[v][i] + self.finite[v][i]

    def _refresh(self, v):
        message, witness = {}, {}
        for i, row, cost in self._inside_rows(v):
            key = self.key[v][i]
            if cost < message.get(key, inf):
                message[key] = cost
                witness[key] = row
        self.message[v] = message
        self.witness[v] = witness

    def _propagate(self, child, old):
        parent = self.decomposition.parent[child]
        new = self.message[child]
        for i, key in enumerate(self.parent_view[child]):
            if old is not None:
                if key in old:
                    self.finite[parent][i] -= old[key]
                else:
                    self.missing[parent][i] -= 1
            if key in new:
                self.finite[parent][i] += new[key]
            else:
                self.missing[parent][i] += 1

    def pin(self, vertex, state, included):
        """Set an indicator to True or False, or release its existing pin with None."""
        bit = self.problem.pin_bit(vertex, state)
        if included is None:
            self.condition[vertex].pop(bit, None)
        else:
            self.condition[vertex][bit] = included
        self.last_touched = 0
        v = vertex
        while v is not None:
            old = self.message[v]
            self._refresh(v)
            parent = self.decomposition.parent[v]
            if parent is not None:
                self._propagate(v, old)
            self.last_touched += 1
            v = parent
        return self.value

    @property
    def value(self):
        return self.message[self.root].get((), inf)

    def conditional_rows(self):
        """Return minimum tree costs at every prescribed bag row under current pins."""
        totals = [None] * len(self.rows)
        for v in reversed(self.decomposition.order):
            parent = self.decomposition.parent[v]
            best = {}
            if parent is not None:
                for key, cost in zip(self.parent_view[v], totals[parent], strict=True):
                    if cost < best.get(key, inf):
                        best[key] = cost
            table = [inf] * len(self.rows[v])
            for i, _, inside in self._inside_rows(v):
                key = self.key[v][i]
                if parent is None:
                    table[i] = inside
                elif key in best:
                    # A finite inside cost guarantees a finite separator minimum.
                    residual = inside - self.message[v][key]
                    table[i] = best[key] + residual
            totals[v] = tuple(table)
        return tuple(totals)

    def branch_scores(self):
        """Return (exclude, include) optima for each internal indicator.

        Each query adds one restriction to all current pins. Opposing a pin
        gives infinity. The cached messages and their witnesses stay intact.
        """
        result = {}
        for v, costs in enumerate(self.conditional_rows()):
            if self.problem.graph.labels[v] is not None:
                continue
            best = {}
            for row, cost in zip(self.rows[v], costs, strict=True):
                if cost < best.get(row[0], inf):
                    best[row[0]] = cost
            for state, bit in self.problem.bits.items():
                value = [inf, inf]
                for mask, cost in best.items():
                    index = bool(mask & bit)
                    value[index] = min(value[index], cost)
                result[v, state] = tuple(value)
        return result

    def screen(self, incumbent, *, inherited=0):
        """Return trial bounds and pins unable to beat a feasible incumbent.

        The inherited value must be a certified lower bound at the parent
        with the current pins. Use exact values for comparisons.
        """
        scores = self.branch_scores()
        certified = {(v, s, bool(b)): max(inherited, trial)
                     for (v, s), pair in scores.items()
                     for b, trial in enumerate(pair)}
        return certified, {pin for pin, value in certified.items() if value >= incumbent}


class CachedJunction(_TreePasses):
    """Exact conditional optima and path updates on an elimination tree."""

    def __init__(self, problem, order=None):
        decomposition = (width_two(problem) if order is None
                         else ordered_elimination(problem, order))
        order = decomposition.order
        rank = {v: i for i, v in enumerate(order)}
        assigned = [[] for _ in order]
        for factor in problem.factor:
            home = min(factor.scope, key=rank.__getitem__)
            assigned[home].append(factor)

        super().__init__(problem, decomposition, assigned)

    def lp_value(self):
        """Independently solve the continuous bag-marginal LP for the current pins."""
        regions = []
        for v, scope in enumerate(self.decomposition.bag):
            wanted = self.condition[v]
            allowed = [(row, cost) for row, cost in zip(self.rows[v], self.local[v], strict=True)
                       if all(bool(row[0] & bit) == include for bit, include in wanted.items())]
            regions.append((scope, allowed))
        return _region_bound(regions)

    def labeling(self):
        if self.value == inf:
            return None
        result = {}
        for v in reversed(self.decomposition.order):
            bag = self.decomposition.bag[v]
            key = tuple(result[u] for u in bag[1:])
            result[v] = self.witness[v][key][0]
        return result


class ScopeTree(_TreePasses):
    """Certified lower bounds with one bag per vertex on networks of any width.

    The scope tree keeps one incoming link per nonroot vertex, preferring
    greater overlap. Unlinked occurrences can disagree. Returned rows are
    local certificates and need not encode a global assignment.
    """

    def __init__(self, problem, *, reverse_ties=False, pins=()):
        from collections import deque

        bags = tuple((f.scope[-1], *f.scope[:-1]) for f in problem.factor)
        parent = [None]*len(bags)
        children = [[] for _ in bags]
        for v, bag in enumerate(bags):
            if len(bag) == 1:
                continue
            u = max(bag[1:], key=lambda x: (len(set(bag).intersection(bags[x])),
                                           -x if reverse_ties else x))
            parent[v] = u
            children[u].append(v)
        order = []
        queue = deque([problem.graph.root])
        while queue:
            v = queue.popleft()
            order.append(v)
            queue.extend(children[v])
        assert len(order) == len(bags)
        tree = Elimination(tuple(reversed(order)), bags, tuple(parent))
        super().__init__(problem, tree, [(f,) for f in problem.factor], pins)


@dataclass(frozen=True)
class _ClassFactor(Factor):
    def local(self, assignment):
        # Bit 2 records an extra unit of capped size, never an extra charge.
        if len(assignment) == 1:
            return 0
        own, *parents = reversed(assignment)
        if own.bit_count() > sum(a.bit_count() for a in parents):
            return inf
        missing = own & 3
        for parent in parents:
            missing &= ~parent
        return missing.bit_count()


def projected_bounds(graph, alphabet, pins=(), *, inherited=0, reverse_ties=False):
    """Bound all trials without forming the full state-set domains.

    Each symbol gets one scan distinguishing it from the complementary class.
    A scan enforces current pins on its symbol. All scans share the maximum
    of the certified parent bounds. Results map (vertex, symbol) to the
    exclusion and inclusion bounds. An infinite bound certifies infeasibility.
    """
    from dataclasses import replace

    symbols = tuple(dict.fromkeys(alphabet))
    if not symbols or None in symbols:
        raise ValueError("expected a nonempty alphabet of observed state labels")
    by_symbol = {s: {} for s in symbols}
    if any(s is not None and s not in by_symbol for s in graph.labels):
        raise ValueError("state missing from alphabet")
    contradictory = set()
    for v, s, flag in pins:
        if (not 0 <= v < len(graph.labels) or graph.labels[v] is not None
                or s not in by_symbol or not isinstance(flag, bool)):
            raise ValueError("invalid pin")
        if by_symbol[s].get(v, flag) != flag:
            contradictory.add(s)
        by_symbol[s][v] = flag

    scores = {}
    lower = inherited
    for s in symbols:
        labels = [None if t is None else int(s == t) for t in graph.labels]
        binary = Problem(replace(graph, labels=labels), [0, 1])
        if len(symbols) == 1:
            binary.domain = tuple((2,) for _ in labels)
        if len(symbols) >= 3:
            # 1 and 2 mean singleton other and singleton s. A 3 contains
            # both colors. A 5 contains at least two other letters and no s.
            binary.domain = tuple((*d, 5) if 3 in d else d for d in binary.domain)
        binary.factor = tuple(_ClassFactor(f.scope) for f in binary.factor)
        trial = ScopeTree(binary, reverse_ties=reverse_ties,
                          pins=((v, 1, b) for v, b in by_symbol[s].items()))
        lower = max(lower, trial.value)
        for (v, symbol), pair in trial.branch_scores().items():
            if symbol == 1:
                scores[v, s] = pair

    if contradictory:
        lower = inf
    return {k: (max(lower, a), max(lower, b)) for k, (a, b) in scores.items()}
