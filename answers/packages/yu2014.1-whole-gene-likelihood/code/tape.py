"""Shared positive arithmetic circuits for whole-gene-tree likelihoods."""

from collections import Counter
from fractions import Fraction as Q
from heapq import heappop, heappush
from itertools import count, product
from math import log


def number(x):
    if not isinstance(x, (int, Q)) or x < 0:
        raise ValueError("expected a nonnegative rational")
    return Q(x)


def coordinate(x):
    if isinstance(x, str):
        if not x:
            raise ValueError("empty parameter name")
        return x
    if number(x) > 1:
        raise ValueError("expected a coordinate in the unit interval")
    return Q(x)


class Tape:
    """Register numbers index immutable gates. Registers 0 and 1 are constants."""

    def __init__(self):
        self.gates = []
        self.seen = {}
        self.names = set()
        self.constant(0)
        self.constant(1)

    def _make(self, *gate):
        n = self.seen.get(gate)
        if n is None:
            n = len(self.gates)
            self.seen[gate] = n
            self.gates.append(gate)
        return n

    def constant(self, a):
        return self._make("const", number(a))

    def add(self, a, b):
        if not a or not b:
            return a or b
        if self.gates[a][0] == self.gates[b][0] == "const":
            return self.constant(self.gates[a][1] + self.gates[b][1])
        return self._make("add", min(a, b), max(a, b))

    def mul(self, a, b):
        if not a or not b:
            return 0
        if a == 1 or b == 1:
            return b if a == 1 else a
        if self.gates[a][0] == self.gates[b][0] == "const":
            return self.constant(self.gates[a][1] * self.gates[b][1])
        return self._make("mul", min(a, b), max(a, b))

    def scale(self, a, q):
        return self.mul(a, self.constant(q))

    def draw(self, i, a, b):
        if a == b:
            return a
        if not isinstance(i, str):
            p = coordinate(i)
            return self.add(self.scale(a, p), self.scale(b, 1-p))
        self.names.add(i)
        return self._make("draw", a, b, i)

    def power(self, a, k):
        if not isinstance(k, int) or k < 0:
            raise ValueError("expected a nonnegative integer exponent")
        y = 1
        while k:
            if k % 2:
                y = self.mul(y, a)
            k //= 2
            if k:
                a = self.mul(a, a)
        return y

    def sum(self, terms):
        a = 0
        for b in terms:
            a = self.add(a, b)
        return a

    def average(self, terms, n):
        if n <= 0:
            raise ValueError("empty average")
        return self.scale(self.sum(terms), Q(1, n))

    def joint(self, roots):
        a = 1
        for r, m in Counter(roots).items():
            a = self.mul(a, self.power(r, m))
        return a

    def forward(self, x, high=None, exact=True):
        """Evaluate at a point or take a simultaneous upper bound on a box."""
        if not exact and high is not None:
            raise ValueError("box certificates require rational arithmetic")
        for i in self.names:
            p = coordinate(x[i]) if exact else float(x[i])
            if not 0 <= p <= 1 or (high is not None and p > coordinate(high[i])):
                raise ValueError("invalid point or box")
        vals = []
        for gate in self.gates:
            op = gate[0]
            if op == "const":
                v = gate[1] if exact else float(gate[1])
            else:
                a, b = vals[gate[1]], vals[gate[2]]
                if op == "add":
                    v = a+b
                elif op == "mul":
                    v = a*b
                else:
                    i = gate[3]
                    p = (high if high is not None and a > b else x)[i]
                    if not exact:
                        p = float(p)
                    v = p*a + (1-p)*b
            vals.append(v)
        return vals

    def backward(self, x, vals, seeds):
        """Take derivatives with respect to success and failure log weights separately."""
        adj = [0]*len(self.gates)
        heads = dict.fromkeys(self.names, 0)
        tails = dict.fromkeys(self.names, 0)
        for root, value in seeds.items():
            adj[root] += value
        for w, gate in zip(reversed(adj), reversed(self.gates)):
            if not w or gate[0] == "const":
                continue
            i, j = gate[1:3]
            if gate[0] == "add":
                adj[i] += w
                adj[j] += w
            elif gate[0] == "mul":
                adj[i] += w*vals[j]
                adj[j] += w*vals[i]
            else:
                label = gate[3]
                p = x[label]
                adj[i] += w*p
                adj[j] += w*(1-p)
                heads[label] += w*p*vals[i]
                tails[label] += w*(1-p)*vals[j]
        return heads, tails

    def step(self, x, counts, damping=1, exact=True):
        """One simultaneous update using counts of independent identical locus scores."""
        if damping <= 0 or not all(0 < x[i] < 1 for i in self.names):
            raise ValueError("expected positive damping and interior parameters")
        if not all(isinstance(k, int) and k > 0 for k in counts.values()):
            raise ValueError("expected positive integer multiplicities")
        if exact:
            damping = number(damping)
        else:
            x = {i: float(v) for i, v in x.items()}
        vals = self.forward(x, exact=exact)
        if any(vals[r] <= 0 for r in counts):
            raise ValueError("zero likelihood or floating point underflow")
        a, b = self.backward(x, vals, {r: k/vals[r] for r, k in counts.items()})
        return {i: (a[i]+damping*x[i])/(a[i]+b[i]+damping) for i in self.names}

    def log_score(self, x, counts):
        vals = self.forward(x, exact=False)
        if any(vals[r] <= 0 for r in counts):
            raise ValueError("zero likelihood or floating point underflow")
        return sum(k*log(vals[r]) for r, k in counts.items())

    def grid(self, candidates, k):
        """Return a maximizer on the open grid with k+1 choices per coordinate."""
        if not candidates or not isinstance(k, int) or k < 0:
            raise ValueError("expected candidate outputs and nonnegative k")
        names = sorted(self.names)
        best = None
        for js in product(range(k+1), repeat=len(names)):
            x = dict(zip(names, (Q(j+1, k+2) for j in js)))
            values = self.forward(x)
            for label, r in candidates.items():
                if best is None or best[2] < values[r]:
                    best = (label, x, values[r])
        return best

    def search(self, candidates, retention, limit=1000):
        """Return the incumbent and ceiling even if the split budget expires."""
        rho = number(retention)
        if not candidates or not 0 < rho < 1 or not isinstance(limit, int) or limit < 0:
            raise ValueError("expected candidate outputs, retention in (0, 1), and a split limit")
        best, heap, serial = None, [], count()
        names = sorted(self.names)

        def visit(lo, hi):
            nonlocal best
            mid = {v: (lo[v]+hi[v])/2 for v in names}
            vals = self.forward(mid)
            upper = self.forward(lo, hi)
            key = max(candidates, key=lambda a: vals[candidates[a]])
            if best is None or best[2] < vals[candidates[key]]:
                best = (key, mid, vals[candidates[key]])
            bound = max(upper[r] for r in candidates.values())
            if bound > best[2]:
                heappush(heap, (-bound, next(serial), lo, hi))

        visit(dict.fromkeys(names, Q(0)), dict.fromkeys(names, Q(1)))
        for _ in range(limit):
            if not heap or -rho*heap[0][0] <= best[2]:
                break
            _, _, lo, hi = heappop(heap)
            i = max(names, key=lambda name: hi[name]-lo[name])
            split = {i: (lo[i]+hi[i])/2}
            visit(lo, hi | split)
            visit(lo | split, hi)
        return (*best, max(-heap[0][0], best[2]) if heap else best[2])
