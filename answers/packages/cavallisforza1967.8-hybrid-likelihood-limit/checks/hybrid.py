"""Unweighted source iteration and a likelihood-descent replacement for its time block."""
from fractions import Fraction as F
from math import log
from numbers import Rational


def solve(a, b):
    """Solve a nonsingular square system with pivoting and exact rational support."""
    n = len(b)
    work = [list(row)+[rhs] for row, rhs in zip(a, b)]
    if all(isinstance(v, Rational) for row in work for v in row):
        work = [[F(v) for v in row] for row in work]
    for j in range(n):
        pivot = max(range(j, n), key=lambda i: abs(work[i][j]))
        if not work[pivot][j]:
            raise ValueError("singular normal equations")
        work[pivot], work[j] = work[j], work[pivot]
        divisor = work[j][j]
        work[j] = [v/divisor for v in work[j]]
        for i in range(n):
            if i != j:
                multiplier = work[i][j]
                work[i] = [x-multiplier*y for x,y in zip(work[i],work[j])]
    return [row[-1] for row in work]


def fit(design, target, weights):
    columns = list(zip(*design))
    def inner(x, y):
        return sum(w*a*b for w,a,b in zip(weights,x,y))
    return solve([[inner(c,d) for d in columns] for c in columns],
                 [inner(c,target) for c in columns])


def duration(design, ages, offset):
    return [h + sum(a*b for a,b in zip(row,ages)) for h,row in zip(offset,design)]


def time_ls(design, q, offset):
    """Equation (5) for fixed spatial endpoints."""
    return fit(design, [a-b for a,b in zip(q,offset)], [1]*len(q))


def repaired_time_step(design, ages, q, offset, sufficient=.25):
    """Return a feasible step with Armijo decrease, or the old ages at stationarity."""
    if not 0 < sufficient < 1:
        raise ValueError("Armijo parameter must lie between zero and one")
    u = duration(design, ages, offset)
    if min(u) <= 0:
        raise ValueError("branch durations must be positive")
    delta = fit(design, [x-y for x,y in zip(q,u)], [1/x**2 for x in u])
    z = duration(design, delta, [0]*len(u))
    slope = -sum((a/b)**2 for a,b in zip(z,u))
    if slope == 0:
        return list(ages)
    def loss(lengths):
        return sum(float(a/b)+log(b) for a,b in zip(q,lengths))
    old = loss(u)
    step = F(1)
    while step:
        proposed = [a+step*b for a,b in zip(u,z)]
        if min(proposed)>0 and loss(proposed) <= old+float(sufficient*step*slope):
            return [a+step*b for a,b in zip(ages,delta)]
        if float(step) < 2**-52:
            raise ArithmeticError("Armijo decrease is below working precision")
        step /= 2


def three_tip_q(t, T):
    """Spatial likelihood block via an independent weighted node solve."""
    if not 0 < t < T:
        raise ValueError("ages must satisfy 0 < t < T")
    a = [[2/t+1/(T-t), -1/(T-t)], [-1/(T-t),1/(T-t)+1/T]]
    x, y = solve(a, [0,11/T])
    return [x*x+7,x*x+7,(x-y)**2,(11-y)**2]


def profile(t,T):
    q = three_tip_q(t,T)
    return sum(float(a/b)+log(b) for a,b in zip(q,[t,t,T-t,T]))


DESIGN = ((1,0),(1,0),(-1,1),(0,1))
OFFSET = (0,0,0,0)


def source_step(t,T):
    return time_ls(DESIGN,three_tip_q(t,T),OFFSET)
