"""Exact rational generalized Pauplin construction and parameter counts.
SymPy 1.14 elimination and rational simplex; no floating-point tolerances.
The simplex backend is a reference implementation, not a polynomial-time claim.
"""
from itertools import combinations
from sympy import Matrix, Rational, zeros, ones
from sympy.solvers.simplex import _simplex


def matrices(n, splits):
    if n < 3 or not splits:
        raise ValueError('Require n >= 3 and a nonempty split system')
    universe = frozenset(range(n))
    canonical = []
    for side in splits:
        side = frozenset(side)
        if not side or not side < universe:
            raise ValueError('A split must have two nonempty sides')
        canonical.append(side if 0 not in side else universe - side)
    if len(set(canonical)) != len(canonical):
        raise ValueError('Duplicate split, possibly represented by its complement')
    pairs = list(combinations(range(n), 2))
    M = Matrix([[int((x in side) != (y in side)) for x, y in pairs]
                for side in canonical])
    B = Matrix([[Rational(1, 2) * M[s, j] * int(x in pair)
                 for j, pair in enumerate(pairs)]
                for s in range(len(splits)) for x in range(n)])
    return pairs, M, B


def right_inverse(M):
    pivots = M.rref()[1]
    if len(pivots) != M.rows:
        raise ValueError('Split incidence rows are linearly dependent')
    R = zeros(M.cols, M.rows)
    Q = M[:, list(pivots)].inv()
    for i, j in enumerate(pivots):
        R[j, :] = Q[i, :]
    assert M * R == Matrix.eye(M.rows)
    return R


def lift_rowsums(M, R0, t, column=0):
    if M * R0 != Matrix.eye(M.rows) or M * t != ones(M.rows, 1):
        raise ValueError('Invalid right inverse or target pair coefficients')
    R = R0.copy()
    R[:, column] += t - R0 * ones(M.rows, 1)
    assert M * R == Matrix.eye(M.rows)
    assert R * ones(M.rows, 1) == t
    return R


def cycle_vector(n, pairs, order=None):
    order = list(range(n)) if order is None else list(order)
    if sorted(order) != list(range(n)):
        raise ValueError('order must be a permutation of the taxa')
    edges = {tuple(sorted((order[i], order[(i + 1) % n]))) for i in range(n)}
    return Matrix([Rational(1, 2) if pair in edges else 0 for pair in pairs])


def circular_construction(n, splits, order=None):
    pairs, M, B = matrices(n, splits)
    t = cycle_vector(n, pairs, order)
    if M * t != ones(M.rows, 1):
        raise ValueError('A split is not an interval in the supplied order')
    R = lift_rowsums(M, right_inverse(M), t)
    gamma = B * t
    assert min(gamma) >= 0
    assert all(sum(gamma[s*n:(s+1)*n]) == 1 for s in range(M.rows))
    return dict(pairs=pairs, M=M, B=B, t=t, R=R, gamma=gamma,
                affine_dimension=B.rank()-M.rows)


def nonnegative_dimension(M, B, t0):
    """Exact support/face dimension via rational LP and rank.

    A supplied feasible t0 removes equality constraints before simplex.
    Primal feasibility and dual optimality certificates are checked exactly.
    """
    if M.rank()!=M.rows or M*t0!=ones(M.rows,1) or min(B*t0)<0:
        raise ValueError('Require full row rank and a nonnegative feasible t0')
    null=M.nullspace()
    N=Matrix.hstack(*null) if null else zeros(M.cols,0)
    C=B*N
    pivots=C.rref()[1]
    N=N[:,list(pivots)]
    C=B*N
    g0=B*t0
    if not pivots:
        return 0,[i for i,g in enumerate(g0) if g==0],t0
    points,forced=[],[]
    for i in range(B.rows):
        # t=t0+N*z; free z=u-v. The primal origin is feasible, so
        # this avoids equality/phase-I degeneracies of generic interfaces.
        value,sol,dual=_simplex((-C).row_join(C),g0,
                               (-C[i,:]).row_join(C[i,:]))
        z=Matrix(sol[:C.cols])-Matrix(sol[C.cols:])
        t=t0+N*z
        optimum=g0[i]-value
        lam=Matrix(dual)
        # Independent weak-duality certificate: nonnegative multiplier,
        # exact stationarity, and a matching primal/dual objective.
        if min(lam)<0 or C.T*lam != -C[i,:].T or g0[i]+(g0.T*lam)[0] != optimum:
            raise AssertionError('Invalid exact dual optimality certificate')
        if M*t!=ones(M.rows,1) or min(B*t)<0 or (B*t)[i]!=optimum:
            raise AssertionError('LP backend returned an invalid exact witness')
        if optimum==0:
            forced.append(i)
        elif optimum<0:
            raise AssertionError('Negative maximum at a nonnegative coordinate')
        points.append(t)
    witness=sum(points,zeros(M.cols,1))/B.rows
    gamma=B*witness
    assert all((gamma[i]==0)==(i in forced) for i in range(B.rows))
    stacked=M.col_join(B[forced,:]) if forced else M
    return B.rank()-stacked.rank(),forced,witness


def all_circular_splits(n):
    return [frozenset(range(a,b+1)) for a in range(n-1) for b in range(a,n-1)]


def extraction_inverse(n,splits,pairs):
    """Four-point columns in the natural circular order, with zero diagonals."""
    def pairvec(x,y):
        return Matrix([int(x!=y and set(e)=={x,y}) for e in pairs])
    columns=[]
    U=set(range(n))
    for side in splits:
        side=set(side)
        if n-1 in side: side=U-side
        a,b=min(side),max(side)
        if side!=set(range(a,b+1)):
            raise ValueError('Split is not circular in the natural order')
        columns.append((pairvec(a,(b+1)%n)+pairvec((a-1)%n,b)-pairvec(a,b)
                        -pairvec((a-1)%n,(b+1)%n))/2)
    return Matrix.hstack(*columns)
