"""Three-taxon principal-line reference calculations and symmetry bootstraps.

Rational empirical calculations are exact. MSC moments and asymptotic Gaussian
parameters use floating-point elementary functions.
"""
from fractions import Fraction as F
from itertools import combinations
from math import exp, log

PAIRS = tuple(combinations(range(3), 2))
TC = log(4 / 3)


def empirical(data):
    if not data:
        raise ValueError("at least one observed tree is required")
    if any(j not in range(3) or F(r) <= 0 for j, r in data):
        raise ValueError("MSC observations require a valid ray and strictly positive radius")
    return [(j, F(r), F(1, len(data))) for j, r in data]


def moments(law):
    if sum(w for _, _, w in law) != 1 or any(w < 0 or r <= 0 or j not in range(3) for j, r, w in law):
        raise ValueError("nonnegative probability weights and strictly positive MSC radii required")
    return [[sum(w * r**k for j, r, w in law if j == ray) for k in range(3)] for ray in range(3)]


def fit_law(law, objective="parallel"):
    m = moments(law)
    major = next((j for j in range(3) if m[j][0] > F(1, 2)), None)
    anchor = F(0) if major is None else m[major][1] / m[major][0]
    pairs = PAIRS if major is None else tuple(pair for pair in PAIRS if major in pair)
    scores = {}
    for j, k in pairs:
        first = m[j][1] - m[k][1]
        second = m[j][2] + m[k][2]
        a = anchor if major == j else -anchor if major == k else F(0)
        if objective == "parallel":
            value = second - 2*a*first + a*a
        elif objective == "centered":
            value = second - first*first
        elif objective == "residual":
            value = sum(row[2] for row in m) - second
        else:
            raise ValueError("objective must be parallel, centered, or residual")
        scores[(j, k)] = value
    optimum = (min if objective == "residual" else max)(scores.values())
    return {"value": optimum, "pairs": tuple(pair for pair, value in scores.items() if value == optimum),
            "anchor_ray": major, "anchor_radius": anchor, "scores": scores}


def fit(data, objective="parallel"):
    return fit_law(empirical(data), objective)


def symmetry_law(data, concordant=0):
    """concordant=None means full three-ray symmetrization (star model)."""
    if concordant is not None and concordant not in range(3):
        raise ValueError("Invalid concordant ray")
    result = []
    for j, r, w in empirical(data):
        if concordant is None:
            result.extend((k, r, w/3) for k in range(3))
        elif j == concordant:
            result.append((j, r, w))
        else:
            result.extend((k, r, w/2) for k in range(3) if k != concordant)
    return result


def adaptive_symmetry_law(data):
    """Pointwise selector with the exact threshold n^(-1/4)."""
    rows = moments(empirical(data))
    s = [row[2] for row in rows]
    if (max(s)-min(s))**4 <= F(1, len(data)):
        return symmetry_law(data, None), "all_three"
    con = max(range(3), key=s.__getitem__)
    return symmetry_law(data, con), "discordant_pair"


def critical_null_law(data, concordant=0):
    """The specified critical null imposes masses (1/2,1/4,1/4)."""
    if concordant not in range(3):
        raise ValueError("Invalid concordant ray")
    data = [(j, r) for j, r, _ in empirical(list(data))]
    concordant_data = [(j, F(r)) for j, r in data if j == concordant]
    discordant_data = [(j, F(r)) for j, r in data if j != concordant]
    if not concordant_data or not discordant_data:
        raise ValueError("critical-null resampling needs observations in both groups")
    law = [(concordant, r, F(1, 2*len(concordant_data))) for _, r in concordant_data]
    for _, r in discordant_data:
        law.extend((k, r, F(1, 4*len(discordant_data))) for k in range(3) if k != concordant)
    return law


def msc_moments(T):
    if T < 0:
        raise ValueError("species internode must be nonnegative")
    return _moments(T, exp(-T))


def _moments(T, u):
    return ([1-2*u/3, T+u/3, T*T+2-4*u/3,
             T**3+6*T+2*u, T**4+12*T*T+24-16*u],
            [u/3, u/3, 2*u/3, 2*u, 8*u])


def limit_parameters(T):
    if T <= 0 or T == TC:
        raise ValueError("native two-way law needs T>0 away from the majority threshold")
    # Evaluate the cancelling fourth-degree terms exactly for the rounded inputs.
    below = T < TC
    T, u = F(T), F(exp(-T))
    m, d = _moments(T, u)
    a = 0 if below else m[1]/m[0]
    V = T*T+2-2*u/3-2*a*T+a*a
    vb = 4*u*(1+a+a*a/3)
    if below:
        va = m[4]+d[4]/2-V*V
    else:
        b = 2*(a-T)/m[0]
        c, e = -2*a+b, -a*b
        va = m[4]+2*c*m[3]+(c*c+2*e)*m[2]+2*c*e*m[1]+e*e*m[0]+vb-(V-a*a)**2
    params = {"native_value": V, "anchor": a, "native_smooth_variance": va,
            "native_folded_variance": vb, "residual_value": 2*u/3,
            "residual_smooth_variance": 4*u-4*u*u/9, "residual_folded_variance": 4*u,
            "centered_value": 2-2*u/3,
            "centered_smooth_variance": 20-28*u/3-4*T*u-16*T*T*u/3-4*u*u/9,
            "centered_folded_variance": 4*u*(1+T+T*T/3)}
    return {key: float(value) for key, value in params.items()}


def critical_values():
    v0 = TC*TC+1.5
    return {"T": TC, "a": 2*TC+0.5, "V0": v0, "V1": v0+TC+0.25,
            "jump": TC+0.25, "centered": 1.5, "frechet_anchored": 25/16}

def local_star(h, z):
    """Joint residual and parallel limit for a draw of the star Gaussian."""
    if h < 0:
        raise ValueError("The local displacement must be nonnegative")
    x, y, w = z
    residual = min(x + 2*h, y, w)
    return residual, x + y + w - residual


def _confidence_radius(n, alpha, triples):
    """Round the Hoeffding radius up to a rational number."""
    from decimal import Context, ROUND_CEILING
    from math import isqrt
    ratio = 4 * triples / alpha
    ctx = Context(prec=50, rounding=ROUND_CEILING)
    upper = ctx.divide(ratio.numerator, ratio.denominator)
    # Decimal ln rounds to nearest. Its next representable value is an upper bound.
    squared = F(ctx.next_plus(ctx.ln(upper))) / (2*n)
    scale = 1 << (64 + n.bit_length())
    return F(isqrt(squared.numerator * scale**2 // squared.denominator) + 1, scale)


def score_intervals(labels, alpha=F(1, 20), triples=1):
    """Simultaneous bounds for population scores using topology labels alone.

    Set triples to the size of the prespecified family. Each call handles
    the independent loci for one triple. The interval for p determines the
    native score set through the piecewise population formula in the paper.
    """
    alpha = F(alpha)
    if not 0 < alpha < 1 or type(triples) is not int or triples < 1:
        raise ValueError("Use 0 < alpha < 1 and a positive integer family size")
    labels = list(labels)
    if not labels or any(j not in range(3) for j in labels):
        raise ValueError("Provide at least one valid ray label")
    n = len(labels)
    eps = _confidence_radius(n, alpha, triples)
    freq = [F(labels.count(j), n) for j in range(3)]
    top = max(freq)
    lo, hi = max(F(1, 3), top - eps), min(F(1), top + eps)
    star = lo == F(1, 3)
    rays = tuple(j for j in range(3) if freq[j] >= top - 2*eps)
    pairs = tuple(pair for pair in PAIRS if star or any(j in pair for j in rays))
    return {"p": (lo, hi), "W": (1+lo, 1+hi), "r": (1-hi, 1-lo),
            "star_possible": star, "candidate_rays": rays, "lines": pairs,
            "epsilon": eps}
