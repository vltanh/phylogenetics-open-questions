"""Hard and soft triplet reconstruction with one call to the signed optimizer."""
from fractions import Fraction
from math import lcm

from optimize import optimize


def constrained_optimum(taxa,level,observations,required=(),forbidden=()):
    """Return an exact rational soft score and graph, or None for incompatible constraints."""
    observations = list(observations)
    if any(not isinstance(w, (int, Fraction)) for _, _, _, w in observations):
        raise ValueError("expected integer or Fraction weights")
    scale = lcm(*(Fraction(w).denominator for _, _, _, w in observations))
    observations = [(a, b, c, int(w * scale)) for a, b, c, w in observations]
    def canonical(rows):
        return {(*sorted((a,b)),c) for a,b,c in rows}
    required = canonical(required)
    forbidden = canonical(forbidden)
    spread = sum(abs(w) for a,b,c,w in observations)
    bonus = 2*spread+1
    augmented = (observations + [(*t,bonus) for t in required]
                 + [(*t,-bonus) for t in forbidden])
    value,graph = optimize(taxa,level,augmented)
    hard_score = (value+spread)//bonus
    if hard_score != len(required):
        return None
    soft_score = value - hard_score * bonus
    return (soft_score if scale == 1 else Fraction(soft_score, scale)), graph
