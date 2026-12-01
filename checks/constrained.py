"""Hard and soft triplet reconstruction with one call to the signed optimizer."""
from optimize import optimize


def constrained_optimum(taxa,level,observations,required=(),forbidden=()):
    """Return (soft score, labelled DAG), or None when hard requirements are incompatible."""
    observations = list(observations)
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
    return (value-hard_score*bonus,graph) if hard_score==len(required) else None
