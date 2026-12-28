"""Monte Carlo for the case (1, 1, n-2) (numerical): for uniform parameters of the hybrid above the
large block B, the fraction where it is identifiable, s_B = p_B K >= 1 (Theorem 10)."""
import numpy as np
rng = np.random.default_rng(2026)
N = 10**7
g, x, h1, h2, pB = rng.uniform(0, 1, (5, N))
h1 = 1 - h1; h2 = 1 - h2                     # (0, 1]
K = g*g*h1 + (1 - g)**2*h2 + g*(1 - g)*(3 - x)
print(f'N = {N}: max K = {K.max():.5f} (sup 5/4); identifiable (p_B K >= 1): {(pB*K >= 1).mean():.4%}')
