#!/usr/bin/env python3
"""Cross-check the full and projected criteria in exact arithmetic."""
import itertools
import json
from fractions import Fraction as Q
from math import comb
from random import Random
import verify_full
import verify_layers
from star_moments import pair, four, slope, separate, hidden_parameter, mass, moment, uniform_triple_profile

counts = {}

# Exact factorization and nonnegativity at every vertex for a broad finite family.
c = 0
for n in range(4, 61):
    for m in range(3, n):
        for k in range(n + 1):
            lhs = four(k) - 2 * (m - 1) * (m - 2) * pair(k) + m * (m - 1) * (m - 2) * (m + 1)
            rhs = (k - m) * (k - m - 1) * (k * k + (2 * m - 5) * k + (m - 1) * (m - 2))
            assert lhs == rhs and lhs >= 0
            assert four(k) <= slope(n) * pair(k)
            c += 1
counts['vertex_factorizations'] = c

# Rational mixtures exercise constructive sufficiency without random floats.
rng = Random(20082)
c = 0
for n in range(4, 101):
    for _ in range(30):
        ks = [rng.randrange(n + 1) for _ in range(7)]
        ws = [rng.randrange(1, 30) for _ in range(7)]
        total = sum(ws)
        X = sum(Q(w, total) * pair(k) for k, w in zip(ks, ws))
        Y = sum(Q(w, total) * four(k) for k, w in zip(ks, ws))
        result = separate(n, X / pair(n), Y / four(n))
        assert result.member and len(result.weights) <= 3
        assert all(k <= n for k in result.weights)
        c += 1
counts['exact_reconstructions'] = c

# Dense rational grids at n=4,5 compare the reduced closed-form descriptions.
c = 0
for n in [4, 5]:
    for i in range(-2, 43):
        for j in range(-2, 43):
            x, y = Q(i, 40), Q(j, 40)
            expected = 0 <= x <= 1 and 0 <= y <= x and 2*x-1 <= y
            if n == 5:
                expected = expected and Q(2,3)*x-Q(1,5) <= y
            assert separate(n, x, y).member == expected
            c += 1
counts['small_exact_grid'] = c

# n=5 is a positive probability law whose four-leaf margins are star-compatible.
x = Q(2,5)
assert separate(4,x,0).member and not separate(5,x,0).member
assert all(mass(5,x,z)>0 for z in range(32))
assert sum(mass(5,x,z) for z in range(32))==1
for A in range(32):
    assert moment(5,x,A) == (1 if A==0 else x if A.bit_count()==2 else 0)
for A in range(16):
    assert uniform_triple_profile(4,x,A) == (1 if A==0 else x if A.bit_count()==2 else 0)
counts['quintet_raw_probability_and_moments'] = 32

# Every proper marginal of an all-n obstruction passes, full profile fails.
c = 0
for n in range(6, 201):
    x = hidden_parameter(n)
    assert 1-Q(n,2)*x > 0
    assert not separate(n,x,0).member
    for k in range(4,n):
        assert separate(k,x,0).member
        c += 1
counts['all_proper_marginal_checks'] = c

# Independent actual Fourier computations and triple-mixture construction.
c = 0
for n in range(6, 10):
    x = hidden_parameter(n)
    assert all(mass(n,x,z)>0 for z in range(1<<n))
    assert sum(mass(n,x,z) for z in range(1<<n)) == 1
    for A in range(1<<n):
        assert moment(n,x,A) == (1 if A==0 else x if A.bit_count()==2 else 0)
        c += 1
    for k in range(3,n):
        for A in range(1<<k):
            assert uniform_triple_profile(k,x,A) == (1 if A==0 else x if A.bit_count()==2 else 0)
counts['raw_fourier_checks'] = c

verify_full.run()
verify_layers.run()
print(json.dumps({'status':'passed','arithmetic':'exact rational/integer','counts':counts},indent=2))
