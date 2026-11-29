#!/usr/bin/env python3
"""Exact rational TN93 checks supplementing, and independent of, the Lean proof."""
from fractions import Fraction as F
import json

def kernel(p, x, y, b, c, d):
    q = 1-p
    z, w = p+q*b, q+p*b
    return [[x*z+(1-x)*c, (1-x)*(z-c), q*y*(1-b), q*(1-y)*(1-b)],
            [x*(z-c), (1-x)*z+x*c, q*y*(1-b), q*(1-y)*(1-b)],
            [p*x*(1-b), p*(1-x)*(1-b), y*w+(1-y)*d, (1-y)*(w-d)],
            [p*x*(1-b), p*(1-x)*(1-b), y*(w-d), (1-y)*w+y*d]]

def velocity(p, x, y, db, dc, dd):
    q = 1-p
    return [[x*q*db+(1-x)*dc, (1-x)*(q*db-dc), q*y*(-db), q*(1-y)*(-db)],
            [x*(q*db-dc), (1-x)*q*db+x*dc, q*y*(-db), q*(1-y)*(-db)],
            [p*x*(-db), p*(1-x)*(-db), y*p*db+(1-y)*dd, (1-y)*(p*db-dd)],
            [p*x*(-db), p*(1-x)*(-db), y*(p*db-dd), (1-y)*p*db+y*dd]]

def product(A, B):
    return [[sum(A[i][k]*B[k][j] for k in range(4)) for j in range(4)]
            for i in range(4)]

def binary_score(x, observed, fitted):
    return x*(1-x)*((x+(1-x)*observed)/(x+(1-x)*fitted)
        + ((1-x)+x*observed)/((1-x)+x*fitted)
        - 2*(1-observed)/(1-fitted))

def conditional_velocity(p, a, b, c):
    z = p+(1-p)*b
    return c*(-a*z+(1-p)*b)/(z*z)

mixtures = [[(F(1), F(1))],
            [(F(1, 2), F(0)), (F(1, 2), F(2))],
            [(F(1, 4), F(0)), (F(1, 3), F(1, 2)), (F(5, 12), F(2))]]
count = 0
for p in [F(1, 5), F(1, 3), F(1, 2), F(3, 4)]:
  q = 1-p
  for x, y in [(F(1, 4), F(2, 5)), (F(4, 5), F(1, 7))]:
    pi = [p*x, p*(1-x), q*y, q*(1-y)]
    for aR, aY in [(1, 1), (2, 3), (4, 2)]:
      kappaR, kappaY = (aR-q)/p, (aY-p)/q
      assert kappaR >= 1 and kappaY >= 1
      Q = velocity(p, x, y, F(-1), F(-aR), F(-aY))
      assert all(sum(row) == 0 for row in Q)
      for i in range(4):
        for j in range(4):
          if i != j:
            kappa = kappaR if i < 2 and j < 2 else kappaY if i >= 2 and j >= 2 else 1
            assert Q[i][j] == kappa*pi[j]
      nu = -sum(pi[i]*Q[i][i] for i in range(4))
      assert nu == 2*(p*q+p*(aR-q)*x*(1-x)+q*(aY-p)*y*(1-y)) and nu > 0
      for M in mixtures:
        assert sum(w for w, r in M) == 1 and sum(w*r for w, r in M) == 1
        # True distance is 2 log(2); these choices make every exponential rational.
        B = sum(w*F(1, 2)**int(2*r) for w, r in M)
        C = sum(w*F(1, 2)**int(2*aR*r) for w, r in M)
        D = sum(w*F(1, 2)**int(2*aY*r) for w, r in M)
        assert C >= B**aR and D >= B**aY
        data = kernel(p, x, y, B, C, D)
        mixed = [[sum(w*kernel(p, x, y, F(1, 2)**int(2*r),
                    F(1, 2)**int(2*aR*r), F(1, 2)**int(2*aY*r))[i][j]
                    for w, r in M) for j in range(4)] for i in range(4)]
        assert data == mixed
        pV = sum(pi[i]*data[i][j] for i in range(4) for j in range(4)
                 if (i < 2) != (j < 2))
        assert pV == 2*p*q*(1-B) and B == 1-pV/(2*p*q)
        for ratio in [1, 2, 3]:
          b, c, d = F(1, 2)**(2*ratio), F(1, 2)**(2*aR*ratio), F(1, 2)**(2*aY*ratio)
          fitted = kernel(p, x, y, b, c, d)
          deriv = velocity(p, x, y, -b, -aR*c, -aY*d)
          full_score = sum(pi[i]*data[i][j]*deriv[i][j]/fitted[i][j]
                           for i in range(4) for j in range(4))
          z, w, Z, W = p+q*b, q+p*b, p+q*B, q+p*B
          channel_score = (-b*binary_score(p, B, b)
              + p*Z*conditional_velocity(p, aR, b, c)*binary_score(x, C/Z, c/z)
              + q*W*conditional_velocity(q, aY, b, d)*binary_score(y, D/W, d/w))
          assert full_score == channel_score
          assert full_score <= 0
          if ratio > 1 or len(M) > 1:
            assert full_score < 0
          else:
            assert full_score == 0
          assert all(sum(row) == 1 and min(row) > 0 for row in fitted)
          assert [sum(pi[i]*fitted[i][j] for i in range(4)) for j in range(4)] == pi
          assert all(pi[i]*fitted[i][j] == pi[j]*fitted[j][i]
                     for i in range(4) for j in range(4))
          assert product(fitted, fitted) == kernel(p, x, y, b*b, c*c, d*d)
          count += 1
print(json.dumps({"model": "fixed TN93 / HKY85", "arithmetic": "fractions.Fraction",
    "exact_cases": count, "identities": ["generator exchangeabilities", "mean-rate scaling",
      "stochasticity and reversibility", "semigroup", "mixture kernel",
      "transversion correlation", "power moment ordering", "matrix/channel score equality",
      "score sign including homogeneous equality"], "status": "passed"}, indent=2))
