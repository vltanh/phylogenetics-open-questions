#!/usr/bin/env python3
"""Independent exact checks and source audits; this does not invoke Lean.

Run: python checks/verify.py
Dependency: sympy==1.14.0 (the analytic proof itself is in the paper/Lean draft).
"""
from decimal import Decimal, localcontext
from fractions import Fraction
from itertools import product
import json
from pathlib import Path
import re
import subprocess

import sympy as sp

ROOT = Path(__file__).resolve().parents[1]
LEAN = ROOT / "lean"
P = sp.symbols("p1:6")
SIDES = {"t1": (0, 0, 1, 1), "t2": (0, 1, 0, 1), "t3": (0, 1, 1, 0)}
PATTERNS = {"zero": (0, 0, 0, 0), "f": (1, 1, 0, 0),
            "g": (1, 0, 1, 0), "s1": (1, 0, 0, 0), "s2": (0, 1, 0, 0)}


def bits(mask):
    return tuple((mask >> i) & 1 for i in range(5))


def accepts(topology, character, mask):
    b = bits(mask)
    outcome = tuple(b[i] ^ (SIDES[topology][i] * b[4]) for i in range(4))
    target = PATTERNS[character]
    return outcome == target or outcome == tuple(1-x for x in target)


def atom(mask, params=P):
    return sp.prod(params[i] if b else 1-params[i] for i, b in enumerate(bits(mask)))


def site(topology, character, params=P):
    return sum(atom(c, params) for c in range(32) if accepts(topology, character, c))


def pruning(topology, character):
    """Twice uniform-root likelihood, independently summed over both internal states."""
    answer = 0
    for u, v in product(range(2), repeat=2):
        term = P[4] if u != v else 1-P[4]
        for i, state in enumerate(PATTERNS[character]):
            ancestor = v if SIDES[topology][i] else u
            term *= P[i] if state != ancestor else 1-P[i]
        answer += term
    return answer


def zero(expr):
    assert sp.expand(expr) == 0, sp.expand(expr)


def verify_finite():
    text = (LEAN / "Padding/Defs.lean").read_text()
    parsed = {(T, c): {int(n) for n in values.split(",")}
              for T, c, values in re.findall(r"\| \.(t[123]), \.(\w+) => \{([^}]+)\}", text)}
    assert len(parsed) == 15
    scores = {}
    for T, c in product(SIDES, PATTERNS):
        expected = {mask for mask in range(32) if accepts(T, c, mask)}
        assert parsed[T, c] == expected
        zero(site(T, c)-pruning(T, c))
        scores[T, c] = min(mask.bit_count() for mask in expected)
    assert [scores[T, c] for T in SIDES for c in PATTERNS] == [
        0, 1, 2, 1, 1, 0, 2, 1, 1, 1, 0, 2, 2, 1, 1]
    q = sum(P)
    zero(sum(atom(c) for c in range(32))-1)
    zero(sum(c.bit_count()*atom(c) for c in range(32))-q)
    zero(sum(c.bit_count()*(c.bit_count()-1)*atom(c) for c in range(32))
         -(q*q-sum(p*p for p in P)))
    for c in range(32):
        k = c.bit_count()
        assert int(accepts("t1", "zero", c)) <= 1-k+k*(k-1)
        for character, edge in (("f", 4), ("s1", 0), ("s2", 1)):
            assert int(accepts("t1", character, c)) <= bits(c)[edge]+k*(k-1)
        b = bits(c)
        assert int(accepts("t1", "g", c)) <= b[0]*b[2]+b[1]*b[3]+b[4]*b[0]*b[3]+b[4]*b[1]*b[2]
    finite_source = (LEAN / "Padding/Finite.lean").read_text()
    coefficients = re.search(r"lossCoefficients : Mask → ℝ :=\s*!\[([^]]+)\]", finite_source).group(1)
    coefficients = [Fraction(s.strip()) for s in coefficients.split(",")]
    assert len(coefficients) == 32 and min(coefficients) == 0
    loss = 1-q/5-site("t1", "zero")
    for mask, coefficient in enumerate(coefficients):
        vertex = {p: sp.Rational(b, 2) for p, b in zip(P, bits(mask))}
        assert loss.subs(vertex) == sp.Rational(coefficient.numerator, coefficient.denominator)
    zero(sum(sp.Rational(c.numerator, c.denominator)*atom(i, tuple(2*p for p in P))
             for i, c in enumerate(coefficients))-loss)
    t = sp.symbols("t")
    w = (2*t, 2*t, 0, 0, t)
    expected = {"zero": (1-2*t)**2*(1-t), "f": 4*t*t*(1-t),
                "g": t*(1-2*t)**2, "s1": 2*t*(1-2*t)*(1-t),
                "s2": 2*t*(1-2*t)*(1-t)}
    for c in PATTERNS:
        zero(site("t2", c, w)-expected[c])
    # Exact sharp AM-GM coefficient and the two comparison factorizations.
    a, b, c, d, e = sp.symbols("a b c d e")
    zero(a*(c+d)-(a*c+b*d)-d*(a-b))
    zero(b*(c+d)-(a*c+b*d)-c*(b-a))
    zero(4*(a/2)*(a/2)*b*(c+d)*e-a*b*e*a*(c+d))
    zero((2*t/5)*(t/5)*(t/5)*((2*t/5)*(t/5))-sp.Rational(4, 3125)*t**5)
    # Check collected symbolic exponents in the explicit witness product.
    for m, N in product(range(5), range(5)):
        lhs = expected["f"]**(m+1)*expected["g"]**m*expected["s1"]**m*expected["s2"]**m*expected["zero"]**N
        rhs = 4*16**m*t**(5*m+2)*(1-2*t)**(2*N+4*m)*(1-t)**(N+3*m+1)
        assert sp.factor(lhs-rhs) == 0
    return {"event_masks_checked": 480, "pruning_polynomial_identities": 15,
            "bernstein_coefficients_checked": 32, "parsimony_scores": ["5m+1", "5m+2", "6m+2"]}


def verify_scalar():
    assert 40000*100**2 <= 2**100
    # The induction step uses 2*m^2 >= (m+1)^2 for m >= 100.
    m = sp.symbols("m")
    zero(2*m*m-(m+1)**2-((m-100)**2+198*(m-100)+9799))
    values = []
    for m in (100, 101, 128, 256, 1000):
        with localcontext() as ctx:
            ctx.prec = max(100, int(m*0.302)+60)
            M, N = Decimal(m), Decimal(2)**m
            q = M/N
            logV = (Decimal(4).ln()+M*Decimal(16).ln()+(5*M+2)*q.ln()
                    +(2*N+4*M)*(1-2*q).ln()+(N+3*M+1)*(1-q).ln())
            K = 5*M+1
            logS = (M*(Decimal(4)/3125).ln()+K*(Decimal(201)/200).ln()
                    +K*(K/((Decimal(999)/1000)*N)).ln()-K)
            logL = N*(Decimal(4999)/5000).ln()
            lower = Decimal(4).ln()+M*Decimal(16).ln()+(5*M+2)*q.ln()-Decimal(21)*M/4
            upper = (M*Decimal(4).ln()+(5*M+1)*q.ln()-5*M+Decimal(5).ln()
                     +Decimal(1)/5+4*M/111)
            assert q <= Decimal(1)/100
            assert lower <= logV and logS <= upper and logL <= -N/5000
            assert logV > max(logS, logL)
            assert lower > upper
            values.append({"m": m, "log_witness_minus_log_small_upper": float(logV-logS),
                           "analytic_margin": float(lower-upper)})
    return values


def source_audit():
    for path in (LEAN / "Padding").glob("*.lean"):
        source = re.sub(r"/-[\s\S]*?-/|--[^\n]*", "", path.read_text())
        assert not re.search(r"\b(sorry|admit|axiom)\b", source), path
    solution = (LEAN / "palomar/Padding/Solution.lean").read_text()
    assert not re.search(r"\b(sorry|admit|axiom)\b", solution)
    subprocess.run(["python", str(LEAN / "scripts/sync_challenge_defs.py"), "--check"], check=True)
    subprocess.run(["python", str(LEAN / "scripts/check_statements.py")], check=True)
    return {"proof_holes_in_library_or_solution": 0, "lean_compiled": False,
            "kernel_verification_claimed": False}


if __name__ == "__main__":
    report = {"finite_checks": verify_finite(), "scalar_samples": verify_scalar(),
              "source_audit": source_audit()}
    (ROOT / "checks/verification.json").write_text(json.dumps(report, indent=2)+"\n")
    print(json.dumps(report, indent=2))
