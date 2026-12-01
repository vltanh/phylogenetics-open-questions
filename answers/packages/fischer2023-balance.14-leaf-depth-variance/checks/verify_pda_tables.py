"""Independently check the literal PDA moment tables in the Lean source.

Provenance: written by the separate Colless/review agent during mathematical
review, independently of the variance agent's table generator. This script
parses the submitted Lean files themselves. It uses only Python's standard
library and exact rational polynomial arithmetic; it does not compile Lean.

Checks: nine graft-polynomial expansions, nine rootUpdate alignments, nine
Laurent-polynomial recurrence identities, and nine zero constant terms.
"""
from collections import defaultdict
from fractions import Fraction
from pathlib import Path
import json
import re

ROOT = Path(__file__).resolve().parents[1]
DEGREES = [(0, 0), (1, 0), (0, 1), (2, 0), (1, 1), (3, 0),
           (0, 2), (2, 1), (4, 0)]
ZERO = (0, 0, 0, 0, 0)


def add(*polynomials):
    result = defaultdict(Fraction)
    for polynomial in polynomials:
        for exponent, coefficient in polynomial.items():
            result[exponent] += coefficient
    return {exponent: coefficient for exponent, coefficient in result.items()
            if coefficient}


def scale(coefficient, polynomial):
    return {exponent: coefficient * value
            for exponent, value in polynomial.items() if coefficient * value}


def multiply(left, right):
    result = defaultdict(Fraction)
    for a, u in left.items():
        for b, v in right.items():
            exponent = (tuple(x + y for x, y in zip(a, b))
                        if isinstance(a, tuple) else a + b)
            result[exponent] += u * v
    return {exponent: coefficient for exponent, coefficient in result.items()
            if coefficient}


def power(polynomial, exponent):
    result = {ZERO: Fraction(1)}
    for _ in range(exponent):
        result = multiply(result, polynomial)
    return result


def variable(index):
    exponent = list(ZERO)
    exponent[index] = 1
    return {tuple(exponent): Fraction(1)}


def euler(polynomial):
    """For t=sqrt(1-4z), z*d/dz(t^e)=e/2*(t^e-t^(e-2))."""
    result = defaultdict(Fraction)
    for exponent, coefficient in polynomial.items():
        result[exponent - 2] -= Fraction(exponent, 2) * coefficient
        result[exponent] += Fraction(exponent, 2) * coefficient
    return {exponent: coefficient for exponent, coefficient in result.items()
            if coefficient}


def verify():
    source = (ROOT / 'lean/LeafVariance/PdaRecurrences.lean').read_text()
    definitions = (ROOT / 'lean/LeafVariance/Defs.lean').read_text()
    definitions += (ROOT / 'lean/LeafVariance/PdaKernel.lean').read_text()
    root = source.split('def rootExpanded', 1)[1].split('def candidate', 1)[0]
    updates = source.split('def rootUpdate', 1)[1].split('def rootExpanded', 1)[0]
    x, y, u, v, n = (variable(index) for index in range(5))
    graft_s = add(x, y, n)
    graft_q = add(u, v, scale(2, x), scale(2, y), n)
    terms = {}
    branch = r'\| ([0-8]) =>(.*?)(?=\n  \|)'
    term = (r'\((\d+) \* n \^ (\d+)\) \* '
            r'\(treeMonomial (\d+) l \* treeMonomial (\d+) r\)')
    for index, body in re.findall(branch, root, re.S):
        index = int(index)
        entries = [tuple(map(int, entry)) for entry in re.findall(term, body)]
        assert entries, f'No parsed terms for rootExpanded {index}'
        terms[index] = entries
        pieces = []
        for c, k, i, j in entries:
            exponent = (DEGREES[i][0], DEGREES[j][0],
                        DEGREES[i][1], DEGREES[j][1], k)
            pieces.append({exponent: Fraction(c)})
        expected = multiply(power(graft_s, DEGREES[index][0]),
                            power(graft_q, DEGREES[index][1]))
        assert add(*pieces) == expected, f'Graft expansion {index}'
        update = re.search(r'\| ' + str(index) +
                           r' =>(.*?)(?=\n  \|)', updates, re.S).group(1)
        plain = [(int(c), 0, int(i), int(j)) for c, i, j in re.findall(
            r'(\d+) \* \(convolution \(A (\d+)\) \(A (\d+)\)\) n', update)]
        weighted = [(int(c), int(k), int(i), int(j))
                    for c, k, i, j in re.findall(
            r'(\d+) \* \(\(euler\^\[(\d+)\]\) '
            r'\(convolution \(A (\d+)\) \(A (\d+)\)\)\) n', update)]
        assert sorted(entries) == sorted(plain + weighted), f'rootUpdate {index}'
    assert set(terms) == set(range(9)), 'Expected nine complete root branches'
    series = {}
    for name in ['00', '10', '01', '20', '11', '30', '02', '21', '40']:
        body = re.search(r'def series' + name + r' \(n : ℕ\) : ℚ :=\n'
                         r'(.*?)(?=\n\n)', definitions, re.S).group(1)
        polynomial = {}
        for coefficient, kernel in re.findall(
                r'\(([-\d /]+) : ℚ\) \* coeffKernel \(?(-?\d+)\)? n', body):
            exponent = -int(kernel)
            assert exponent not in polynomial, f'Duplicate exponent in series{name}'
            polynomial[exponent] = Fraction(coefficient.replace(' ', ''))
        assert polynomial, f'No terms parsed for series{name}'
        series[len(series)] = polynomial
    for index in range(9):
        pieces = []
        for coefficient, exponent, left, right in terms[index]:
            polynomial = multiply(series[left], series[right])
            for _ in range(exponent):
                polynomial = euler(polynomial)
            pieces.append(scale(coefficient, polynomial))
        if index == 0:
            pieces.append({0: Fraction(1, 4), 2: Fraction(-1, 4)})
        assert add(*pieces) == series[index], f'Kernel recurrence {index}'
        assert sum(series[index].values()) == 0, f'Constant coefficient {index}'
    return {'graft_polynomial_identities': 9, 'root_update_alignments': 9,
            'laurent_kernel_recurrences': 9, 'zero_constant_terms': 9,
            'arithmetic': 'exact Python Fraction; no symbolic or Lean dependency'}


if __name__ == '__main__':
    print(json.dumps(verify(), sort_keys=True))
